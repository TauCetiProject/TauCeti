/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body.HausdorffContinuous
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.Basic.NNReal.MonotoneAdditive
import TauCeti.Topology.Algebra.Group.Pointwise

/-!
# Increasing motion-invariant valuations are continuous

Let `φ` be a functional on the sets of a real normed space that is additive on convex bodies
(`TauCeti.IsConvexValuation`), invariant under proper rigid motions
(`TauCeti.IsMotionInvariant`) and increasing on compact convex sets. Only its invariance under
translations is used.

Adding a segment to a convex body acts linearly (`TauCeti.exists_apply_add_smul_segment_eq`):
`φ (K + t [0, v]) = φ K + a t` for `t ≥ 0`, with `a ≥ 0`. For `s, t ≥ 0` the sets
`K + s [0, v]` and `s v + K + t [0, v]` have the convex union `K + (s + t) [0, v]` and the
intersection `s v + K`, since `{α | x - α v ∈ K}` is an interval, so additivity gives Cauchy's
equation for `t ↦ φ (K + t [0, v]) - φ K` on `[0, ∞)` (`TauCeti.apply_add_add_smul_segment_add`),
and a monotone solution is linear.

As a consequence such a functional is continuous for the Hausdorff metric
(`TauCeti.isHausdorffContinuous_of_monotone`), and even Lipschitz on the convex bodies inside a
fixed ball. Adding the segments `t [0, w_i]` of a cube one at a time raises `φ` by at most `t`
times `φ B - φ {0}` each, for a large ball `B` (`TauCeti.apply_add_sum_smul_segment_le`). If the
cube contains a ball of radius `r` (`Module.Basis.exists_closedBall_subset_sum_segment`), a body
`P` within Hausdorff distance `ρ ≤ r` of a body `Q` lies in a translate of `Q` plus the cube scaled
by `ρ / r`, so `φ P ≤ φ Q + L ρ / r` (`TauCeti.apply_le_apply_add_of_subset_add_closedBall`). No
polytope approximation is used.

## Main results

* `TauCeti.apply_add_add_smul_segment_add`: Cauchy's equation for segments.
* `TauCeti.exists_apply_add_smul_segment_eq`: segments act linearly.
* `TauCeti.apply_add_sum_smul_segment_le`: adding a scaled cube raises `φ` at most linearly.
* `TauCeti.apply_le_apply_add_of_subset_add_closedBall`: the Lipschitz estimate.
* `Module.Basis.exists_closedBall_subset_sum_segment`: the cube spanned by a basis contains a
  ball.
* `TauCeti.exists_abs_sub_le_mul_hausdorffDist`: the local Lipschitz bound in Hausdorff distance.
* `TauCeti.isHausdorffContinuous_of_monotone`: an increasing motion-invariant valuation on a
  finite-dimensional space is continuous on convex bodies.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 14.4.6,
  p. 628 (Hadwiger's theorem, of which the monotone version uses this continuity).
* M. Kiderlen, Introduction into integral geometry and stereology, Chapter 2 of E. Spodarev
  (ed.), *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in
  Mathematics 2068, Springer, 2013, Theorem 2.1, p. 24 (the monotone version, stated without
  proof).
-/

public section

open Metric Set Topology
open scoped NNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}

/-- **Cauchy's equation for segments.** For a motion-invariant valuation `φ`, a compact convex
set `K` and `s, t ≥ 0`,
`φ (K + (s + t) [0, v]) + φ K = φ (K + s [0, v]) + φ (K + t [0, v])`: the first and the last set
have the convex union `K + (s + t) [0, v]` and the intersection `s v + K`. -/
theorem apply_add_add_smul_segment_add (hval : IsConvexValuation φ) (hmot : IsMotionInvariant φ)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (v : E) :
    φ (K + (s + t) • segment ℝ 0 v) + φ K =
      φ (K + s • segment ℝ 0 v) + φ (K + t • segment ℝ 0 v) := by
  have hA (t : ℝ) : IsCompact (K + t • segment ℝ 0 v) ∧ Convex ℝ (K + t • segment ℝ 0 v) :=
    ⟨hK.add ((isCompact_segment ℝ 0 v).smul t), hKc.add ((convex_segment 0 v).smul t)⟩
  have hunion := add_smul_segment_zero_union_vadd K hs ht v
  have h := isConvexValuation_def.1 hval _ _ (hA s).1 (hA s).2 ((hA t).1.vadd (s • v))
    ((hA t).2.vadd (s • v)) (by rw [hunion]; exact (hA _).2)
  rwa [hunion, Convex.add_smul_segment_zero_inter_vadd hKc hs ht v, hmot.apply_vadd _ hK hKc,
    hmot.apply_vadd _ (hA t).1 (hA t).2] at h

/-- **Segments act linearly.** For a valuation `φ` that is motion invariant and increasing on
compact convex sets, a compact convex set `K` and a vector `v`, there is `a ≥ 0` with
`φ (K + t [0, v]) = φ K + a t` for all `t ≥ 0`. -/
theorem exists_apply_add_smul_segment_eq (hval : IsConvexValuation φ)
    (hmot : IsMotionInvariant φ)
    (hmono : ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → K ⊆ M → φ K ≤ φ M)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (v : E) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → φ (K + t • segment ℝ 0 v) = φ K + a * t := by
  -- `f t = φ (K + t [0, v]) - φ K` is monotone and additive on `[0, ∞)`, hence linear.
  set f : ℝ≥0 → ℝ := fun t ↦ φ (K + (t : ℝ) • segment ℝ 0 v) - φ K
  have hf : Monotone f := fun s t hst ↦ by
    have hsub : K + (s : ℝ) • segment ℝ 0 v ⊆ K + (t : ℝ) • segment ℝ 0 v := fun x hx ↦ by
      obtain ⟨α, hα, hx⟩ := (mem_add_smul_segment_zero_iff s.coe_nonneg).1 hx
      exact (mem_add_smul_segment_zero_iff t.coe_nonneg).2 ⟨α, ⟨hα.1, hα.2.trans hst⟩, hx⟩
    simpa [f] using hmono _ _ (hK.add ((isCompact_segment ℝ 0 v).smul _))
      (hKc.add ((convex_segment 0 v).smul _)) (hK.add ((isCompact_segment ℝ 0 v).smul _))
      (hKc.add ((convex_segment 0 v).smul _)) hsub
  have hfadd (s t : ℝ≥0) : f (s + t) = f s + f t := by
    simp only [f, NNReal.coe_add]
    linarith [apply_add_add_smul_segment_add hval hmot hK hKc s.coe_nonneg t.coe_nonneg v]
  have hf0 : f 0 = 0 := by simp [f, zero_smul_set (⟨0, left_mem_segment ℝ 0 v⟩ : Set.Nonempty _)]
  refine ⟨f 1, hf0 ▸ hf zero_le_one, fun t ht ↦ ?_⟩
  have h := hf.apply_eq_mul_of_map_add hfadd t.toNNReal
  simp only [f, Real.coe_toNNReal t ht, NNReal.coe_one, one_smul] at h ⊢
  linarith

/-- **Adding a scaled cube.** Let `φ` be a motion-invariant valuation that is increasing on compact
convex sets, `M` a nonempty compact convex set, `0 ≤ t ≤ 1`, and `B` a compact convex set
containing `M + ∑_{i ∈ s} [0, w_i]`. Then
`φ (M + ∑_{i ∈ s} t [0, w_i]) ≤ φ M + |s| (φ B - φ {0}) t`: each segment raises `φ` linearly, at a
rate at most `φ B - φ {0}`. -/
theorem apply_add_sum_smul_segment_le (hval : IsConvexValuation φ) (hmot : IsMotionInvariant φ)
    (hmono : ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → K ⊆ M → φ K ≤ φ M)
    {ι : Type*} (s : Finset ι) (w : ι → E) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {B : Set E}
    (hB : IsCompact B) (hBc : Convex ℝ B) {M : Set E} (hM : IsCompact M) (hMc : Convex ℝ M)
    (hMne : M.Nonempty) (hMB : M + ∑ i ∈ s, segment ℝ 0 (w i) ⊆ B) :
    φ (M + ∑ i ∈ s, t • segment ℝ 0 (w i)) ≤ φ M + s.card * (φ B - φ {0}) * t := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← add_assoc] at hMB ⊢
    -- Adding `t [0, w_j]` raises `φ` by `a t`, where `a = φ (M + [0, w_j]) - φ M`.
    obtain ⟨a, -, ha⟩ := exists_apply_add_smul_segment_eq hval hmot hmono hM hMc (w j)
    have hsub : t • segment ℝ 0 (w j) ⊆ segment ℝ 0 (w j) := smul_set_subset_iff.2 fun x hx ↦
      (convex_segment 0 (w j)).smul_mem_of_zero_mem (left_mem_segment ℝ 0 (w j)) hx ⟨ht₀, ht₁⟩
    have h0 : (0 : E) ∈ ∑ i ∈ s, segment ℝ 0 (w i) := by
      simpa using Set.finsetSum_mem_finsetSum s _ (fun _ ↦ (0 : E))
        fun i _ ↦ left_mem_segment ℝ 0 (w i)
    have hMjB : M + segment ℝ 0 (w j) ⊆ B := fun x hx ↦ hMB ⟨x, hx, 0, h0, add_zero x⟩
    -- The rate is at most `φ B - φ {0}`, since `M + [0, w_j] ⊆ B` and `M` contains a point.
    have ha' : a ≤ φ B - φ {0} := by
      have h1 := ha 1 zero_le_one
      rw [one_smul, mul_one] at h1
      obtain ⟨p, hp⟩ := hMne
      have hp' := hmono {p} M isCompact_singleton (convex_singleton p) hM hMc
        (singleton_subset_iff.2 hp)
      rw [← add_zero p, ← vadd_eq_add, ← vadd_set_singleton,
        hmot.apply_vadd p isCompact_singleton (convex_singleton 0)] at hp'
      linarith [hmono _ _ (hM.add (isCompact_segment ℝ 0 (w j)))
        (hMc.add (convex_segment 0 (w j))) hB hBc hMjB]
    have hih := ih (hM.add ((isCompact_segment ℝ 0 (w j)).smul t))
      (hMc.add ((convex_segment 0 (w j)).smul t))
      (hMne.add (Set.Nonempty.smul_set ⟨0, left_mem_segment ℝ 0 (w j)⟩))
      ((add_subset_add (add_subset_add_left hsub) subset_rfl).trans hMB)
    rw [ha t ht₀] at hih
    rw [Finset.card_insert_of_notMem hj]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ha' ht₀]

/-- **The Lipschitz estimate.** Let `φ` be a motion-invariant valuation that is increasing on
compact convex sets, let the cube `Z = ∑_{i ∈ s} [0, w_i]` contain the ball `closedBall c r`, and
let `B` be a compact convex set containing `Q + Z`. If `P ⊆ Q + closedBall 0 ρ` with
`0 ≤ ρ ≤ r`, for compact convex `P` and nonempty compact convex `Q`, then
`φ P ≤ φ Q + |s| (φ B - φ {0}) ρ / r`. -/
theorem apply_le_apply_add_of_subset_add_closedBall (hval : IsConvexValuation φ)
    (hmot : IsMotionInvariant φ)
    (hmono : ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → K ⊆ M → φ K ≤ φ M)
    {ι : Type*} (s : Finset ι) (w : ι → E) {c : E} {r : ℝ} (hr : 0 < r)
    (hZ : closedBall c r ⊆ ∑ i ∈ s, segment ℝ 0 (w i)) {B : Set E} (hB : IsCompact B)
    (hBc : Convex ℝ B) {P Q : Set E} (hP : IsCompact P) (hPc : Convex ℝ P) (hQ : IsCompact Q)
    (hQc : Convex ℝ Q) (hQne : Q.Nonempty) (hQB : Q + ∑ i ∈ s, segment ℝ 0 (w i) ⊆ B) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ r) (hPQ : P ⊆ Q + closedBall 0 ρ) :
    φ P ≤ φ Q + s.card * (φ B - φ {0}) * (ρ / r) := by
  set t := ρ / r
  have ht₀ : 0 ≤ t := div_nonneg hρ₀ hr.le
  set N := Q + ∑ i ∈ s, t • segment ℝ 0 (w i)
  have hN : IsCompact N :=
    hQ.add (isCompact_finsetSum s fun i _ ↦ (isCompact_segment ℝ 0 (w i)).smul t)
  have hNc : Convex ℝ N := hQc.add (convex_sum _ fun i _ ↦ (convex_segment 0 (w i)).smul t)
  -- `P` lies in the translate `-(t c) + N`: a point `y + u` with `‖u‖ ≤ ρ` is
  -- `-(t c) + y + t z` for the point `z = c + t⁻¹ u` of the cube.
  have hsub : P ⊆ (-(t • c)) +ᵥ N := by
    intro x hx
    obtain ⟨y, hy, u, hu, rfl⟩ := hPQ hx
    rw [mem_closedBall_zero_iff] at hu
    have hu' : t • t⁻¹ • u = u := by
      rcases eq_or_ne t 0 with h | h
      · have hρ0 : ρ = 0 := by simpa [t, hr.ne'] using h
        rw [hρ0, norm_le_zero_iff] at hu
        simp [hu]
      · rw [smul_smul, mul_inv_cancel₀ h, one_smul]
    have hz : c + t⁻¹ • u ∈ closedBall c r := by
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht₀)]
      rcases eq_or_ne t 0 with h | h
      · simp [h, hr.le]
      · rw [inv_mul_le_iff₀ (lt_of_le_of_ne ht₀ (Ne.symm h))]
        calc ‖u‖ ≤ ρ := hu
          _ = t * r := (div_mul_cancel₀ ρ hr.ne').symm
    obtain ⟨g, hg, hgz⟩ := (Set.mem_finsetSum _ _ _).1 (hZ hz)
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
    refine ⟨y, hy, ∑ i ∈ s, t • g i,
      Set.finsetSum_mem_finsetSum _ _ _ fun i hi ↦ smul_mem_smul_set (hg hi), ?_⟩
    rw [← Finset.smul_sum, hgz, smul_add, hu']
    exact add_left_comm y (t • c) u
  calc φ P ≤ φ ((-(t • c)) +ᵥ N) := hmono _ _ hP hPc (hN.vadd _) (hNc.vadd _) hsub
    _ = φ N := hmot.apply_vadd _ hN hNc
    _ ≤ _ := apply_add_sum_smul_segment_le hval hmot hmono s w ht₀ ((div_le_one hr).2 hρ) hB
        hBc hQ hQc hQne hQB

/-- The cube `∑ i, [0, b i]` spanned by a finite basis `b` of a real normed space contains a
closed ball of positive radius. -/
theorem _root_.Module.Basis.exists_closedBall_subset_sum_segment {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) : ∃ c r, 0 < r ∧ closedBall c r ⊆ ∑ i, segment ℝ 0 (b i) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  set c := b.equivFun.symm fun _ ↦ (1 / 2 : ℝ)
  have hS : b.equivFun ⁻¹' Set.pi univ (fun _ ↦ Icc (0 : ℝ) 1) ∈ 𝓝 c := by
    refine (LinearMap.continuous_of_finiteDimensional
      b.equivFun.toLinearMap).continuousAt.preimage_mem_nhds ?_
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact set_pi_mem_nhds finite_univ fun _ _ ↦ Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨c, r / 2, half_pos hr,
    (closedBall_subset_ball (half_lt_self hr)).trans (hball.trans fun x hx ↦ ?_)⟩
  rw [← b.sum_equivFun x]
  refine Set.finsetSum_mem_finsetSum _ _ _ fun i _ ↦ ?_
  rw [segment_zero_left_eq_image]
  exact ⟨_, hx i (mem_univ i), rfl⟩

/-- **Local Lipschitz bound.** On a finite-dimensional real normed space, a motion-invariant
valuation that is increasing on compact convex sets is Lipschitz for the Hausdorff distance on the
nonempty compact convex sets inside a ball, at small distances: there are `r > 0` and `C` with
`|φ P - φ Q| ≤ C d_H(P, Q)` whenever `d_H(P, Q) ≤ r`. -/
theorem exists_abs_sub_le_mul_hausdorffDist [FiniteDimensional ℝ E] (hval : IsConvexValuation φ)
    (hmot : IsMotionInvariant φ)
    (hmono : ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → K ⊆ M → φ K ≤ φ M)
    (R : ℝ) : ∃ r > 0, ∃ C, ∀ P Q : Set E, IsCompact P → Convex ℝ P → P.Nonempty →
      P ⊆ closedBall 0 R → IsCompact Q → Convex ℝ Q → Q.Nonempty → Q ⊆ closedBall 0 R →
      hausdorffDist P Q ≤ r → |φ P - φ Q| ≤ C * hausdorffDist P Q := by
  -- The cube `Z = ∑_i [0, b_i]` of a basis `b` contains a ball `closedBall c r`, and a large
  -- ball `B` contains `Q + Z` for every `Q` inside `closedBall 0 R`.
  set b := Module.finBasis ℝ E
  obtain ⟨c, r, hr, hZ⟩ := b.exists_closedBall_subset_sum_segment
  set B := closedBall (0 : E) (R + ∑ i, ‖b i‖)
  have hB (Q : Set E) (hQ : Q ⊆ closedBall 0 R) : Q + ∑ i, segment ℝ 0 (b i) ⊆ B := by
    rintro _ ⟨q, hq, z, hz, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).1 hz
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 (hQ hq)) ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦
      (mem_segment_zero_left_iff_sameRay_and_norm_le.1 (hg hi)).2)
  refine ⟨r, hr, (Finset.univ : Finset (Fin (Module.finrank ℝ E))).card * (φ B - φ {0}) / r,
    fun P Q hP hPc hPne hPR hQ hQc hQne hQR hd ↦ ?_⟩
  have hfin : hausdorffEDist P Q ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hPne hQne hP.isBounded hQ.isBounded
  have hPQ := subset_add_closedBall_hausdorffDist hQ hQne hfin
  have hQP := subset_add_closedBall_hausdorffDist hP hPne (by rwa [hausdorffEDist_comm])
  rw [hausdorffDist_comm] at hQP
  have h₁ := apply_le_apply_add_of_subset_add_closedBall hval hmot hmono Finset.univ b hr hZ
    (isCompact_closedBall _ _) (convex_closedBall _ _) hP hPc hQ hQc hQne (hB Q hQR)
    hausdorffDist_nonneg hd hPQ
  have h₂ := apply_le_apply_add_of_subset_add_closedBall hval hmot hmono Finset.univ b hr hZ
    (isCompact_closedBall _ _) (convex_closedBall _ _) hQ hQc hP hPc hPne (hB P hPR)
    hausdorffDist_nonneg hd hQP
  rw [abs_le, mul_div_assoc', div_mul_eq_mul_div] at *
  constructor <;> linarith

/-- **Increasing valuations are continuous.** On a finite-dimensional real normed space, a
valuation that is invariant under proper rigid motions and increasing on compact convex sets is
continuous for the Hausdorff metric. -/
theorem isHausdorffContinuous_of_monotone [FiniteDimensional ℝ E] (hval : IsConvexValuation φ)
    (hmot : IsMotionInvariant φ)
    (hmono : ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → K ⊆ M → φ K ≤ φ M) :
    IsHausdorffContinuous φ := by
  refine isHausdorffContinuous_iff_hausdorffDist.2 fun K hK hKc hKne ε hε ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨r, hr, C, hC⟩ := exists_abs_sub_le_mul_hausdorffDist hval hmot hmono (R + 1)
  have hKR : K ⊆ closedBall 0 (R + 1) := hR.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨min 1 (min r (ε / (|C| + 1))), lt_min one_pos (lt_min hr (by positivity)),
    fun L hL hLc hLne hd ↦ ?_⟩
  set ρ := hausdorffDist L K
  have hρ₀ : 0 ≤ ρ := hausdorffDist_nonneg
  -- `L` lies within distance `ρ < 1` of `K`, hence inside `closedBall 0 (R + 1)`.
  have hLR : L ⊆ closedBall 0 (R + 1) := by
    refine (subset_add_closedBall_hausdorffDist hK hKne
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hLne hKne hL.isBounded hK.isBounded)).trans ?_
    rintro _ ⟨k, hk, u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 (hR hk))
      (hu.trans (hd.trans_le (min_le_left _ _)).le))
  have h := hC L K hL hLc hLne hLR hK hKc hKne hKR (hd.le.trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hρε : ρ < ε / (|C| + 1) := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.dist_eq]
  calc |φ L - φ K| ≤ C * ρ := h
    _ ≤ (|C| + 1) * ρ := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hρ₀
    _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left hρε (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

end TauCeti
