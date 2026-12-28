/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body.HausdorffContinuous
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
import TauCeti.Analysis.Convex.Segment.Sum
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Group.Pointwise
import TauCeti.Basic.NNReal.MonotoneAdditive
import TauCeti.Topology.Algebra.Monoid

/-!
# Increasing valuations: segments act linearly, and continuity

Let `φ` be a valuation on convex bodies (`TauCeti.IsConvexValuation`) that is invariant under
translations and increasing on nonempty convex bodies. The monotone form of Hadwiger's
characterization theorem concerns the special case of increasing valuations invariant under all
proper rigid motions, and makes no continuity assumption. This file proves, for the more general
functionals here, the two facts that supply the missing continuity.

**Segments act linearly.** For a convex body `K` and a segment `[u, v]`, the function
`t ↦ φ (K + t • [u, v])` is affine on `[0, ∞)` with nonnegative slope `φ (K + [u, v]) - φ K`.
For `u = 0` and `s, t ≥ 0`, the bodies `K + s • [0, v]` and `s • v + (K + t • [0, v])` have the
convex union `K + (s + t) • [0, v]` and the intersection `s • v + K`, so additivity and translation
invariance give Cauchy's functional equation for `t ↦ φ (K + t • [0, v]) - φ K`, which is
increasing and hence linear (`Monotone.apply_eq_mul_of_map_add`). A general segment is a translate
of one starting at `0`.

**Increasing valuations are continuous.** In a finite-dimensional real normed space, `φ` is
continuous for the Hausdorff metric. Finitely many centred segments `[-w i, w i]` have a Minkowski
sum `Q` containing the closed unit ball. For `0 ≤ t ≤ 1`, add `t • [-w i, w i]` one at a time to a
nonempty convex body `L` inside `closedBall 0 R`. Each step raises `φ` by `t` times a
quantity bounded, through monotonicity and translation invariance, by
`φ (closedBall 0 R + Q) - φ {0}`. If the Hausdorff distance from `K` to `L` is at most
`t ≤ 1`, then `K ⊆ L + t • Q`, so `φ K ≤ φ L + n t (φ (closedBall 0 R + Q) - φ {0})`, with `n` the
dimension, and symmetrically. For larger distances, both values lie between `φ {0}` and
`φ (closedBall 0 R)`, giving a Lipschitz bound on the whole family in the ball. No polytope
approximation is needed, and bodies of lower dimension need no separate treatment.

Translation invariance is a hypothesis of its own; invariance under proper rigid motions
(`TauCeti.IsMotionInvariant`) supplies it through `TauCeti.IsMotionInvariant.apply_vadd`.

## Main results

* `TauCeti.apply_add_add_smul_segment_add`: Cauchy's equation on `[0, ∞)` without monotonicity.
* `TauCeti.exists_abs_sub_le_mul_hausdorffDist`: in finite dimension, a Lipschitz bound on
  nonempty convex bodies inside each fixed ball.
* `TauCeti.apply_add_smul_segment_eq`: `φ (K + t • [u, v]) = φ K + t (φ (K + [u, v]) - φ K)` for
  `t ≥ 0`.
* `TauCeti.exists_apply_add_smul_segment_eq`: `φ (K + t • [u, v]) = φ K + a t` for all `t ≥ 0`,
  for some `a ≥ 0`.
* `TauCeti.isHausdorffContinuous_of_monotone`: an increasing translation-invariant valuation on a
  finite-dimensional real normed space is continuous on convex bodies.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 14.4.6,
  p. 628 (Hadwiger's characterization theorem, for continuous valuations).
* M. Kiderlen, *Introduction into integral geometry and stereology*, in E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in Mathematics 2068,
  Springer, 2013, Theorem 2.1, p. 24 (the monotone version, stated without proof, with a reference
  to Hadwiger's monograph).
* H. Hadwiger, *Vorlesungen über Inhalt, Oberfläche und Isoperimetrie*, Springer, 1957.
-/

public section

open Metric Module Set
open scoped NNReal Pointwise

namespace TauCeti

section Segment

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {φ : Set E → ℝ}

/-- The case `u = 0` of `TauCeti.apply_add_add_smul_segment_add`. -/
private theorem apply_add_add_smul_segment_zero_left_add (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (v : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    φ (K + (s + r) • segment ℝ 0 v) + φ K =
      φ (K + s • segment ℝ 0 v) + φ (K + r • segment ℝ 0 v) := by
  have hc (r : ℝ) : IsCompact (K + r • segment ℝ 0 v) := hK.add ((isCompact_segment ℝ 0 v).smul r)
  have hv (r : ℝ) : Convex ℝ (K + r • segment ℝ 0 v) := hKc.add ((convex_segment 0 v).smul r)
  have h := isConvexValuation_def.1 hval _ _ (hc s) (hv s) ((hc r).vadd (s • v))
    ((hv r).vadd (s • v)) (K.add_smul_segment_zero_left_union_vadd v hs hr ▸ hv _)
  rwa [K.add_smul_segment_zero_left_union_vadd v hs hr,
    hKc.add_smul_segment_zero_left_inter_vadd v hs hr,
    htr _ _ (hc r) (hv r), htr _ _ hK hKc] at h

private theorem apply_add_smul_segment_eq_sub
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (u v : E) (t : ℝ) :
    φ (K + t • segment ℝ u v) = φ (K + t • segment ℝ 0 (v - u)) := by
  rw [Set.add_smul_segment_eq_vadd]
  exact htr _ _ (hK.add ((isCompact_segment ℝ 0 _).smul t))
    (hKc.add ((convex_segment 0 _).smul t))

/-- For a convex body `K`, a segment `[u, v]` and `s, r ≥ 0`, a translation-invariant valuation
satisfies `φ (K + (s + r) • [u, v]) + φ K = φ (K + s • [u, v]) + φ (K + r • [u, v])`.
This is Cauchy's equation for the increment and requires no monotonicity. -/
theorem apply_add_add_smul_segment_add (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (u v : E) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    φ (K + (s + r) • segment ℝ u v) + φ K =
      φ (K + s • segment ℝ u v) + φ (K + r • segment ℝ u v) := by
  have h := apply_add_smul_segment_eq_sub htr hK hKc u v
  rw [h (s + r), h s, h r]
  exact apply_add_add_smul_segment_zero_left_add hval htr hK hKc _ hs hr

/-- The case `u = 0` of `TauCeti.apply_add_smul_segment_eq`. -/
private theorem apply_add_smul_segment_zero_left_eq (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    φ (K + t • segment ℝ 0 v) = φ K + t * (φ (K + segment ℝ 0 v) - φ K) := by
  have hc (r : ℝ) : IsCompact (K + r • segment ℝ 0 v) := hK.add ((isCompact_segment ℝ 0 v).smul r)
  have hv (r : ℝ) : Convex ℝ (K + r • segment ℝ 0 v) := hKc.add ((convex_segment 0 v).smul r)
  have hmonoP : Monotone fun r : ℝ≥0 ↦ φ (K + (r : ℝ) • segment ℝ 0 v) - φ K := by
    intro s r hsr
    rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    refine sub_le_sub_right (hmono _ _ (hc s) (hv s)
      ⟨k, (mem_add_smul_segment_zero_left_iff s.coe_nonneg v k).2
        ⟨0, ⟨le_rfl, s.coe_nonneg⟩, by simpa using hk⟩⟩ (hc r) (hv r) fun x hx ↦ ?_) _
    obtain ⟨α, ⟨h₀, h₁⟩, hx⟩ := (mem_add_smul_segment_zero_left_iff s.coe_nonneg v x).1 hx
    exact (mem_add_smul_segment_zero_left_iff r.coe_nonneg v x).2 ⟨α, ⟨h₀, h₁.trans hsr⟩, hx⟩
  have hlin := hmonoP.apply_eq_mul_of_map_add (fun s r ↦ by
    simp only [NNReal.coe_add]
    linarith [apply_add_add_smul_segment_add hval htr hK hKc 0 v
      s.coe_nonneg r.coe_nonneg]) t.toNNReal
  simp only [Real.coe_toNNReal _ ht, NNReal.coe_one, one_smul] at hlin
  linarith

/-- **Segments act linearly on increasing valuations.** Let `φ` be a valuation on convex bodies,
invariant under translations and increasing on nonempty convex bodies. For a convex body `K`, a
segment `[u, v]` and `t ≥ 0`, `φ (K + t • [u, v]) = φ K + t * (φ (K + [u, v]) - φ K)`. -/
theorem apply_add_smul_segment_eq (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (u v : E) {t : ℝ} (ht : 0 ≤ t) :
    φ (K + t • segment ℝ u v) = φ K + t * (φ (K + segment ℝ u v) - φ K) := by
  have h := apply_add_smul_segment_eq_sub htr hK hKc u v
  have h₁ := h 1
  simp only [one_smul] at h₁
  rw [h t, h₁, apply_add_smul_segment_zero_left_eq hval htr hmono hK hKc _ ht]

/-- **Segments act linearly on increasing valuations**, existence form. Let `φ` be a valuation on
convex bodies, invariant under translations and increasing on nonempty convex bodies. For a convex
body `K` and a segment `[u, v]` there is `a ≥ 0` with `φ (K + t • [u, v]) = φ K + a * t` for every
`t ≥ 0`; it is `a = φ (K + [u, v]) - φ K` (`TauCeti.apply_add_smul_segment_eq`). -/
theorem exists_apply_add_smul_segment_eq (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (u v : E) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → φ (K + t • segment ℝ u v) = φ K + a * t := by
  refine ⟨φ (K + segment ℝ u v) - φ K, ?_, fun t ht ↦ by
    rw [apply_add_smul_segment_eq hval htr hmono hK hKc u v ht, mul_comm]⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp
  have h₁ := K.add_smul_segment_eq_vadd (1 : ℝ) u v
  simp only [one_smul] at h₁
  have hc : IsCompact (K + segment ℝ 0 (v - u)) := hK.add (isCompact_segment ℝ 0 _)
  have hv : Convex ℝ (K + segment ℝ 0 (v - u)) := hKc.add (convex_segment 0 _)
  rw [h₁, htr _ _ hc hv, sub_nonneg]
  exact hmono _ _ hK hKc ⟨k, hk⟩ hc hv (subset_add_left K (left_mem_segment ℝ 0 (v - u)))

end Segment

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}

/-- A Minkowski sum of dilated centred segments `∑ i ∈ s, r • [-w i, w i]` is compact and convex
and contains `0`. -/
private theorem sum_smul_segment_neg_spec {ι : Type*} (s : Finset ι) (w : ι → E) (r : ℝ) :
    IsCompact (∑ i ∈ s, r • segment ℝ (-w i) (w i)) ∧
      Convex ℝ (∑ i ∈ s, r • segment ℝ (-w i) (w i)) ∧
      (0 : E) ∈ ∑ i ∈ s, r • segment ℝ (-w i) (w i) :=
  ⟨s.isCompact_sum fun _ _ ↦ (isCompact_segment ℝ _ _).smul r,
    convex_sum _ fun _ _ ↦ (convex_segment _ _).smul r,
    Finset.sum_induction _ (fun A : Set E ↦ (0 : E) ∈ A)
      (fun _ _ ha hb ↦ by simpa using add_mem_add ha hb) zero_mem_zero fun i _ ↦
        ⟨0, by simpa using mem_segment_sub_add (𝕜 := ℝ) (0 : E) (w i), smul_zero r⟩⟩

/-- Adding the dilates `t • [-w i, w i]`, `i ∈ s`, of finitely many centred segments to a nonempty
convex body `M` raises an increasing translation-invariant valuation `φ` by at most `#s * t` times
what adding the full segments raises it by, for `0 ≤ t ≤ 1`. -/
private theorem apply_add_sum_smul_segment_le (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M)
    {ι : Type*} (s : Finset ι) (w : ι → E) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {M : Set E}
    (hM : IsCompact M) (hMc : Convex ℝ M) (hMne : M.Nonempty) :
    φ (M + ∑ i ∈ s, t • segment ℝ (-w i) (w i)) ≤
      φ M + s.card * t * (φ (M + ∑ i ∈ s, segment ℝ (-w i) (w i)) - φ M) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hSc, hSv, hS0⟩ := sum_smul_segment_neg_spec s w 1
    simp only [one_smul] at hSc hSv hS0
    set S : ι → Set E := fun i ↦ segment ℝ (-w i) (w i) with hS
    have h0 : (0 : E) ∈ S i := by simpa [hS] using mem_segment_sub_add (𝕜 := ℝ) (0 : E) (w i)
    -- `M' = M + t • S i` is the body after the first step; `Y` bounds every later one.
    set M' := M + t • S i
    have hM'c : IsCompact M' := hM.add ((isCompact_segment ℝ _ _).smul t)
    have hM'v : Convex ℝ M' := hMc.add ((convex_segment _ _).smul t)
    have hMM' : M ⊆ M' := subset_add_left M ⟨0, h0, smul_zero t⟩
    have hMi_c : IsCompact (M + S i) := hM.add (isCompact_segment ℝ _ _)
    have hMi_v : Convex ℝ (M + S i) := hMc.add (convex_segment _ _)
    have hY_c : IsCompact (M + S i + ∑ j ∈ s, S j) := hMi_c.add hSc
    have hY_v : Convex ℝ (M + S i + ∑ j ∈ s, S j) := hMi_v.add hSv
    have hstep : φ M' = φ M + t * (φ (M + S i) - φ M) :=
      apply_add_smul_segment_eq hval htr hmono hM hMc _ _ ht₀
    have h₁ : φ (M' + ∑ j ∈ s, S j) ≤ φ (M + S i + ∑ j ∈ s, S j) := by
      refine hmono _ _ (hM'c.add hSc) (hM'v.add hSv) ((hMne.mono hMM').add ⟨0, hS0⟩) hY_c hY_v
        (add_subset_add_right (add_subset_add_left fun x ⟨y, hy, hxy⟩ ↦ ?_))
      rw [← hxy]
      exact (convex_segment _ _).smul_mem_of_zero_mem h0 hy ⟨ht₀, ht₁⟩
    have h₂ : φ (M + S i) ≤ φ (M + S i + ∑ j ∈ s, S j) :=
      hmono _ _ hMi_c hMi_v (hMne.add ⟨_, h0⟩) hY_c hY_v (subset_add_left _ hS0)
    have h₃ : φ M ≤ φ M' := hmono _ _ hM hMc hMne hM'c hM'v hMM'
    have hih := ih hM'c hM'v (hMne.mono hMM')
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc, ← add_assoc,
      Finset.card_insert_of_notMem hi]
    have := mul_le_mul_of_nonneg_left (show φ (M' + ∑ j ∈ s, S j) - φ M' ≤
      φ (M + S i + ∑ j ∈ s, S j) - φ M by linarith) (by positivity : (0 : ℝ) ≤ s.card * t)
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ (φ M)) ht₀
    push_cast
    linarith

private theorem apply_singleton_zero_le
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M)
    {L : Set E} (hL : IsCompact L) (hLc : Convex ℝ L) (hLne : L.Nonempty) : φ {0} ≤ φ L := by
  obtain ⟨y, hy⟩ := hLne
  have := htr y {0} isCompact_singleton (convex_singleton 0)
  rw [vadd_set_singleton, vadd_eq_add, add_zero] at this
  rw [← this]
  exact hmono _ _ isCompact_singleton (convex_singleton y) (singleton_nonempty y) hL hLc
    (singleton_subset_iff.2 hy)

/-- The local Lipschitz bound: let `Q = ∑ i, [-w i, w i]` contain the closed unit ball. For
nonempty convex bodies `K` and `L` at Hausdorff distance at most `t ≤ 1`, with `L` inside a
convex body `B`, an increasing translation-invariant valuation satisfies
`φ K ≤ φ L + n t (φ (B + Q) - φ {0})`, where `n` is the number of segments. -/
private theorem apply_le_apply_add_of_hausdorffDist_le (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M)
    {n : ℕ} {w : Fin n → E} (hw : closedBall (0 : E) 1 ⊆ ∑ i, segment ℝ (-w i) (w i))
    {B K L : Set E} (hB : IsCompact B) (hBc : Convex ℝ B) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKne : K.Nonempty) (hL : IsCompact L) (hLc : Convex ℝ L) (hLne : L.Nonempty) (hLB : L ⊆ B)
    {t : ℝ} (ht₁ : t ≤ 1) (hKL : hausdorffDist K L ≤ t) :
    φ K ≤ φ L + n * t * (φ (B + ∑ i, segment ℝ (-w i) (w i)) - φ {0}) := by
  have ht₀ := hausdorffDist_nonneg.trans hKL
  obtain ⟨hsc, hsv, -⟩ := sum_smul_segment_neg_spec Finset.univ w t
  obtain ⟨hQc, hQv, hQ0⟩ := sum_smul_segment_neg_spec Finset.univ w 1
  simp only [one_smul] at hQc hQv hQ0
  -- `K ⊆ L + t • Q`.
  have hsub : K ⊆ L + ∑ i, t • segment ℝ (-w i) (w i) := by
    refine (hL.subset_add_closedBall_hausdorffDist
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hKne hLne hK.isBounded hL.isBounded)).trans ?_
    have h := smul_set_mono (a := t) hw
    rw [smul_unitClosedBall_of_nonneg ht₀, Finset.smul_sum] at h
    exact add_subset_add_left ((closedBall_subset_closedBall hKL).trans h)
  have hLt := apply_add_sum_smul_segment_le hval htr hmono Finset.univ w ht₀ ht₁ hL hLc hLne
  rw [Finset.card_univ, Fintype.card_fin] at hLt
  have h₁ : φ K ≤ φ (L + ∑ i, t • segment ℝ (-w i) (w i)) :=
    hmono _ _ hK hKc hKne (hL.add hsc) (hLc.add hsv) hsub
  have h₂ : φ (L + ∑ i, segment ℝ (-w i) (w i)) ≤ φ (B + ∑ i, segment ℝ (-w i) (w i)) :=
    hmono _ _ (hL.add hQc) (hLc.add hQv) (hLne.add ⟨0, hQ0⟩) (hB.add hQc) (hBc.add hQv)
      (add_subset_add_right hLB)
  have h₃ := apply_singleton_zero_le htr hmono hL hLc hLne
  have := mul_le_mul_of_nonneg_left (show φ (L + ∑ i, segment ℝ (-w i) (w i)) - φ L ≤
    φ (B + ∑ i, segment ℝ (-w i) (w i)) - φ {0} by linarith) (by positivity : (0 : ℝ) ≤ n * t)
  linarith

/-- In a finite-dimensional real normed space, a translation-invariant valuation `φ` increasing
on nonempty convex bodies satisfies `|φ K - φ L| ≤ C * hausdorffDist K L` for all nonempty convex
bodies `K` and `L` in `closedBall 0 R`, with `C ≥ 0` depending only on `φ` and `R`. -/
theorem exists_abs_sub_le_mul_hausdorffDist [FiniteDimensional ℝ E] (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K L : Set E, IsCompact K → Convex ℝ K → K.Nonempty →
      K ⊆ closedBall 0 R → IsCompact L → Convex ℝ L → L.Nonempty → L ⊆ closedBall 0 R →
      |φ K - φ L| ≤ C * hausdorffDist K L := by
  obtain ⟨w, hw⟩ := exists_closedBall_subset_sum_segment (E := E)
  set C := (finrank ℝ E : ℝ) * (φ (closedBall 0 R + ∑ i, segment ℝ (-w i) (w i)) - φ {0})
  set D := max (max C 0) (φ (closedBall 0 R) - φ {0})
  have hD : 0 ≤ D := (le_max_right C 0).trans (le_max_left _ _)
  refine ⟨D, hD, fun K L hK hKc hKne hKR hL hLc hLne hLR ↦ ?_⟩
  rcases le_total (hausdorffDist K L) 1 with hKL | hKL
  · have hCD : C ≤ D := (le_max_left C 0).trans (le_max_left _ _)
    have h₁ := apply_le_apply_add_of_hausdorffDist_le hval htr hmono hw (isCompact_closedBall 0 R)
      (convex_closedBall 0 R) hK hKc hKne hL hLc hLne hLR hKL le_rfl
    have h₂ := apply_le_apply_add_of_hausdorffDist_le hval htr hmono hw (isCompact_closedBall 0 R)
      (convex_closedBall 0 R) hL hLc hLne hK hKc hKne hKR hKL (hausdorffDist_comm.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hCD hausdorffDist_nonneg)
    rw [abs_sub_le_iff]
    dsimp [C]
    constructor <;> linarith
  · refine le_trans ?_ (le_mul_of_one_le_right hD hKL)
    refine le_trans ?_ (le_max_right _ _)
    have hKB := hmono _ _ hK hKc hKne (isCompact_closedBall 0 R) (convex_closedBall 0 R) hKR
    have hLB := hmono _ _ hL hLc hLne (isCompact_closedBall 0 R) (convex_closedBall 0 R) hLR
    exact abs_sub_le_iff.2
      ⟨sub_le_sub hKB (apply_singleton_zero_le htr hmono hL hLc hLne),
       sub_le_sub hLB (apply_singleton_zero_le htr hmono hK hKc hKne)⟩

/-- **Increasing valuations are continuous.** In a finite-dimensional real normed space, a
valuation on convex bodies that is invariant under translations and increasing on nonempty convex
bodies is continuous for the Hausdorff metric. -/
theorem isHausdorffContinuous_of_monotone [FiniteDimensional ℝ E] (hval : IsConvexValuation φ)
    (htr : ∀ (x : E) (K : Set E), IsCompact K → Convex ℝ K → φ (x +ᵥ K) = φ K)
    (hmono : ∀ K M : Set E, IsCompact K → Convex ℝ K → K.Nonempty → IsCompact M → Convex ℝ M →
      K ⊆ M → φ K ≤ φ M) :
    IsHausdorffContinuous φ := by
  rw [isHausdorffContinuous_iff_hausdorffDist]
  intro K hK hKc hKne ε hε
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 0 + 1
  obtain ⟨C, hC0, hbound⟩ := exists_abs_sub_le_mul_hausdorffDist hval htr hmono R
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun L hL hLc hLne hLK ↦ ?_⟩
  set δ := min 1 (ε / (C + 1))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hKR : K ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (by linarith [le_max_left R₀ 0]))
  have hLR : L ⊆ closedBall 0 R := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hy hLK
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hLne hKne hL.isBounded hK.isBounded)
    have hx' := mem_closedBall.1 (hR₀ hx)
    rw [mem_closedBall]
    linarith [dist_triangle y x 0, le_max_left R₀ 0]
  have h₃ : C * δ < ε :=
    calc C * δ ≤ C * (ε / (C + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  rw [Real.dist_eq]
  exact (hbound L K hL hLc hLne hLR hK hKc hKne hKR).trans_lt
    ((mul_le_mul_of_nonneg_left hLK.le hC0).trans_lt h₃)

end Continuity

end TauCeti
