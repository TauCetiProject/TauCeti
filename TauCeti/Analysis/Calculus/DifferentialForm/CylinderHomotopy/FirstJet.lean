/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# First jets of the cylinder homotopy operator along a map stationary in time

Let `T : E × ℝ → E'` be a `C²` map on `s ×ˢ [0, 1]`, for a convex set `s`, which is stationary in
time over a point `x₀ ∈ s`: `T (x₀, t) = w₀` for every `t ∈ [0, 1]`. Let `ω` be a form on `E'`
which is continuous at `w₀` and vanishes there. Then the cylinder homotopy operator of the
pullback of `ω` along `T`,

`x ↦ ∫₀¹ ω (T (x, t)) (∂ₜ T (x, t), ∂ₓ T (x, t) ·, …) dt`,

has zero derivative within `s` at `x₀`
(`TauCeti.hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq`). Indeed, the first factor
`ω (T (x, t))` tends to zero as `x → x₀`, uniformly in `t`, by continuity of `ω` at `w₀`; and the
time derivative `∂ₜ T (x, t)`, which vanishes at `x = x₀`, is `O(‖x - x₀‖)` uniformly in `t`, by
the mean value theorem applied to the derivative of `T`. Both uniformities come from compactness
of `[0, 1]` (`IsCompact.eventually_forall_of_forall_eventually`). Only one argument of the
pulled-back form sees the time direction (`TauCeti.norm_cylinderHomotopy_pullback_le`), so the
operator is `o(‖x - x₀‖)`.

On a manifold this says that the homotopy primitive `h (S^* η)` of a form `η` vanishing at a point
`y₀` has zero first jet over every point at which `S` is stationary with value `y₀`
(`TauCeti.hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §§6–7 (homotopy primitives and Moser's relative theorem).
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace TauCeti

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A function continuous within `s ×ˢ [0, 1]` at the points of the segment `{y₀} × [0, 1]`, of
norm at most `c` there, has norm less than `c + ε` along `{y} × [0, 1]` for every `y ∈ s` near
`y₀`, by compactness of `[0, 1]`. -/
private theorem eventually_forall_norm_lt {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] {f : X × ℝ → V} {s : Set X} {y₀ : X} {c : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousWithinAt f (s ×ˢ Icc 0 1) (y₀, t))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (y₀, t)‖ ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Icc (0 : ℝ) 1, y ∈ s → ‖f (y, t)‖ < c + ε := by
  have h : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → y ∈ s → ‖f (y, t)‖ < c + ε :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦
      (eventually_nhdsWithin_iff.1 ((hf t ht).norm.eventually
        (gt_mem_nhds (by linarith [hc t ht])))).mono fun p hp h₂ h₁ ↦ hp ⟨h₁, h₂⟩
  exact h.mono fun y hy t ht ↦ hy t ht ht

/-- If `T` is constant in time along a segment `{y} × [0, 1]` contained in `K`, its derivative
within `K` kills the time vector `(0, 1)` at every point of the segment. -/
private theorem fderivWithin_apply_eq_zero_of_forall_eq {T : E × ℝ → E'} {K : Set (E × ℝ)}
    {y : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hK : ∀ u ∈ Icc (0 : ℝ) 1, (y, u) ∈ K)
    (hT : DifferentiableWithinAt ℝ T K (y, t))
    (hconst : ∀ u ∈ Icc (0 : ℝ) 1, T (y, u) = T (y, t)) :
    fderivWithin ℝ T K (y, t) (0, 1) = 0 := by
  have h₁ : HasDerivWithinAt (T ∘ fun u ↦ (y, u)) (fderivWithin ℝ T K (y, t) (0, 1)) (Icc 0 1) t :=
    hT.hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t _ y).prodMk (hasDerivWithinAt_id t _)) hK
  have h₂ : HasDerivWithinAt (T ∘ fun u ↦ (y, u)) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (T (y, t))).congr (fun u hu ↦ hconst u hu) (hconst t ht)
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h₁ h₂

/-- Uniform bounds near a segment along which a `C²` map `T` is stationary in time: on
`s ∩ ball x₀ r` its derivative within `s ×ˢ [0, 1]` is bounded by `C`, and its time derivative
by `C ‖y - x₀‖`, by the mean value theorem for the derivative. -/
private theorem exists_norm_fderivWithin_le {T : E × ℝ → E'} {s : Set E} {x₀ : E}
    (hT : ContDiffOn ℝ 2 T (s ×ˢ Icc 0 1)) (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ (s ×ˢ Icc (0 : ℝ) 1)) (hx₀ : x₀ ∈ s)
    (hT₀ : ∀ t ∈ Icc (0 : ℝ) 1, T (x₀, t) = T (x₀, 0)) :
    ∃ C r, 0 ≤ C ∧ 0 < r ∧ ∀ y ∈ s ∩ ball x₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ T (s ×ˢ Icc 0 1) (y, t)‖ ≤ C ∧
        ‖fderivWithin ℝ T (s ×ˢ Icc 0 1) (y, t) (0, 1)‖ ≤ C * ‖y - x₀‖ := by
  set K := s ×ˢ Icc (0 : ℝ) 1
  set D := fderivWithin ℝ T K
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (x₀, t) ∈ K := ⟨hx₀, ht⟩
  have hD1 : ContDiffOn ℝ 1 D K := hT.fderivWithin hsu (by norm_num)
  have hD := hD1.continuousOn
  have hD2 := hD1.continuousOn_fderivWithin hsu le_rfl
  have hι : MapsTo (fun t : ℝ ↦ (x₀, t)) (Icc 0 1) K := fun t ht ↦ hseg t ht
  have hcι : ContinuousOn (fun t : ℝ ↦ (x₀, t)) (Icc 0 1) := by fun_prop
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD.comp hcι hι)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD2.comp hcι hι)
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1
    ((eventually_forall_norm_lt (fun t ht ↦ hD _ (hseg t ht)) hL one_pos).and
      (eventually_forall_norm_lt (fun t ht ↦ hD2 _ (hseg t ht)) hC one_pos))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨max (L + 1) (C + 1), r, le_max_of_le_left (by linarith), hr, fun y hy t ht ↦
    ⟨((hball y hy.2).1 t ht hy.1).le.trans (le_max_left _ _), ?_⟩⟩
  -- The time derivative vanishes at `x₀`, and `y ↦ D (y, t)` is `(C + 1)`-Lipschitz on
  -- `s ∩ ball x₀ r`.
  have hD₀ : D (x₀, t) (0, 1) = 0 := fderivWithin_apply_eq_zero_of_forall_eq ht hseg
    ((hT.differentiableOn (by norm_num)) _ (hseg t ht))
    fun u hu ↦ (hT₀ u hu).trans (hT₀ t ht).symm
  have hlip : ‖D (y, t) - D (x₀, t)‖ ≤ (C + 1) * ‖y - x₀‖ := by
    refine (hs.inter (convex_ball x₀ r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y ↦ D (y, t)) (f' := fun y ↦ (fderivWithin ℝ D K (y, t)).comp
        (.inl ℝ E ℝ)) (fun z hz ↦ ?_) (fun z hz ↦ ?_) ⟨hx₀, mem_ball_self hr⟩ hy
    · exact ((hD1.differentiableOn one_ne_zero _ ⟨hz.1, ht⟩).hasFDerivWithinAt).comp z
        (hasFDerivAt_prodMk_left z t).hasFDerivWithinAt fun z' hz' ↦ ⟨hz'.1, ht⟩
    · exact ((fderivWithin ℝ D K (z, t)).opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
          |>.trans ((hball z hz.2).2 t ht hz.1).le)
  have hnorm : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp
  calc ‖D (y, t) (0, 1)‖ = ‖(D (y, t) - D (x₀, t)) (0, 1)‖ := by
        rw [sub_apply, hD₀, sub_zero]
    _ ≤ ‖D (y, t) - D (x₀, t)‖ * ‖((0 : E), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max (L + 1) (C + 1) * ‖y - x₀‖ := by
        rw [hnorm, mul_one]
        exact hlip.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Zero first jet of the cylinder homotopy operator along a map stationary in time.** Let
`T : E × ℝ → E'` be `C²` on `s ×ˢ [0, 1]`, for a convex set `s` with `s ×ˢ [0, 1]` of unique
derivatives, and stationary in time over `x₀ ∈ s`: `T (x₀, t) = w₀` for `t ∈ [0, 1]`. Let `ω` be
a form on `E'`, continuous at `w₀` within a set `R` containing the image of `s ×ˢ [0, 1]`, with
`ω w₀ = 0`. Then the cylinder homotopy operator of the pullback `p ↦ ω (T p) ∘ D T p`, with the
derivative of `T` within `s ×ˢ [0, 1]`, has zero derivative within `s` at `x₀`. -/
theorem hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq {T : E × ℝ → E'} {s : Set E}
    {x₀ : E} {w₀ : E'} (hT : ContDiffOn ℝ 2 T (s ×ˢ Icc 0 1)) (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ (s ×ˢ Icc (0 : ℝ) 1)) (hx₀ : x₀ ∈ s)
    (hT₀ : ∀ t ∈ Icc (0 : ℝ) 1, T (x₀, t) = w₀) {ω : E' → E' [⋀^Fin (n + 1)]→L[ℝ] F}
    {R : Set E'} (hω : ContinuousWithinAt ω R w₀) (hR : MapsTo T (s ×ˢ Icc 0 1) R)
    (hω₀ : ω w₀ = 0) :
    HasFDerivWithinAt (cylinderHomotopy fun p ↦
        (ω (T p)).compContinuousLinearMap (fderivWithin ℝ T (s ×ˢ Icc 0 1) p))
      (0 : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) s x₀ := by
  have hT0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : T (x₀, t) = T (x₀, 0) :=
    (hT₀ t ht).trans (hT₀ 0 ⟨le_rfl, zero_le_one⟩).symm
  obtain ⟨C, r, hC, hr, hbound⟩ := exists_norm_fderivWithin_le hT hs hsu hx₀ hT0
  -- The form along the track of `T` is small near `x₀`, uniformly in time.
  have hωT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousWithinAt (fun p ↦ ω (T p)) (s ×ˢ Icc 0 1) (x₀, t) :=
    ContinuousWithinAt.comp (by rw [hT₀ t ht]; exact hω) (hT.continuousOn _ ⟨hx₀, ht⟩) hR
  have hω0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖ω (T (x₀, t))‖ ≤ 0 := by
    rw [hT₀ t ht, hω₀, norm_zero]
  -- Near `x₀` the operator is bounded by `B C ‖y - x₀‖ C ^ n` for any bound `B` of the form.
  have hf (y : E) (hy : y ∈ s ∩ ball x₀ r) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ω (T (y, t))‖ ≤ B) :
      ‖cylinderHomotopy (fun p ↦ (ω (T p)).compContinuousLinearMap
        (fderivWithin ℝ T (s ×ˢ Icc 0 1) p)) y‖ ≤ B * (C * ‖y - x₀‖) * C ^ n :=
    norm_cylinderHomotopy_pullback_le (Φ := T) (ω := ω) (D := fderivWithin ℝ T (s ×ˢ Icc 0 1))
      hB (fun t ht ↦ (hbound y hy t ht).2) fun t ht ↦
        ((fderivWithin ℝ T (s ×ˢ Icc 0 1) (y, t)).opNorm_comp_le _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
            |>.trans (hbound y hy t ht).1)
  have hf₀ : cylinderHomotopy (fun p ↦ (ω (T p)).compContinuousLinearMap
      (fderivWithin ℝ T (s ×ˢ Icc 0 1) p)) x₀ = 0 := by
    have h := hf x₀ ⟨hx₀, mem_ball_self hr⟩ hω0
    rwa [sub_self, norm_zero, mul_zero, mul_zero, zero_mul, norm_le_zero_iff] at h
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hP : 0 ≤ C * C ^ n := mul_nonneg hC (pow_nonneg hC n)
  have hε' : 0 < ε / (C * C ^ n + 1) := div_pos hε (by linarith)
  filter_upwards [nhdsWithin_le_nhds (eventually_forall_norm_lt hωT hω0 hε'), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds x₀ hr)] with y hy hys hyr
  rw [hf₀, sub_zero, zero_apply, sub_zero]
  calc _ ≤ ε / (C * C ^ n + 1) * (C * ‖y - x₀‖) * C ^ n :=
        hf y ⟨hys, hyr⟩ fun t ht ↦ (hy t ht hys).le.trans_eq (zero_add _)
    _ = ε / (C * C ^ n + 1) * (C * C ^ n) * ‖y - x₀‖ := by ring
    _ ≤ ε * ‖y - x₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

end TauCeti
