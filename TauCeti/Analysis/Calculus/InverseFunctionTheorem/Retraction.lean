/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# The inverse function theorem on a convex set with a Lipschitz retraction

Let `Q` be a convex subset of a real Banach space, such as a half-space or an orthant, and let `f`
be a map that is `C^n` on a relatively open subset of `Q` and has an invertible derivative `A`
within `Q` at a point `x ∈ Q`, possibly on the boundary. The inverse function theorem does not
apply to `f`, which is defined on `Q` only. If `Q` has a Lipschitz retraction `r`, the map
`f (r y) + A (y - r y)` extends `f` to the whole space, and near `x` it approximates the linear map
`A`: the increments of the correction cancel those of the linear part, so the error is the one of
`f` between `r y` and `r y'`. So it is a homeomorphism near `x`
(`ContDiffOn.exists_openPartialHomeomorph_eq_comp_retraction`), although it need not be
differentiable outside `Q`. No extension of `f` as a `C^n` map is needed.

Whether this homeomorphism carries `Q` to `Q` depends on `f`. When a homeomorphism `e` carries a set
`s` to a set `t` in this way and is `C^n` within `s` with invertible derivatives, its inverse is
`C^n` within `t` (`OpenPartialHomeomorph.IsImage.contDiffOn_symm`).

## Main results

* `ApproximatesLinearOn.comp_retraction`: the extension approximates the linear map that the
  original map approximates.
* `ContDiffOn.exists_ball_norm_fderivWithin_sub_lt`: derivatives within a set near a point.
* `ContDiffOn.exists_openPartialHomeomorph_eq_comp_retraction`: the inverse function theorem at a
  point of a convex set with a Lipschitz retraction.
* `OpenPartialHomeomorph.IsImage.contDiffOn_symm`: regularity of the inverse within a set.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff NNReal

/-- If `f` approximates the linear map `A` on `s` and `r` is a Lipschitz map from `t` to `s`, then
`y ↦ f (r y) + A (y - r y)` approximates `A` on `t`. -/
theorem ApproximatesLinearOn.comp_retraction {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    {A : E →L[𝕜] F} {s t : Set E} {c K : ℝ≥0} {r : E → E} (hf : ApproximatesLinearOn f A s c)
    (hr : LipschitzWith K r) (hrs : MapsTo r t s) :
    ApproximatesLinearOn (fun y => f (r y) + A (y - r y)) A t (c * K) := fun y hy z hz => by
  calc ‖f (r y) + A (y - r y) - (f (r z) + A (z - r z)) - A (y - z)‖
      = ‖f (r y) - f (r z) - A (r y - r z)‖ := by
        congr 1
        simp only [map_sub]
        abel
    _ ≤ c * ‖r y - r z‖ := hf _ (hrs hy) _ (hrs hz)
    _ ≤ c * (K * ‖y - z‖) := by
        gcongr
        simpa [dist_eq_norm] using hr.dist_le_mul y z
    _ = (c * K : ℝ≥0) * ‖y - z‖ := by push_cast; ring

/-- If `f` is `C^n`, `n ≠ 0`, on `Q ∩ U` with `U` open, and has derivative `A` within `Q` at `x`,
then on the part of `Q` in a small ball around `x` it is differentiable within `Q` with derivative
close to `A`. -/
theorem ContDiffOn.exists_ball_norm_fderivWithin_sub_lt {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {n : ℕ∞ω} {Q U : Set E} {f : E → F} {x : E} {A : E →L[𝕜] F} {c : ℝ}
    (hf : ContDiffOn 𝕜 n f (Q ∩ U)) (hn : n ≠ 0) (hU : IsOpen U) (hxU : x ∈ U)
    (hQ : UniqueDiffOn 𝕜 Q) (hxQ : x ∈ Q) (hA : HasFDerivWithinAt f A Q x) (hc : 0 < c) :
    ∃ δ > 0, ball x δ ⊆ U ∧ ∀ y ∈ Q ∩ ball x δ,
      ‖fderivWithin 𝕜 f Q y - A‖ < c ∧ DifferentiableWithinAt 𝕜 f Q y := by
  have hUQ : Q ∩ U ∈ 𝓝[Q] x := inter_mem_nhdsWithin Q (hU.mem_nhds hxU)
  have hfx : ContDiffWithinAt 𝕜 1 f Q x :=
    ((hf x ⟨hxQ, hxU⟩).mono_of_mem_nhdsWithin hUQ).of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  have hcont : ∀ᶠ y in 𝓝[Q] x, ‖fderivWithin 𝕜 f Q y - A‖ < c := by
    have h : ContinuousWithinAt (fderivWithin 𝕜 f Q) Q x :=
      (hfx.fderivWithin_right (m := 0) hQ (by simp) hxQ).continuousWithinAt
    rw [ContinuousWithinAt, hA.fderivWithin (hQ x hxQ)] at h
    simpa [dist_eq_norm] using h.eventually (ball_mem_nhds _ hc)
  have hdiff : ∀ᶠ y in 𝓝[Q] x, DifferentiableWithinAt 𝕜 f Q y := by
    simpa [insert_eq_of_mem hxQ] using
      (hfx.eventually (by simp)).mono fun y hy => hy.differentiableWithinAt one_ne_zero
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.and hdiff)
  obtain ⟨δ₂, hδ₂, hballU⟩ := Metric.isOpen_iff.1 hU x hxU
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (ball_subset_ball (min_le_right _ _)).trans hballU,
    fun y hy => hball₁ ⟨ball_subset_ball (min_le_left _ _) hy.2, hy.1⟩⟩

/-- **Inverse function theorem on a convex set.** Let `r` be a Lipschitz retraction of the space
onto the convex set `Q`, let `f` be `C^n`, `n ≠ 0`, on `Q ∩ U` with `U` open, and let the derivative
of `f` within `Q` at a point `x` of `Q ∩ U` be the linear equivalence `A`. Then the extension
`y ↦ f (r y) + A (y - r y)` of `f` is a homeomorphism `e` from a neighbourhood of `x` contained in
`U` onto an open set, and the derivatives of `f` within `Q` are invertible at the points of `Q` in
the source of `e`. -/
theorem ContDiffOn.exists_openPartialHomeomorph_eq_comp_retraction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω} {Q U : Set E} {f : E → F} {r : E → E} {K : ℝ≥0} {x : E}
    {A : E ≃L[ℝ] F} (hf : ContDiffOn ℝ n f (Q ∩ U)) (hn : n ≠ 0) (hU : IsOpen U) (hxU : x ∈ U)
    (hQ : Convex ℝ Q) (hQd : UniqueDiffOn ℝ Q) (hxQ : x ∈ Q) (hr : LipschitzWith K r)
    (hrQ : ∀ y, r y ∈ Q) (hrid : ∀ y ∈ Q, r y = y)
    (hA : HasFDerivWithinAt f (A : E →L[ℝ] F) Q x) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ e.source ⊆ U ∧
      (∀ y ∈ e.source, e y = f (r y) + A (y - r y)) ∧
      ∀ y ∈ Q ∩ e.source, (fderivWithin ℝ f Q y).IsInvertible := by
  -- A constant `c` with room for the Lipschitz constant of `r`.
  obtain ⟨c, hc, hcK, hcA⟩ : ∃ c : ℝ≥0, 0 < c ∧
      (Subsingleton E ∨ c * K < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹) ∧
      (Subsingleton E ∨ c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹) := by
    rcases A.subsingleton_or_nnNorm_symm_pos with hE | hpos
    · exact ⟨1, one_pos, Or.inl hE, Or.inl hE⟩
    · have hN : 0 < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ := inv_pos.2 hpos
      refine ⟨‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / (K + 2), by positivity, Or.inr ?_, Or.inr ?_⟩
      · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (lt_add_of_pos_right K two_pos) hN
      · exact div_lt_self hN (one_lt_two.trans_le le_add_self)
  obtain ⟨δ, hδ, hδU, hball⟩ :=
    hf.exists_ball_norm_fderivWithin_sub_lt hn hU hxU hQd hxQ hA (NNReal.coe_pos.2 hc)
  have hδK : 0 < δ / (K + 1) := by positivity
  have hle : δ / (K + 1) ≤ δ := div_le_self hδ.le (le_add_of_nonneg_left K.coe_nonneg)
  have hrball : ∀ y ∈ ball x (δ / (K + 1)), r y ∈ Q ∩ ball x δ := fun y hy => by
    refine ⟨hrQ y, ?_⟩
    have h := hr.dist_le_mul y x
    rw [hrid x hxQ] at h
    rw [mem_ball, lt_div_iff₀ (by positivity)] at hy
    refine mem_ball.2 (h.trans_lt ?_)
    nlinarith [dist_nonneg (x := y) (y := x)]
  have happ : ApproximatesLinearOn f (A : E →L[ℝ] F) (Q ∩ ball x δ) c := fun y hy z hz =>
    (hQ.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun p hp => (hball p hp).2.hasFDerivWithinAt.mono inter_subset_left)
      (fun p hp => (hball p hp).1.le) hz hy
  have happ' := happ.comp_retraction hr hrball
  refine ⟨happ'.toOpenPartialHomeomorph _ _ hcK isOpen_ball, mem_ball_self hδK,
    (ball_subset_ball hle).trans hδU, fun y _ => rfl, fun y hy => ?_⟩
  have hy' : ‖fderivWithin ℝ f Q y - A‖ < c := (hball y ⟨hy.1, ball_subset_ball hle hy.2⟩).1
  rcases hcA with hE | hcA
  · have : Subsingleton (E →L[ℝ] F) := ⟨fun p q => ContinuousLinearMap.ext fun v => by
      rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
    exact ⟨A, Subsingleton.elim _ _⟩
  · exact ContinuousLinearMap.isInvertible_of_norm_sub_lt A (lt_trans (by exact_mod_cast hy') hcA)

/-- **Regularity of the inverse within a set.** If a partial homeomorphism `e` carries `s` to `t`,
is `C^n` on `s` in its source and has invertible derivatives within `s` there, then its inverse is
`C^n` on `t` in its target. -/
theorem OpenPartialHomeomorph.IsImage.contDiffOn_symm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {n : ℕ∞} {e : OpenPartialHomeomorph E F} {s : Set E} {t : Set F}
    (h : e.IsImage s t) (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t)
    (he : ContDiffOn 𝕜 n e (e.source ∩ s))
    (hinv : ∀ x ∈ e.source ∩ s, (fderivWithin 𝕜 e s x).IsInvertible) :
    ContDiffOn 𝕜 n e.symm (e.target ∩ t) := by
  set S := e.source ∩ s
  set T := e.target ∩ t
  have hS : UniqueDiffOn 𝕜 S := by
    rw [show S = s ∩ e.source from inter_comm _ _]
    exact hs.inter e.open_source
  have hT : UniqueDiffOn 𝕜 T := by
    rw [show T = t ∩ e.target from inter_comm _ _]
    exact ht.inter e.open_target
  have hmaps : MapsTo e.symm T S := h.symm_mapsTo
  have hcont : ContinuousOn e.symm T := e.continuousOn_symm.mono inter_subset_left
  have hinvS : ∀ x ∈ S, (fderivWithin 𝕜 e S x).IsInvertible := fun x hx => by
    rw [show S = s ∩ e.source from inter_comm _ _,
      fderivWithin_inter (e.open_source.mem_nhds hx.1)]
    exact hinv x hx
  refine contDiffOn_iff_forall_nat_le.2 fun m hm => ?_
  induction m with
  | zero => exact contDiffOn_zero.2 hcont
  | succ m ih =>
    have he' : ContDiffOn 𝕜 (m + 1 : ℕ) e S := he.of_le (by exact_mod_cast hm)
    have hsymm : ∀ y ∈ T, HasFDerivWithinAt e.symm (fderivWithin 𝕜 e S (e.symm y)).inverse T y := by
      intro y hy
      obtain ⟨A, hA⟩ := hinvS _ (hmaps hy)
      have hd := ((he' _ (hmaps hy)).differentiableWithinAt (by simp)).hasFDerivWithinAt
      rw [← hA] at hd ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      exact hd.of_local_left_inverse
        (tendsto_nhdsWithin_iff.2 ⟨hcont y hy, eventually_mem_nhdsWithin.mono hmaps⟩) hy
        (eventually_mem_nhdsWithin.mono fun z hz => e.right_inv hz.1)
    push_cast at he' ⊢
    refine (contDiffOn_succ_iff_fderivWithin hT).2
      ⟨fun y hy => (hsymm y hy).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f₁ := fderivWithin 𝕜 e.symm T) ?_ fun y hy =>
      (hsymm y hy).fderivWithin (hT y hy)
    exact ((he'.fderivWithin hS le_rfl).comp (ih ((by simp : (m : ℕ∞) ≤ (m + 1 : ℕ)).trans hm))
      hmaps).clm_inverse fun y hy => hinvS _ (hmaps hy)
