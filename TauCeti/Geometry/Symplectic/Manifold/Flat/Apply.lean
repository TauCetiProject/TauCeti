/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Evaluating flat maps of two-forms

The flat map `σ♭_x` of a two-form `σ` (`TauCeti.SmoothTwoForm.flat`) evaluates as the form,
`σ♭_x v w = σ_x(v, w)`. This file records two readings of it that recur in contact and
symplectic geometry.

* For the exterior derivative of a one-form `α`, the flat map of `dα` is the bilinear form
  `(v, w) ↦ dα(v, w)` (`TauCeti.SmoothTwoForm.flat_mextDerivₗ_apply`).
* In the preferred trivialization of the tangent bundle at `x₀`, whose base set contains `x`, the
  flat map at `x` is read through the inverse trivialization in both arguments
  (`TauCeti.SmoothTwoForm.inCoordinates_flat_apply`). Along a `C^n` map `b`, these coordinate
  expressions depend `C^n` on the parameter
  (`TauCeti.SmoothTwoForm.contMDiffAt_inCoordinates_flat`), in the form consumed by constructions
  that prescribe bilinear forms in tangent coordinates.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The flat map of the exterior derivative of a one-form `α` is the bilinear form
`(v, w) ↦ dα(v, w)`. -/
theorem flat_mextDerivₗ_apply (α : SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    flat (mextDerivₗ I 1 α) x v w = mextDeriv α.val x ![v, w] := by
  rw [flat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

/-- In the tangent coordinates at `x₀`, the flat map of a two-form at a point `x` of the base set
is read through the inverse trivialization in both arguments. -/
theorem inCoordinates_flat_apply (σ : SmoothTwoForm I M) {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (a b : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M ℝ y) x₀ x x₀ x (σ.flat x) a b =
      (σ.flat x : E →L[ℝ] E →L[ℝ] ℝ) ((trivializationAt E (TangentSpace I) x₀).symm x a)
        ((trivializationAt E (TangentSpace I) x₀).symm x b) := by
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) (ϕ := σ.flat x) hx hx (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

/-- **Flat maps along a map, in tangent coordinates.** Along a map `b : N → M` which is `C^n` at
`m₀`, for `n ≤ ∞`, the flat maps of a two-form at `b m`, read in the tangent coordinates at
`b m₀`, depend `C^n` on `m` at `m₀`. -/
theorem contMDiffAt_inCoordinates_flat {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} [ENat.LEInfty n] (σ : SmoothTwoForm I M) {b : N → M}
    {m₀ : N} (hb : ContMDiffAt J I n b m₀) :
    ContMDiffAt J 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun m ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) (b m₀) (b m) (b m₀) (b m)
        (σ.flat (b m))) m₀ :=
  ((contMDiffAt_hom_bundle _).1 (contMDiffAt_sectionAlong_flat (σ := fun _ ↦ σ)
    (((σ.contMDiff.contMDiffAt).of_le ENat.LEInfty.out).comp m₀ hb))).2

end TauCeti.SmoothTwoForm
