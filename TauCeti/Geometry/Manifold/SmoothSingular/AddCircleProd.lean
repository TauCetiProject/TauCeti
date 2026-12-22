/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.CircleProduct
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology

/-!
# The classes of closed forms on `S¹ × Y` without a circle component

Let `Y` be a boundaryless smooth manifold and `X = AddCircle p × Y`, with the unit vector field
`∂ₛ = (1, 0)` of the circle factor. A smooth closed form `α` on `X` with `ι_{∂ₛ} α = 0` is the
pullback along the projection `pr₂ : X → Y` of a closed form on `Y`
(`TauCeti.SmoothForm.exists_isClosed_and_mpullback_snd_eq_iff_interior_eq_zero`). So its de Rham
class is pulled back from `Y`
(`TauCeti.deRhamCohomology.mk_mem_range_map_snd_of_interior_eq_zero`), and, by the naturality of
the de Rham homomorphism (`TauCeti.deRhamHom_map`), so is its class in singular cohomology with
real coefficients (`TauCeti.deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`).
The projection is stated as `CartesianMonoidalCategory.snd` of
`TopCat.of (AddCircle p) ⊗ TopCat.of Y`, the form used by the cohomology of products with a circle
in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`.

For `k + 1 = 2` this is the cohomological form of the conclusion `ι_{∂ₛ} F = 0` of the energy
argument for the unperturbed Seiberg–Witten equations on `S¹ × Y`: a curvature form satisfying it
has a real class pulled back from `Y`.

## Main results

* `TauCeti.deRhamCohomology.mk_mem_range_map_snd_of_interior_eq_zero`: the de Rham class of a
  closed form with `ι_{∂ₛ} α = 0` is pulled back from `Y`.
* `TauCeti.deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`: so is its class
  in singular cohomology with real coefficients.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

variable {p : ℝ} [Fact (0 < p)] {k : ℕ}

namespace deRhamCohomology

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y]

/-- **Closed forms without a circle component have pulled-back classes.** On `AddCircle p × Y`,
the de Rham class of a smooth closed form `α` whose contraction with the unit field
`∂ₛ = (1, 0)` of the circle factor vanishes is pulled back from `Y` along the projection. -/
theorem mk_mem_range_map_snd_of_interior_eq_zero
    (α : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) (k + 1))
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) α.val.val = 0) :
    mk (𝓘(ℝ).prod I) (k + 1) α ∈
      LinearMap.range (map (I := 𝓘(ℝ).prod I) (I' := I) Prod.snd contMDiff_snd (k + 1)) := by
  obtain ⟨β, hβ, hβα⟩ := (SmoothForm.exists_isClosed_and_mpullback_snd_eq_iff_interior_eq_zero
    ((SmoothForm.isClosed_def _).2 ((mem_closedForms _ _).1 α.property))).2 hι
  refine ⟨mk I (k + 1) ⟨β, (mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 hβ)⟩, ?_⟩
  rw [map_mk]
  congr 1
  exact Subtype.ext ((closedForms.coe_mpullback _ _ _ _).trans hβα)

end deRhamCohomology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [SigmaCompactSpace Y]
  [IsManifold I ∞ Y]

/-- **Closed forms without a circle component have pulled-back real classes.** On
`AddCircle p × Y`, the singular class with real coefficients of a smooth closed form `α` whose
contraction with the unit field `∂ₛ = (1, 0)` of the circle factor vanishes is pulled back from
`Y` along the projection. -/
theorem deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    (α : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) (k + 1))
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) α.val.val = 0) :
    deRhamHom (𝓘(ℝ).prod I) (AddCircle p × Y) (k + 1) (deRhamCohomology.mk _ (k + 1) α) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
        (M := ModuleCat.of ℝ ℝ) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) (k + 1)).hom := by
  obtain ⟨c, hc⟩ := deRhamCohomology.mk_mem_range_map_snd_of_interior_eq_zero α hι
  -- The object `TopCat.of (AddCircle p) ⊗ TopCat.of Y` is `TopCat.of (AddCircle p × Y)`, and its
  -- projection `CartesianMonoidalCategory.snd` is `TopCat.ofHom ⟨Prod.snd, continuous_snd⟩`, by
  -- definition.
  have hsnd : CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y) =
      TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ := rfl
  exact ⟨deRhamHom I Y (k + 1) c, by rw [← hc, deRhamHom_map, hsnd]; rfl⟩

end TauCeti
