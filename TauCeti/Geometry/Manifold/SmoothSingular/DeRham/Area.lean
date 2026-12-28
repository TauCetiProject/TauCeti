/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Area
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# Integrals of degree-two de Rham classes

The integrals `TauCeti.areaHom σ : H₂(X; ℤ) → ℝ` of a closed two-form `σ` depend only on its de Rham
class, and by de Rham's theorem they determine that class
(`TauCeti.mem_exactForms_iff_areaHom_eq_zero`). This file states both facts on cohomology: the map
`TauCeti.deRhamCohomology.areaHom : H²(X) → Hom(H₂(X; ℤ), ℝ)` is well defined and linear, and it is
injective.

## Main definitions

* `TauCeti.deRhamCohomology.areaHom`: the integrals of a degree-two de Rham class over the classes
  of `H₂(X; ℤ)`.

## Main results

* `TauCeti.deRhamCohomology.areaHom_injective`: a degree-two de Rham class is determined by its
  integrals.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.deRhamCohomology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X]

/-- The integrals of closed two-forms, as a linear map of the form. -/
private def areaClosedForms : closedForms I X 2 →ₗ[ℝ] secondHomology X →+ ℝ where
  toFun := TauCeti.areaHom
  map_add' := areaHom_add
  map_smul' := areaHom_smul

private theorem ker_mk_le_ker_areaClosedForms :
    LinearMap.ker (mk I (M := X) 2) ≤ LinearMap.ker (areaClosedForms (I := I) (X := X)) :=
  fun σ hσ ↦ by
    rw [LinearMap.mem_ker, mk_eq_zero_iff, mem_exactForms_iff_areaHom_eq_zero] at hσ
    exact LinearMap.mem_ker.2 hσ

variable (I X) in
/-- The **integrals of a degree-two de Rham class** over the classes of `H₂(X; ℤ)`: on the class of
a closed two-form `σ` this is `TauCeti.areaHom σ`. -/
def areaHom : deRhamCohomology I X 2 →ₗ[ℝ] secondHomology X →+ ℝ := by
  let q := mk I (M := X) 2
  exact (LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I X 2)
    (M₂ := deRhamCohomology I X 2) (M₃ := secondHomology X →+ ℝ) (f := q)
    (mk_surjective I (M := X) 2))
      (⟨areaClosedForms, ker_mk_le_ker_areaClosedForms⟩ :
        {g : closedForms I X 2 →ₗ[ℝ] secondHomology X →+ ℝ //
          LinearMap.ker q ≤ LinearMap.ker g})

/-- The integrals of the class of a closed two-form are the integrals of the form. -/
@[simp]
theorem areaHom_mk (σ : closedForms I X 2) :
    areaHom I X (mk I 2 σ) = TauCeti.areaHom σ := by
  rw [areaHom, LinearMap.equivOfSurjective_apply]
  rfl

variable (I X) in
/-- **De Rham's theorem in degree two.** A degree-two de Rham class is determined by its integrals
over the classes of `H₂(X; ℤ)`. -/
theorem areaHom_injective : Function.Injective (areaHom I X) :=
  (injective_iff_map_eq_zero _).2 fun c hc ↦ by
    obtain ⟨σ, rfl⟩ := mk_surjective I 2 c
    rwa [areaHom_mk, ← mem_exactForms_iff_areaHom_eq_zero, ← mk_eq_zero_iff] at hc

end TauCeti.deRhamCohomology
