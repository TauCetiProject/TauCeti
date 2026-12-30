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
injective. Closed forms with prescribed periods exist
(`TauCeti.exists_closedFormHomologyPeriod_eq`), so it is also surjective.

## Main definitions

* `TauCeti.deRhamCohomology.areaHom`: the integrals of a degree-two de Rham class over the classes
  of `H₂(X; ℤ)`.

## Main results

* `TauCeti.deRhamCohomology.areaHom_injective`: a degree-two de Rham class is determined by its
  integrals.
* `TauCeti.deRhamCohomology.areaHom_surjective`: every homomorphism `H₂(X; ℤ) → ℝ` gives the
  integrals of a degree-two de Rham class.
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

private theorem areaClosedForms_apply (σ : closedForms I X 2) :
    areaClosedForms σ = TauCeti.areaHom σ :=
  rfl

private theorem ker_mk_le_ker_areaClosedForms :
    LinearMap.ker (mk I (M := X) 2) ≤ LinearMap.ker (areaClosedForms (I := I) (X := X)) :=
  fun σ hσ ↦ by
    rw [LinearMap.mem_ker, mk_eq_zero_iff, mem_exactForms_iff_areaHom_eq_zero] at hσ
    rwa [LinearMap.mem_ker, areaClosedForms_apply]

variable (I X) in
/-- The **integrals of a degree-two de Rham class** over the classes of `H₂(X; ℤ)`: on the class of
a closed two-form `σ` this is `TauCeti.areaHom σ`. -/
def areaHom : deRhamCohomology I X 2 →ₗ[ℝ] secondHomology X →+ ℝ :=
  (mk I (M := X) 2).liftOfSurjective (R := ℝ) (M := closedForms I X 2)
    (M₂ := deRhamCohomology I X 2) (M₃ := secondHomology X →+ ℝ) (mk_surjective I 2)
    ⟨areaClosedForms, ker_mk_le_ker_areaClosedForms⟩

/-- The integrals of the class of a closed two-form are the integrals of the form. -/
@[simp]
theorem areaHom_mk (σ : closedForms I X 2) :
    areaHom I X (mk I 2 σ) = TauCeti.areaHom σ := by
  rw [areaHom, LinearMap.equivOfSurjective_apply, areaClosedForms_apply]

variable (I X) in
/-- **De Rham's theorem in degree two.** A degree-two de Rham class is determined by its integrals
over the classes of `H₂(X; ℤ)`. -/
theorem areaHom_injective : Function.Injective (areaHom I X) :=
  (injective_iff_map_eq_zero _).2 fun c hc ↦ by
    obtain ⟨σ, rfl⟩ := mk_surjective I 2 c
    rwa [areaHom_mk, ← mem_exactForms_iff_areaHom_eq_zero, ← mk_eq_zero_iff] at hc

variable (I X) in
/-- **De Rham's theorem in degree two, with prescribed integrals.** Every homomorphism
`H₂(X; ℤ) → ℝ` gives the integrals of a de Rham class of degree two. -/
theorem areaHom_surjective : Function.Surjective (areaHom I X) := fun g ↦ by
  obtain ⟨σ, hσ⟩ := exists_closedFormHomologyPeriod_eq (I := I) (M := X) (p := 2)
    (g.comp (uliftIntHomologyIso (TopCat.of X) 2).inv.hom.toAddMonoidHom)
  refine ⟨mk I 2 σ, AddMonoidHom.ext fun A ↦ ?_⟩
  rw [areaHom_mk, TauCeti.areaHom_apply, hσ]
  exact congrArg g ((uliftIntHomologyIso (TopCat.of X) 2).hom_inv_id_apply A)

end TauCeti.deRhamCohomology
