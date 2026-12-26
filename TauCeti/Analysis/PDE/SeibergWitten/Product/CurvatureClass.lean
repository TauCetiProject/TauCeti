/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.Geometry.Manifold.SmoothSingular.AddCircleProd

/-!
# Labels on `(ℝ / pℤ) × Y` whose real class has a representative without circle component

Let `Y` be a boundaryless smooth manifold and `X = (ℝ / pℤ) × Y`, with the unit vector field
`∂ₛ = (1, 0)` of the circle factor. For a `Spinᶜ` structure on `X` twisted by a Hermitian line `E`,
with `e = c₁(E)`, canonical class `κ` and determinant class `l = 2e - κ`, let `F` be the real
curvature form of a solution of the unperturbed Seiberg–Witten equations, `F_A = i F`. The abstract
energy argument (`TauCeti.SeibergWitten.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`) shows that a
solution of the Dirac equation whose curvature satisfies `∫ F ∧ F ≥ 0` has `ι_{∂ₛ} F = 0`; on the
product with the product metric and `κ` pulled back from `Y`, Chern–Weil turns `d(e) ≥ 0` into
`∫ F ∧ F ≥ 0` (`TauCeti.SeibergWitten.`
`integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod`).
The closed form `-F / 2π` represents the real first Chern class of the determinant line, the real
image of `l`. This file shows that a label whose real determinant class has a closed representative
without circle component is pulled back from `Y`, two-torsion included
(`TauCeti.SeibergWitten.mem_range_singularCohomologyMap_snd_addCircle_of_interior_eq_zero`):

* the singular class of a closed form `α` with `ι_{∂ₛ} α = 0` is pulled back from `Y`
  (`TauCeti.deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`);
* the comparison of real cohomology computed from real chains with real cohomology computed from
  integral chains (`TopCat.restrictScalarsCohomologyMap` along `ℤ → ℝ`) is natural in the space
  (`TopCat.restrictScalarsCohomologyMap_naturality`), so it keeps pulled-back classes pulled back;
* a label is pulled back from `Y` as soon as the real image of `l` is, when `κ` is
  (`TauCeti.SeibergWitten.`
  `homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`).

Two links are not formalized here: the instantiation of the abstract energy argument for the
product `Spinᶜ` bundle on `X`, which needs the curvature of its spin connection, and the
identification of the real class of `-F / 2π` with the real image of `l` (Chern–Weil), which is a
hypothesis here. Together with them, this would say that a label that is not pulled back from `Y`
and has `d(e) ≥ 0` admits no solution of the unperturbed equations. The argument through the Euler
class of the determinant line, which does not need the second link, is
`TauCeti.SeibergWitten.exists_diracOperator_ne_zero_of_notMem_range_singularCohomologyMap_snd`.

## Main results

* `TauCeti.SeibergWitten.mem_range_singularCohomologyMap_snd_addCircle_of_interior_eq_zero`: if
  `κ` is pulled back from `Y` and the real image of `l = 2e - κ` is the class of a closed two-form
  `α` with `ι_{∂ₛ} α = 0`, then `e` is pulled back from `Y`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [SigmaCompactSpace Y]
  [IsManifold I ∞ Y] {p : ℝ} [Fact (0 < p)]
  {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

/-- **A label is pulled back from `Y` when its real determinant class has a representative without
circle component.** On `(ℝ / pℤ) × Y`, let `κ ∈ H²((ℝ / pℤ) × Y; ℤ)` be pulled back from `Y`, and
let `α` be a closed real two-form whose contraction with the unit field `∂ₛ = (1, 0)` of the circle
factor vanishes. If the singular class of `α`, read in real cohomology computed from integral
chains, is the real image of `l = 2e - κ`, then `e` is pulled back from `Y`, two-torsion included.
For a solution of the unperturbed Seiberg–Witten equations with `d(e) ≥ 0`, `α = -F / 2π` for its
real curvature form `F_A = i F`. -/
theorem mem_range_singularCohomologyMap_snd_addCircle_of_interior_eq_zero
    (α : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) α.val.val = 0)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hα : (TopCat.of (AddCircle p × Y)).restrictScalarsCohomologyMap (Int.castRingHom ℝ)
        (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) 2
        (deRhamHom (𝓘(ℝ).prod I) (AddCircle p × Y) 2 (deRhamCohomology.mk _ 2 α)) =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of (AddCircle p) ⊗
        TopCat.of Y)).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ
          (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))) 2 ((2 : ℤ) • e - κ)) :
    e ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom := by
  refine (homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff
    (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))
    (ModuleCat.injective_unitToRestrictScalars_iff.2 Int.cast_injective) hκ).1 ?_
  -- The real class of `α` is pulled back from a class `c` of `Y`, and the comparison is natural.
  -- The coefficients `ModuleCat.of ℝ ℝ` of the de Rham homomorphism are the monoidal unit
  -- `𝟙_ (ModuleCat ℝ)` of the comparison by definition, so `c` is a class over `𝟙_ (ModuleCat ℝ)`.
  obtain ⟨c, hc⟩ := deRhamHom_mk_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    (k := 1) α hι
  have h := ConcreteCategory.congr_hom (TopCat.restrictScalarsCohomologyMap_naturality
    (Int.castRingHom ℝ) (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ))
    (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2) c
  refine ⟨_, h.symm.trans ?_⟩
  rw [← hα]
  -- The object `TopCat.of (AddCircle p) ⊗ TopCat.of Y` is `TopCat.of (AddCircle p × Y)` by
  -- definition, so both sides apply the same comparison.
  exact congrArg (ConcreteCategory.hom
    ((TopCat.of (AddCircle p × Y)).restrictScalarsCohomologyMap (Int.castRingHom ℝ)
      (ModuleCat.unitToRestrictScalars (Int.castRingHom ℝ)) 2)) hc

end TauCeti.SeibergWitten
