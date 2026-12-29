/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter

/-!
# The extended operator of a family of Floer data on the pair of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the perturbation
`K_p` and the almost complex structures `J_p(z, x)` on a symplectic vector space `V` depend on a
parameter `p` in a normed space `P`. The solutions of the family are the pairs `(p, u)` of a
parameter and a solution `u` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`. This file
defines the linearization of the equation at such a pair, the extended operator

`(ξ, μ) ↦ D_{p,u} ξ + ∂_p(Floer operator)(u) μ : W^{1,2}_0(S) × P → L²(S)`.

A family is regular when this operator is onto at all of its solutions, which is weaker than
surjectivity of the operators `D_{p,u}`: along a homotopy between two regular data there are in
general parameters at which `D_{p,u}` is not onto.

## Main definitions

* `TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`: the extended operator of a family of
  data on the pair of pants.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The extended operator of a family of data on the pair of pants.** For perturbations `K_p` and
almost complex structures `J_p(z, x)` on `S = ℂ ∖ {0, 1}` that depend on a parameter `p ∈ P`, it is
the linearization at `(p, u)` of the Floer equation in the pair of a parameter and a map,
`(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}_0(S) × P → L²(S)`, for the cylindrical weight on `S`. Here
`D_{p,u}` is the linearized Floer operator of the data at `p`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`) and `S μ` is the derivative of the Floer
operator along `u` in the direction `μ` of the parameter
(`TauCeti.SymplecticForm.floerParameterOperator`). -/
noncomputable def floerPairOfPantsExtendedOperator (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : H1 V thricePuncturedSphereReal cylindricalWeight × P →L[ℝ]
      Lp V 2 (volume.restrict thricePuncturedSphereReal) :=
  (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).coprod
    (ω.floerParameterOperator thricePuncturedSphereReal
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p)

/-- The extended operator is the coproduct of the linearized operator and the parameter
derivative. -/
theorem floerPairOfPantsExtendedOperator_def (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : ω.floerPairOfPantsExtendedOperator K J p u =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).coprod
      (ω.floerParameterOperator thricePuncturedSphereReal
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p) :=
  (rfl)

/-- The extended operator sends `(ξ, μ)` to `D_{p,u} ξ + S μ`. -/
@[simp]
theorem floerPairOfPantsExtendedOperator_apply (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) (x : H1 V thricePuncturedSphereReal cylindricalWeight × P) :
    ω.floerPairOfPantsExtendedOperator K J p u x =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u x.1 +
        ω.floerParameterOperator thricePuncturedSphereReal
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p x.2 :=
  (rfl)

/-- The extended operator of a constant family of data is the linearized operator of the datum,
applied to the first component. -/
@[simp]
theorem floerPairOfPantsExtendedOperator_const (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (p : P) (u : ℝ × ℝ → V) :
    ω.floerPairOfPantsExtendedOperator (fun _ ↦ K) (fun _ ↦ J) p u =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
          (ContinuousLinearMap.fst ℝ _ P) := by
  rw [floerPairOfPantsExtendedOperator_def, coprod_floerParameterOperator_const]

end TauCeti.SymplecticForm
