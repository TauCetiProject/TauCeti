/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data

/-!
# The extended operator of a family of Floer data on the plane

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the perturbation `K_p` and the almost
complex structures `J_p(z, x)` on a symplectic vector space `V` depend on a parameter `p` in a
normed space `P`. The solutions of the family are the pairs `(p, u)` of a parameter and a solution
`u` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`. This file defines the linearization
of the equation at such a pair, the extended operator

`(ξ, μ) ↦ D_{p,u} ξ + ∂_p(Floer operator)(u) μ : W^{1,2}(ℂ, V) × P → L²(ℂ, V)`,

for the cylindrical weight of the plane. A family is regular when this operator is onto at all of
its solutions, which is weaker than surjectivity of the operators `D_{p,u}`: along a homotopy
between two regular data there are in general parameters at which `D_{p,u}` is not onto.

It is the operator `TauCeti.SymplecticForm.floerConformalSobolevExtendedOperator` of a family of
data on `L²`, specialized to the plane; the corresponding operator for the pair of pants is
`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`.

## Main definitions

* `TauCeti.SymplecticForm.floerPlaneExtendedOperator`: the extended operator of a family of data on
  the plane.

## Main results

* `TauCeti.SymplecticForm.floerParameterDeriv_eq_zero_of_exp_lt_norm`: for a family whose data on
  the cylindrical end do not depend on the parameter, the parameter derivative vanishes off a disc,
  where the data at any two parameters agree
  (`TauCeti.Floer.PSSPlane.planeFamily_eq_of_exp_lt_norm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open MeasureTheory Set
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The extended operator of a family of data on the plane.** For perturbations `K_p` and almost
complex structures `J_p(z, x)` on `ℂ` that depend on a parameter `p ∈ P`, it is the linearization at
`(p, u)` of the Floer equation in the pair of a parameter and a map,
`(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}(ℂ, V) × P → L²(ℂ, V)`, for the cylindrical weight of the plane.
Here `D_{p,u}` is the linearized Floer operator of the data at `p` and `S μ` is the derivative of
the Floer operator along `u` in the direction `μ` of the parameter. It is the extended operator of a
family of data on `L²` (`TauCeti.SymplecticForm.floerConformalSobolevExtendedOperator`) for the set
`univ`, the cylindrical weight and the data `(J_p, K_p(∂_s), K_p(∂_t))`. -/
noncomputable def floerPlaneExtendedOperator (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) :
    H1 V univ cylindricalWeight × P →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) :=
  ω.floerConformalSobolevExtendedOperator univ cylindricalWeight
    (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
    (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
    (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p

/-- The extended operator is the extended operator of a family of data on `L²`
(`TauCeti.SymplecticForm.floerConformalSobolevExtendedOperator`) for the data of the family. -/
theorem floerPlaneExtendedOperator_def (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : ω.floerPlaneExtendedOperator K J p u =
      ω.floerConformalSobolevExtendedOperator univ cylindricalWeight
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p :=
  (rfl)

section End

variable {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {O : Set P}

/-- Off the disc of heights at most `max T₀ 2` the parameter derivative of the family vanishes,
since there the data do not depend on the parameter. -/
theorem floerParameterDeriv_eq_zero_of_exp_lt_norm (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {p₀ : P} (hp₀ : p₀ ∈ O) (u : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
    ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p₀ z = 0 :=
  ω.floerParameterDeriv_eq_zero u (Filter.mem_of_superset (hO.mem_nhds hp₀) fun q hq ↦ by
    obtain ⟨hJq, hKq⟩ := planeFamily_eq_of_exp_lt_norm hKH hJeq hq hp₀ hz
    exact ⟨by simp only [hJq], by simp only [hKq], by simp only [hKq]⟩)

end End

end TauCeti.SymplecticForm
