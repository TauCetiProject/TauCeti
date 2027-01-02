/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ExtendedOperator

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

## Main results

In the namespace `TauCeti.SymplecticForm`, for a family of data with the same ends:

* `pairOfPantsFamily_eq_of_notMem_truncation`: off a compact subset of `S` the data do not depend on
  the parameter.
* `floerParameterDeriv_eq_zero_of_notMem_truncation`: there the parameter derivative vanishes.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open MeasureTheory Set TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The extended operator of a family of data on the pair of pants.** For perturbations `K_p` and
almost complex structures `J_p(z, x)` on `S = ℂ ∖ {0, 1}` that depend on a parameter `p ∈ P`, it is
the linearization at `(p, u)` of the Floer equation in the pair of a parameter and a map,
`(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}_0(S) × P → L²(S)`, for the cylindrical weight on `S`. Here
`D_{p,u}` is the linearized Floer operator of the data at `p` and `S μ` is the derivative of the
Floer operator along `u` in the direction `μ` of the parameter. It is the extended operator of a
family of data on `L²` (`TauCeti.SymplecticForm.floerConformalSobolevExtendedOperator`) for the set
`S`, the cylindrical weight and the data `(J_p, K_p(∂_s), K_p(∂_t))`. -/
noncomputable def floerPairOfPantsExtendedOperator (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : H1 V thricePuncturedSphereReal cylindricalWeight × P →L[ℝ]
      Lp V 2 (volume.restrict thricePuncturedSphereReal) :=
  ω.floerConformalSobolevExtendedOperator thricePuncturedSphereReal cylindricalWeight
    (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
    (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
    (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p

/-- The extended operator is the extended operator of a family of data on `L²`
(`TauCeti.SymplecticForm.floerConformalSobolevExtendedOperator`) for the data of the family. -/
theorem floerPairOfPantsExtendedOperator_def (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : ω.floerPairOfPantsExtendedOperator K J p u =
      ω.floerConformalSobolevExtendedOperator thricePuncturedSphereReal cylindricalWeight
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p :=
  (rfl)

section Core

variable {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {O : Set P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ V] in
/-- **Off the compact core the data of a family with fixed ends do not depend on the parameter.**
For `p ∈ O` let `K_p` be `H_q(t) dt` beyond the height `T₀` on every end `q`, and let `J_p` be
`J_r(t, x)` there, in the positive end charts, for the same `H_q` and `J_r`. Over the points of `S`
outside the truncation at the height `max T₀ 2` the data at any two parameters in `O` are equal. -/
theorem pairOfPantsFamily_eq_of_notMem_truncation
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {p p' : P} (hp : p ∈ O) (hp' : p' ∈ O) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzT : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) :
    J p z = J p' z ∧
      K p (Complex.equivRealProdCLM.symm z) = K p' (Complex.equivRealProdCLM.symm z) := by
  obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  refine ⟨?_, (eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH p hp r)
    hr.le).trans (eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH p' hp' r)
      hr.le).symm⟩
  have hζ : T₀ ≤ (positiveEndCoord r z).1 := (le_max_left _ _).trans hr.le
  have hzζ := positiveEndChart_positiveEndCoord r
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
  rw [← hzζ, hJeq p hp r _ hζ, hJeq p' hp' r _ hζ]

/-- Off the compact core the parameter derivative of a family with fixed ends vanishes, since there
the data do not depend on the parameter. -/
theorem floerParameterDeriv_eq_zero_of_notMem_truncation (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {p₀ : P} (hp₀ : p₀ ∈ O) (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzT : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) :
    ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p₀ z = 0 :=
  ω.floerParameterDeriv_eq_zero u (Filter.mem_of_superset (hO.mem_nhds hp₀) fun q hq ↦ by
    obtain ⟨hJq, hKq⟩ := pairOfPantsFamily_eq_of_notMem_truncation hKH hJeq hq hp₀ hz hzT
    exact ⟨by simp only [hJq], by simp only [hKq], by simp only [hKq]⟩)

end Core

end TauCeti.SymplecticForm
