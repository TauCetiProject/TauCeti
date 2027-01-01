/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Weighted
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
import TauCeti.LinearAlgebra.Prod

/-!
# The extended operator of a family of Floer data on `L²`

Let `(J_q, K_{s,q}, K_{t,q})` be Floer data on a set `U` of the plane that depend on a parameter
`q` in a normed space `P`, and let `ρ` be a conformal weight on `U`. The solutions of the family
are the pairs `(q, u)` of a parameter and a solution `u` of the Floer equation of the data at `q`.
This file defines the linearization of the equation at such a pair, the extended operator

`(ξ, μ) ↦ D_{q,u} ξ + S μ : W^{1,2}_0(U, V) × P → L²(U, V)`,

where `D_{q,u}` is the linearized Floer operator of the data at `q` for the weight `ρ` and `S` is
the derivative of the Floer operator in the parameter. Here `W^{1,2}_0(U, V)` is the closure of the
test sections on `U` in the `W^{1,2}` norm of the weight `ρ` (`TauCeti.ConformalSobolev.H1`). A
family is regular when this operator is onto at all of its solutions. The plane and the pair of
pants specialize it to their domains and weights.

The corresponding operator on `W^{1,p}` is `TauCeti.SymplecticForm.floerConformalExtendedOperator`.

## Main definitions

* `TauCeti.SymplecticForm.floerConformalSobolevExtendedOperator`: the extended operator of a family
  of Floer data on `L²`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `floerConformalSobolevExtendedOperator_const`: for a constant family of data the extended operator
  is the linearized operator applied to the first component.
* `surjective_floerConformalSobolevExtendedOperator_of_surjective`: the extended operator is onto if
  `D_{q,u}` is.
* `isFredholm_floerConformalSobolevExtendedOperator_and_index_eq`: over a finite-dimensional
  parameter space the extended operator is Fredholm when `D_{q,u}` is, of index
  `ind D_{q,u} + dim P`.
* `surjective_floerConformalExtendedOperator_iff`: let `ρ` be a weight of bounded geometry with a
  height function on `U`, let `D_{q,u}` be a Cauchy–Riemann operator that is Fredholm on `W^{1,2}`,
  and let the parameter derivative, in the orthonormal frame, lie in `L²` and `Lᵖ`, `2 ≤ p < ∞`.
  Then the extended operator on `W^{1,p}` is onto if and only if the one on `W^{1,2}` is.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

noncomputable section

open MeasureTheory Function TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)

/-- **The extended operator of a family of Floer data** on `L²`: the linearization
`(ξ, μ) ↦ D_{q,u} ξ + S μ : W^{1,2}_0(U, V) × P → L²(U, V)` at `(q, u)` of the Floer equation in
the pair of a parameter and a map, for the conformal weight `ρ`. Here `D_{q,u}` is the linearized
Floer operator of the data at `q` (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) and `S`
is the derivative of the Floer operator in the parameter
(`TauCeti.SymplecticForm.floerParameterOperator`). -/
def floerConformalSobolevExtendedOperator (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P) :
    H1 V U ρ × P →L[ℝ] Lp V 2 (volume.restrict U) :=
  (ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u).coprod
    (ω.floerParameterOperator U J Ks Kt u q)

/-- The extended operator is the coproduct of the linearized operator and the parameter
derivative. -/
theorem floerConformalSobolevExtendedOperator_def (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P) :
    ω.floerConformalSobolevExtendedOperator U ρ J Ks Kt u q =
      (ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u).coprod
        (ω.floerParameterOperator U J Ks Kt u q) :=
  (rfl)

/-- The extended operator sends `(ξ, μ)` to `D_{q,u} ξ + S μ`. -/
@[simp]
theorem floerConformalSobolevExtendedOperator_apply (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P)
    (x : H1 V U ρ × P) :
    ω.floerConformalSobolevExtendedOperator U ρ J Ks Kt u q x =
      ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u x.1 +
        ω.floerParameterOperator U J Ks Kt u q x.2 :=
  (rfl)

/-- The extended operator of a constant family of data is the linearized operator of the datum,
applied to the first component. -/
@[simp]
theorem floerConformalSobolevExtendedOperator_const (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (q : P) :
    ω.floerConformalSobolevExtendedOperator U ρ (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u q =
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).comp (ContinuousLinearMap.fst ℝ _ P) := by
  rw [floerConformalSobolevExtendedOperator_def, coprod_floerParameterOperator_const]

variable {U ρ} in
/-- If the linearized operator of the data at `q` is onto, so is the extended operator: a parameter
at which the data are regular is regular for every family through it. -/
theorem surjective_floerConformalSobolevExtendedOperator_of_surjective (ω : SymplecticForm V)
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {q : P}
    (hD : Surjective (ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u)) :
    Surjective (ω.floerConformalSobolevExtendedOperator U ρ J Ks Kt u q) := by
  rw [floerConformalSobolevExtendedOperator_def, ← ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coprod]
  exact LinearMap.surjective_coprod_of_surjective_left _ hD

/-- **The extended operator is Fredholm.** If the linearized operator `D_{q,u}` is Fredholm and the
parameter space `P` has finite dimension, the extended operator is Fredholm, of index
`ind D_{q,u} + dim P`. -/
theorem isFredholm_floerConformalSobolevExtendedOperator_and_index_eq [FiniteDimensional ℝ P]
    (ω : SymplecticForm V) {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {q : P}
    (hD : (ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u).IsFredholm) :
    (ω.floerConformalSobolevExtendedOperator U ρ J Ks Kt u q).IsFredholm ∧
      (ω.floerConformalSobolevExtendedOperator U ρ J Ks Kt u q).index =
        (ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u).index +
          Module.finrank ℝ P := by
  have := hD.finite_ker
  have := hD.finite_coker
  exact ⟨hD.coprod_of_finiteDimensional _, ContinuousLinearMap.index_coprod _ _⟩

/-- **Regularity of a pair of a parameter and a map does not depend on the exponent.** Let `ρ` be a
weight of bounded geometry with a height function on `U`, and let the coefficient field of the
linearized Floer operator `D_{q,u}` be a Cauchy–Riemann field for which `D_{q,u}` is Fredholm on
`W^{1,2}_0(U, V)`. If the derivative of the Floer operator in the parameter, in the orthonormal
frame, lies in `L²` and in `Lᵖ` for the area measure, `2 ≤ p < ∞`, then the extended operator on
`W^{1,p}_0(U, V) × P` is onto if and only if the one on `W^{1,2}_0(U, V) × P` is. -/
theorem surjective_floerConformalExtendedOperator_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ}
    (ω : SymplecticForm V) {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} {q : P} {A : ℝ × ℝ → V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ A (ω.floerConformalJetCoeff ρ (J q) (Ks q) (Kt q) u))
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (hpt : p ≠ ∞)
    (hF : (ω.floerConformalSobolevOperator U ρ (J q) (Ks q) (Kt q) u).IsFredholm)
    (hS₂ : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z) 2 (areaMeasure U ρ))
    (hS : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J Ks Kt u q z) p (areaMeasure U ρ)) :
    Surjective (ω.floerConformalExtendedOperator U ρ p J Ks Kt u q) ↔
      Surjective (ω.floerConformalSobolevExtendedOperator U ρ J Ks Kt u q) := by
  have hw := hρ.isWeight
  have hUm := hw.isOpen.measurableSet
  have hs (z : ℝ × ℝ) (hz : z ∈ U) : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hw.pos z hz)).ne'
  -- The parameter derivative is square integrable for the Lebesgue measure.
  have hd : MemLp (ω.floerParameterDeriv J Ks Kt u q) 2 (volume.restrict U) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_eq_of_eqOn_sqrt_smul hw
      hS₂.aestronglyMeasurable fun z hz ↦ (smul_inv_smul₀ (hs z hz) _).symm]
    exact hS₂.eLpNorm_lt_top
  rw [floerConformalExtendedOperator_def, floerConformalSobolevExtendedOperator_def,
    floerConformalW1pOperator_def, floerConformalSobolevOperator_def]
  rw [floerConformalSobolevOperator_def] at hF
  refine hM.surjective_coprod_iff_of_H1 hρ hτ hp hpt hF fun μ ↦ ?_
  filter_upwards [ω.coeFn_floerParameterOperator hd μ, ae_restrict_mem hUm,
    hw.volume_restrict_absolutelyContinuous.ae_eq (ω.coeFn_floerConformalParameterOperator hS μ)]
    with z h₁ hz h₂
  rw [h₁, h₂, smul_inv_smul₀ (hs z hz)]

end TauCeti.SymplecticForm
