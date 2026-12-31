/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Coordinate
public import TauCeti.RingTheory.Derivation.ScalarOperator.Companion
public import TauCeti.RingTheory.LaurentSeries.Substitution.DifferentialOperator
import TauCeti.RingTheory.Derivation.ScalarOperator.ChangeOfVariables
import TauCeti.RingTheory.Derivation.ScalarOperator.Gauge

/-!
# Changes of coordinate for `PGLₙ`-opers as scalar operators

Let `n = m + 1`. If `n` is invertible in the coefficient ring, a `PGLₙ`-oper on the trivial torsor
is given by one monic differential operator `L = Xⁿ + lₙ₋₂ Xⁿ⁻² + ⋯ + l₀`
(`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion`). This file describes how
`L` depends on the coordinate, again for `n` invertible.

The connection `d + A dX` on the punctured formal disc pulls back along a formal coordinate `φ` to
`d + φ' A(φ) dX`. If `L` is the operator of the first connection, that of the second is

`L^φ = (φ')^((n + 1) / 2) L₀ (φ')^((n - 1) / 2)`,

where `L₀` is `L` in the new variable. So `L` transforms as an operator
`ω^((1 - n) / 2) → ω^((1 + n) / 2)` between powers of the line bundle `ω` of differentials. The
operator `L^φ` is `TauCeti.LaurentSeries.operatorCoordChange`; its general properties, such as
`L^(φ ∘ ψ) = (L^φ)^ψ`, are in `TauCeti.RingTheory.LaurentSeries.Substitution.DifferentialOperator`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_smul_map_eq_operatorCompanion`: elimination
  is compatible with changes of variables over any commutative ring with a derivation in which `n`
  is invertible, and
  `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_eq_operatorCompanion_operatorCoordChange` is
  the case of formal coordinates.
* `TauCeti.ProjectiveGeneralLinear.operatorCoordChange_X_sq_sub_C`: for `n = 2`, the coordinate
  `q` of `L = X² - q` becomes `(φ')² q(φ) - (1/2) {φ, X}`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.5.
-/

public section

open scoped LaurentSeries PowerSeries
open Matrix WithConv TauCeti.OreExtension Derivation.OperatorRing

namespace TauCeti.ProjectiveGeneralLinear

/-- **Elimination of `PGLₙ`-opers commutes with changes of variables.** Let `σ : B →+* B'` satisfy
the chain rule `D' (σ b) = v * σ (D b)` for a unit `v`, and let `n = m + 1` be invertible in `B'`.
If an upper triangular gauge transformation brings the connection `D + A` to the companion form of a
monic operator `L` of degree `n`, then one brings its pullback `D' + v σ(A)` to the companion form
of the transform of `L` as an operator between densities,
`Derivation.OperatorRing.densityPullback m hσ L`. -/
theorem exists_pointGauge_smul_map_eq_operatorCompanion {R B R' B' : Type*} [CommRing R]
    [CommRing B] [Algebra R B] [CommRing R'] [CommRing B'] [Algebra R' B'] {m : ℕ}
    [Invertible ((m + 1 : ℕ) : B')] {D : Derivation R B B} {D' : Derivation R' B' B'}
    {σ : B →+* B'} {v : B'ˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b))
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} {L : D.OperatorRing} (hdeg : L.natDegree ≤ m + 1)
    (hL : coeff L (m + 1) = 1)
    (hA : ∃ g ∈ upperTriangularGroup (Fin (m + 1)) B,
      D.pointGauge (pointOfMatrix (m + 1) g) (tangentOfMatrix (m + 1) A) =
        tangentOfMatrix (R := R) (m + 1) (D.operatorCompanion m L)) :
    ∃ g ∈ upperTriangularGroup (Fin (m + 1)) B',
      D'.pointGauge (pointOfMatrix (m + 1) g) (tangentOfMatrix (m + 1) ((v : B') • A.map σ)) =
        tangentOfMatrix (R := R') (m + 1) (D'.operatorCompanion m (densityPullback m hσ L)) := by
  obtain ⟨g, hg, h⟩ := hA
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, tangentOfMatrix_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  have hH := D.isUnitUpperHessenberg_operatorCompanion m L
  -- the diagonal gauge transformation, and the unitriangular one to the companion form
  obtain ⟨u, ⟨hu, huA⟩, -⟩ := D'.existsUnique_matrixGauge_eq_operatorCompanion
    (D'.isUnitUpperHessenberg_matrixGauge_diagonal_smul_add_scalar v (D'.densityShift m v)
      (hH.map (map_zero σ) (map_one σ)))
  rw [Derivation.scalarOperator_matrixGauge_diagonal_densityShift hσ,
    D.scalarOperator_operatorCompanion hdeg hL] at huA
  refine ⟨u * GeneralLinearGroup.diagonal (fun i ↦ v ^ (i.rev : ℕ)) * g.map σ,
    mul_mem (mul_mem (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)
      (diagGL_mem_upperTriangularGroup _)) ?_, ?_⟩
  · rw [UpperTriangularGroup.mem_iff, GeneralLinearGroup.val_map_apply]
    exact (UpperTriangularGroup.mem_iff.1 hg).map σ
  · -- modulo scalars, the correction by `densityShift m v` is trivial
    have hs : tangentOfMatrix (R := R') (m + 1) ((v : B') • (D.matrixGauge g A).map σ) =
        tangentOfMatrix (m + 1) ((v : B') • (D.operatorCompanion m L).map σ +
          scalar _ (D'.densityShift m v)) := by
      rw [tangentOfMatrix_eq_iff, hc]
      refine ⟨v * σ c - D'.densityShift m v, ?_⟩
      ext i j
      by_cases hij : i = j <;> simp [hij, mul_add]
    have hgA : D'.pointGauge (pointOfMatrix (m + 1) (g.map σ))
        (tangentOfMatrix (m + 1) ((v : B') • A.map σ)) =
          tangentOfMatrix (m + 1) ((v : B') • (D.operatorCompanion m L).map σ +
            scalar _ (D'.densityShift m v)) := by
      rw [pointGauge_pointOfMatrix_tangentOfMatrix, D.matrixGauge_smul_map D' hσ, hs]
    rw [map_mul, map_mul, Derivation.pointGauge_mul, Derivation.pointGauge_mul, hgA,
      pointGauge_pointOfMatrix_tangentOfMatrix, pointGauge_pointOfMatrix_tangentOfMatrix, huA]

/-! ### Formal coordinates -/

variable {R : Type*} [CommRing R]

/-- **The scalar operator of the pullback of an oper.** If an upper triangular gauge transformation
brings the connection `d + A dX` to the companion form of a monic operator `L` of degree
`n = m + 1`, then one brings its pullback `d + φ' A(φ) dX` along the coordinate `φ` to the companion
form of `L^φ`. If `L` has no term of degree `n - 1`, neither has `L^φ`
(`TauCeti.LaurentSeries.operatorCoordChange_normalized_iff`), and by
`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion` it is the only such operator
with this property. -/
theorem exists_pointGauge_eq_operatorCompanion_operatorCoordChange {m : ℕ}
    [Invertible ((m + 1 : ℕ) : R)] (φ : FormalCoordinate R)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R⸨X⸩}
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing} (hdeg : L.natDegree ≤ m + 1)
    (hL : coeff L (m + 1) = 1)
    (hA : ∃ g ∈ upperTriangularGroup (Fin (m + 1)) R⸨X⸩,
      (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix (m + 1) g)
        (tangentOfMatrix (m + 1) A) =
          tangentOfMatrix (m + 1) ((laurentSeriesAlgebraDerivation R).operatorCompanion m L)) :
    ∃ g ∈ upperTriangularGroup (Fin (m + 1)) R⸨X⸩,
      (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix (m + 1) g)
        (tangentOfMatrix (m + 1)
          ((φ.derivativeUnit : R⸨X⸩) • A.map (LaurentSeries.substAlgEquiv φ))) =
          tangentOfMatrix (m + 1) ((laurentSeriesAlgebraDerivation R).operatorCompanion m
            (LaurentSeries.operatorCoordChange m φ L)) := by
  simpa only [LaurentSeries.operatorCoordChange_eq_densityPullback, RingHom.coe_coe] using
    exists_pointGauge_smul_map_eq_operatorCompanion
      φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv hdeg hL hA

/-- **The case `n = 2`.** The operator `X² - q` becomes `X² - q^φ`, where
`q^φ = (φ')² q(φ) - (1/2) {φ, X}` is the change of coordinate of `PGL₂`-opers in canonical form,
`TauCeti.ProjectiveGeneralLinear.operCoordChange`. -/
theorem operatorCoordChange_X_sq_sub_C [Invertible (2 : R)] (φ : FormalCoordinate R) (q : R⸨X⸩) :
    LaurentSeries.operatorCoordChange 1 φ (OreExtension.X ^ 2 - C q) =
      OreExtension.X ^ 2 - C (operCoordChange φ q) := by
  -- `operatorCoordChange` uses an inverse of `(1 + 1 : ℕ)` and the Schwarzian one of `2`, which
  -- `convert` identifies since inverses are unique
  have hq : operCoordChange φ q = (φ.derivativeUnit : R⸨X⸩) ^ 2 * LaurentSeries.substAlgEquiv φ q -
      ⅟(2 : R⸨X⸩) * (laurentSeriesAlgebraDerivation R).schwarzian φ.derivativeUnit := by
    simp only [operCoordChange_apply, LaurentSeries.substFormEquiv_apply, HahnSeries.invOf_ofNat,
      FormalCoordinate.schwarzian_def, zpow_ofNat, Units.val_pow_eq_pow_val, mul_comm]
  rw [LaurentSeries.operatorCoordChange_eq_densityPullback, hq]
  convert densityPullback_X_sq_sub_C φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv q
  rw [RingHom.coe_coe]

end TauCeti.ProjectiveGeneralLinear
