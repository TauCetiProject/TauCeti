/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
public import TauCeti.RingTheory.Derivation.ScalarOperator.Gauge

/-!
# `PGLₙ`-opers as scalar differential operators

Let `B` be a commutative ring with a derivation `D`, such as `R⸨t⸩` or `R⟦t⟧` with `d/dt`, and let
`n = m + 1` be invertible in `B`. A `PGLₙ`-oper on the trivial torsor
(`TauCeti.ProjectiveGeneralLinear.IsOper`) is a connection `D + A`, with `A` an upper Hessenberg
matrix modulo scalars whose subdiagonal entries are units. This file identifies the opers, up to
upper triangular gauge transformations, with the monic differential operators

`L = Xⁿ + lₙ₋₂ Xⁿ⁻² + ⋯ + l₀`

without a term of degree `n - 1`: the coefficient of `Xⁿ` is `1`, and the coefficients in degree
`n - 1` and in degrees above `n` vanish. In one direction, `L` corresponds to its companion matrix
(`Derivation.operatorCompanion`). In the other, a diagonal gauge transformation makes the
subdiagonal entries equal to `1`, subtracting a scalar matrix makes the trace zero, and `L` is
obtained by eliminating all coordinates but the last from `y' + A y = 0`
(`Derivation.scalarOperator`).

The operators have coefficients in `B` and refer to the fixed derivation `D`. Their behaviour under
a change of coordinate is described in
`TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Scalar.Coordinate`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion`: every oper is gauge
  equivalent to the companion matrix of exactly one monic operator without a term of degree `n - 1`.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_operatorCompanion_eq_iff`: opers in companion form
  have no automorphisms.
* `TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent`: for `n = 2`, every oper is
  gauge equivalent to exactly one connection of the form `D + [[0, q], [1, 0]]`.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq`: over a field in which `2`
  is invertible, with a nonzero derivation, every `PGL₂`-connection is gauge equivalent to an oper
  in canonical form.
* `TauCeti.ProjectiveGeneralLinear.scalarOperator_operMatrix`,
  `TauCeti.ProjectiveGeneralLinear.scalarOperator_operMatrix_smul`,
  `TauCeti.ProjectiveGeneralLinear.horizontal_operMatrix_iff`: for `n = 2` the operator of
  `D + [[0, q], [1, 0]]` is `X² - q`, which acts by `y ↦ y'' - q y`, and the horizontal sections are
  given by its solutions.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.1.2 and §4.2.5, equations (4.2-13) and (4.2-14).
-/

public section

open Matrix WithConv TauCeti.OreExtension

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B] (D : Derivation R B B)
  {m : ℕ}

/-- The companion matrix of a scalar differential operator is a `PGLₙ`-oper. -/
@[simp]
theorem isOper_tangentOfMatrix_operatorCompanion (L : D.OperatorRing) :
    IsOper (tangentOfMatrix (R := R) (m + 1) (D.operatorCompanion m L)) := by
  have h := D.isUnitUpperHessenberg_operatorCompanion m L
  exact isOper_tangentOfMatrix_iff.2
    ⟨h.isUpperHessenberg, fun j hj ↦ h.apply_succ hj ▸ isUnit_one⟩

/-- **Rigidity.** If `n = m + 1` is not a zero divisor in `B`, an upper triangular gauge
transformation between the opers of two monic operators `L`, `L'` of order `n` with the same
coefficient of `Xⁿ⁻¹` is trivial in `PGLₙ`, and `L = L'`. -/
theorem pointGauge_operatorCompanion_eq_iff (hm : IsLeftRegular ((m + 1 : ℕ) : B))
    {g : GL (Fin (m + 1)) B} (hg : g ∈ upperTriangularGroup (Fin (m + 1)) B)
    {L L' : D.OperatorRing} (hL : L.natDegree ≤ m + 1) (hL1 : coeff L (m + 1) = 1)
    (hL' : L'.natDegree ≤ m + 1) (hL1' : coeff L' (m + 1) = 1) (hLL' : coeff L m = coeff L' m) :
    D.pointGauge (pointOfMatrix (m + 1) g) (tangentOfMatrix (m + 1) (D.operatorCompanion m L)) =
        tangentOfMatrix (m + 1) (D.operatorCompanion m L') ↔
      pointOfMatrix (R := R) (m + 1) g = 1 ∧ L = L' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hA := D.isUnitUpperHessenberg_operatorCompanion m L
    obtain ⟨u, hu, hug, h⟩ := exists_matrixGauge_eq_of_pointGauge_eq hm hg hA
      (D.isUnitUpperHessenberg_operatorCompanion m L') (by simpa using hLL') h
    have hLeq : L = L' := by
      rw [← D.scalarOperator_operatorCompanion hL hL1, ← D.scalarOperator_matrixGauge hu hA, h,
        D.scalarOperator_operatorCompanion hL' hL1']
    subst hLeq
    obtain rfl : u = 1 := (D.existsUnique_matrixGauge_eq hA hA rfl).unique ⟨hu, h⟩
      ⟨one_mem _, D.matrixGauge_one _⟩
    exact ⟨by rw [← hug, map_one], rfl⟩
  · rintro ⟨hg, rfl⟩
    rw [hg, Derivation.pointGauge_one]

/-- **`PGLₙ`-opers are scalar differential operators.** If `n = m + 1` is invertible in `B`, a
`PGLₙ`-oper on the trivial torsor is carried by an upper triangular gauge transformation to the
companion matrix of exactly one monic operator `L = Xⁿ + lₙ₋₂ Xⁿ⁻² + ⋯ + l₀`. -/
theorem IsOper.existsUnique_operatorCompanion [Invertible ((m + 1 : ℕ) : B)]
    {d : Derivation R (coordinateHopfAlgebra (m + 1) R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (m + 1) R) B)} (hd : IsOper d) :
    ∃! L : D.OperatorRing, (L.natDegree ≤ m + 1 ∧ coeff L (m + 1) = 1 ∧ coeff L m = 0) ∧
      ∃ g ∈ upperTriangularGroup (Fin (m + 1)) B, D.pointGauge (pointOfMatrix (m + 1) g) d =
        tangentOfMatrix (m + 1) (D.operatorCompanion m L) := by
  obtain ⟨g, hg, A, hA, htr, h⟩ := hd.exists_pointGauge_eq_tangentOfMatrix (D := D)
  obtain ⟨u, ⟨hu, huA⟩, -⟩ := D.existsUnique_matrixGauge_eq_operatorCompanion hA
  have hug := mul_mem (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu) hg
  have hgauge : D.pointGauge (pointOfMatrix (m + 1) (u * g)) d =
      tangentOfMatrix (m + 1) (D.operatorCompanion m (D.scalarOperator A)) := by
    rw [map_mul, Derivation.pointGauge_mul, h, pointGauge_pointOfMatrix_tangentOfMatrix, huA]
  refine ⟨D.scalarOperator A, ⟨⟨D.natDegree_scalarOperator_le A, D.coeff_scalarOperator_succ A,
    (D.coeff_scalarOperator_eq_trace A).trans htr⟩, u * g, hug, hgauge⟩, ?_⟩
  rintro L ⟨⟨hL, hL1, hL0⟩, g', hg', h'⟩
  refine ((pointGauge_operatorCompanion_eq_iff D (isUnit_of_invertible _).isRegular.left
    (mul_mem hg' (inv_mem hug)) (D.natDegree_scalarOperator_le A) (D.coeff_scalarOperator_succ A)
    hL hL1 ?_).1 ?_).2.symm
  · rw [D.coeff_scalarOperator_eq_trace, htr, hL0]
  · rw [← hgauge, ← Derivation.pointGauge_mul, ← map_mul, inv_mul_cancel_right, h']

/-! ### The case `n = 2` -/

/-- For `n = 2`, the companion matrix of an operator without a term of degree one is
`[[0, q], [1, 0]]`, where `-q` is the constant coefficient. -/
theorem operatorCompanion_one_eq_operMatrix {L : D.OperatorRing} (hL : coeff L 1 = 0) :
    D.operatorCompanion 1 L = operMatrix (-coeff L 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D.operatorCompanion_def, Matrix.rowCompanion_apply, hL]

/-- The matrix `[[0, q], [1, 0]]` is the companion matrix of `X² - q`. -/
theorem operMatrix_eq_operatorCompanion (q : B) :
    operMatrix q = D.operatorCompanion 1 (X ^ 2 - C q) := by
  rw [operatorCompanion_one_eq_operMatrix D] <;> simp [X_pow_eq_monomial, coeff_monomial]

/-- The scalar operator of the `PGL₂`-oper `D + [[0, q], [1, 0]]` is `X² - q`. -/
@[simp]
theorem scalarOperator_operMatrix (q : B) : D.scalarOperator (operMatrix q) = X ^ 2 - C q := by
  rw [operMatrix_def, D.scalarOperator_fin_two]
  simp [sub_eq_add_neg]

/-- The scalar operator of the `PGL₂`-oper `D + [[0, q], [1, 0]]` acts by `y ↦ y'' - q y`. -/
theorem scalarOperator_operMatrix_smul (q y : B) :
    D.scalarOperator (operMatrix q) • y = D (D y) - q * y := by
  simp [sub_smul]

/-- **Elimination.** A vector `y` is a horizontal section of `D + [[0, q], [1, 0]]` exactly when
`y₀ = -y₁'` and `y₁` is killed by the scalar operator `X² - q`, that is, `y₁'' = q y₁`
(`TauCeti.ProjectiveGeneralLinear.scalarOperator_operMatrix_smul`). -/
theorem horizontal_operMatrix_iff {q : B} {y : Fin 2 → B} :
    D ∘ y + operMatrix q *ᵥ y = 0 ↔
      y 0 = -D (y 1) ∧ D.scalarOperator (operMatrix q) • y 1 = 0 := by
  rw [← D.matrixConnection_eq, operMatrix_eq_operatorCompanion D,
    D.matrixConnection_eq_zero_iff (D.isUnitUpperHessenberg_operatorCompanion 1 _),
    D.operatorCompanion_def, D.eliminationVector_rowCompanion, Fin.forall_fin_two]
  simp

/-- **Every `PGL₂`-oper has a unique canonical form.** If `2` is invertible in `B`, an oper on
the trivial torsor is carried by an upper triangular gauge transformation to
`D + [[0, q], [1, 0]]` for exactly one `q`. This is the case `n = 2` of
`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion`, for the operator
`X² - q`. -/
theorem IsOper.existsUnique_operTangent [Invertible (2 : B)]
    {d : Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B)} (hd : IsOper d) :
    ∃! q : B, ∃ g ∈ GL2Borel B, D.pointGauge (pointOfMatrix 2 g) d = operTangent R q := by
  let : Invertible ((1 + 1 : ℕ) : B) := Invertible.copy ‹_› _ (by norm_num)
  obtain ⟨L, ⟨⟨-, -, hL⟩, g, hg, h⟩, huniq⟩ := hd.existsUnique_operatorCompanion (m := 1) D
  refine ⟨-coeff L 0, ⟨g, hg, ?_⟩, ?_⟩
  · rw [h, operatorCompanion_one_eq_operMatrix D hL, operTangent_def]
  · rintro q ⟨g', hg', h'⟩
    have hdeg := D.natDegree_scalarOperator_le (operMatrix q)
    have hlead := D.coeff_scalarOperator_succ (operMatrix q)
    rw [scalarOperator_operMatrix] at hdeg hlead
    rw [← huniq (X ^ 2 - C q) ⟨⟨hdeg, hlead, by simp [X_pow_eq_monomial, coeff_monomial]⟩, g', hg',
      by rw [h', operTangent_def, operMatrix_eq_operatorCompanion D]⟩]
    simp [X_pow_eq_monomial, coeff_monomial]

/-- **Every `PGL₂`-connection has an oper structure.** Over a field in which `2` is invertible, with
a nonzero derivation, every connection on the trivial `PGL₂`-torsor is a gauge transform of a
connection `D + [[0, q], [1, 0]]`. -/
theorem exists_pointGauge_operTangent_eq {K : Type*} [Field K] [Algebra R K] [Invertible (2 : K)]
    {D : Derivation R K K} (hD : D ≠ 0) (d : Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) K)) :
    ∃ (q : K) (g : WithConv (coordinateHopfAlgebra 2 R →ₐ[R] K)),
      D.pointGauge g (operTangent R q) = d := by
  obtain ⟨x, hx⟩ := exists_isOper_pointGauge hD d
  obtain ⟨q, ⟨g, -, hg⟩, -⟩ := hx.existsUnique_operTangent D
  rw [← D.pointGauge_mul] at hg
  exact ⟨q, _, by rw [← hg, D.pointGauge_inv_pointGauge]⟩

end TauCeti.ProjectiveGeneralLinear
