/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
public import TauCeti.RingTheory.Derivation.ScalarOperator.Gauge
import TauCeti.Data.Fin.Adjacent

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
a change of coordinate is not treated here.

## Main results

* `TauCeti.ProjectiveGeneralLinear.IsOper.exists_pointGauge_eq_tangentOfMatrix`: every oper is
  given, up to an upper triangular gauge transformation, by a matrix of trace zero with ones on the
  subdiagonal.
* `TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operatorCompanion`: every oper is gauge
  equivalent to the companion matrix of exactly one monic operator without a term of degree `n - 1`.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_operatorCompanion_eq_iff`: opers in companion form
  have no automorphisms.
* `TauCeti.ProjectiveGeneralLinear.scalarOperator_operMatrix`,
  `TauCeti.ProjectiveGeneralLinear.horizontal_operMatrix_iff`: for `n = 2` the operator of
  `D + [[0, q], [1, 0]]` is `X² - q`, and the horizontal sections are given by its solutions.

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

variable {D} in
/-- Let `A` and `A'` be unit upper Hessenberg matrices of order `n = m + 1` with the same trace. If
`n` is not a zero divisor in `B`, then an upper triangular gauge transformation between the
`PGLₙ`-connections they define comes from an upper unitriangular gauge transformation between the
matrices. -/
theorem exists_matrixGauge_eq_of_pointGauge_eq (hm : IsLeftRegular ((m + 1 : ℕ) : B))
    {g : GL (Fin (m + 1)) B} (hg : g ∈ upperTriangularGroup (Fin (m + 1)) B)
    {A A' : Matrix (Fin (m + 1)) (Fin (m + 1)) B} (hA : A.IsUnitUpperHessenberg)
    (hA' : A'.IsUnitUpperHessenberg) (htr : A.trace = A'.trace)
    (h : D.pointGauge (pointOfMatrix (m + 1) g) (tangentOfMatrix (m + 1) A) =
      tangentOfMatrix (R := R) (m + 1) A') :
    ∃ u ∈ upperUnitriangularGroup (Fin (m + 1)) B,
      pointOfMatrix (R := R) (m + 1) u = pointOfMatrix (m + 1) g ∧ D.matrixGauge u A = A' := by
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, tangentOfMatrix_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  -- the subdiagonal entries force the diagonal entries of `g` to be equal
  have hdiag (j : Fin (m + 1)) : UpperTriangularGroup.diag ⟨g, hg⟩ j =
      UpperTriangularGroup.diag ⟨g, hg⟩ 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hj : ¬IsMax j.castSucc := not_isMax_of_lt j.castSucc_lt_last
      have := D.matrixGauge_apply_succ ⟨g, hg⟩ hA.isUpperHessenberg hj
      simp only [hc, Matrix.add_apply, hA.apply_succ hj, hA'.apply_succ hj, scalar_apply,
        diagonal_apply_ne _ (Order.lt_succ_of_not_isMax hj).ne', add_zero, mul_one] at this
      rw [Fin.orderSucc_castSucc] at this
      rw [← ih, ← mul_inv_eq_one, ← Units.val_eq_one]
      exact this.symm
  set s := UpperTriangularGroup.diag ⟨g, hg⟩ 0
  -- so `g` is a scalar times an upper unitriangular matrix `u`
  have hu : GeneralLinearGroup.scalar (Fin (m + 1)) s⁻¹ * g ∈
      upperUnitriangularGroup (Fin (m + 1)) B := by
    rw [GeneralLinearGroup.scalar_commute, map_inv, ← diagGL_const]
    exact (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨g, hg⟩ _).2
      (funext hdiag)
  refine ⟨_, hu, by
    rw [map_mul, (pointOfMatrix_eq_one_iff _).2 (scalar_mem_center s⁻¹), one_mul], ?_⟩
  -- it carries `A` to `A' + c'` for a scalar `c'`, which vanishes by comparison of the traces
  have hc' : D.matrixGauge (GeneralLinearGroup.scalar (Fin (m + 1)) s⁻¹ * g) A =
      A' + scalar (Fin (m + 1)) (c - D ↑s⁻¹ * ↑(s⁻¹)⁻¹) := by
    rw [D.matrixGauge_mul, hc, D.matrixGauge_scalar, map_sub, ← add_sub_assoc]
  have ht := D.trace_matrixGauge_of_mem_upperUnitriangularGroup hu A
  rw [hc', trace_add, htr, add_eq_left] at ht
  have h0 : c - D ↑s⁻¹ * ↑(s⁻¹)⁻¹ = 0 := hm (by simpa [scalar_apply, mul_sub] using ht)
  rw [hc', h0, map_zero, add_zero]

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

variable {D} in
/-- If `n = m + 1` is invertible in `B`, every `PGLₙ`-oper is carried by an upper triangular gauge
transformation to a connection given by a unit upper Hessenberg matrix of trace zero. -/
theorem IsOper.exists_pointGauge_eq_tangentOfMatrix [Invertible ((m + 1 : ℕ) : B)]
    {d : Derivation R (coordinateHopfAlgebra (m + 1) R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (m + 1) R) B)} (hd : IsOper d) :
    ∃ g ∈ upperTriangularGroup (Fin (m + 1)) B, ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) B,
      A.IsUnitUpperHessenberg ∧ A.trace = 0 ∧
        D.pointGauge (pointOfMatrix (m + 1) g) d = tangentOfMatrix (m + 1) A := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective (m + 1) d
  obtain ⟨hA, hu⟩ := isOper_tangentOfMatrix_iff.1 hd
  have hu' : ∀ j : Fin m, IsUnit (A j.succ j.castSucc) :=
    (Fin.forall_not_isMax_iff (p := fun j i ↦ IsUnit (A i j))).1 hu
  -- a diagonal matrix normalizes the subdiagonal entries
  let g : upperTriangularGroup (Fin (m + 1)) B :=
    UpperTriangularGroup.diagonalHom (Fin.partialProd fun j ↦ (hu' j).unit⁻¹)
  set A' := D.matrixGauge g A
  have hA' : A'.IsUnitUpperHessenberg := by
    refine isUnitUpperHessenberg_fin_succ_iff.2
      ⟨D.isUpperHessenberg_matrixGauge g.property hA, fun j ↦ ?_⟩
    have := D.matrixGauge_apply_succ g hA (not_isMax_of_lt j.castSucc_lt_last)
    rw [Fin.orderSucc_castSucc, UpperTriangularGroup.diag_diagonalHom,
      mul_comm (Fin.partialProd _ _), Fin.partialProd_right_inv] at this
    exact this.trans (hu' j).val_inv_mul
  -- a scalar matrix removes the trace
  set c := ⅟((m + 1 : ℕ) : B) * A'.trace
  refine ⟨g, g.property, A' + scalar (Fin (m + 1)) (-c),
    hA'.add_isUpperTriangular (blockTriangular_diagonal _), ?_, ?_⟩
  · have : ((m + 1 : ℕ) : B) * c = A'.trace := mul_invOf_cancel_left' _ _
    simp [scalar_apply, ← this]
  · rw [pointGauge_pointOfMatrix_tangentOfMatrix, tangentOfMatrix_eq_iff]
    exact ⟨c, by rw [map_neg, neg_add_cancel_right]⟩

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

/-- The scalar operator of the `PGL₂`-oper `D + [[0, q], [1, 0]]` is `X² - q`. -/
@[simp]
theorem scalarOperator_operMatrix (q : B) : D.scalarOperator (operMatrix q) = X ^ 2 - C q := by
  rw [operMatrix_def, D.scalarOperator_fin_two]
  simp [sub_eq_add_neg]

/-- **Elimination.** A vector `y` is a horizontal section of `D + [[0, q], [1, 0]]` exactly when
`y₀ = -y₁'` and `y₁` is killed by the scalar operator `X² - q`. -/
theorem horizontal_operMatrix_iff {q : B} {y : Fin 2 → B} :
    D ∘ y + operMatrix q *ᵥ y = 0 ↔
      y 0 = -D (y 1) ∧ D.scalarOperator (operMatrix q) • y 1 = 0 := by
  have hq : operMatrix q = rowCompanion ![0, q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.rowCompanion_apply]
  rw [← D.matrixConnection_eq, hq,
    D.matrixConnection_eq_zero_iff (isUnitUpperHessenberg_rowCompanion _),
    D.eliminationVector_rowCompanion, Fin.forall_fin_two]
  simp

end TauCeti.ProjectiveGeneralLinear
