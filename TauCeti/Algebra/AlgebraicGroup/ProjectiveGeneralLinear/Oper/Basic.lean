/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Gauge.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.Derivation.Matrix.UpperTriangular
public import TauCeti.RingTheory.Derivation.Schwarzian
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.Adjacent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
import TauCeti.RingTheory.Derivation.Basic

/-!
# Opers for `PGLₙ`, and the canonical form for `PGL₂`

Let `B` be a commutative ring with a derivation `D`, such as `R⸨t⸩` or `R⟦t⟧` with `d/dt`. A
connection on the trivial `PGLₙ`-torsor over `B` is an operator `D + A` with `A` an `n × n` matrix
modulo scalars. It is an **oper**, for the Borel subgroup of upper triangular matrices, if `A`
vanishes below the subdiagonal and its subdiagonal entries are units
(`TauCeti.ProjectiveGeneralLinear.IsOper`). These entries are the components of the second
fundamental form of the reduction to the Borel subgroup. The condition is invariant under upper
triangular gauge transformations (`TauCeti.ProjectiveGeneralLinear.isOper_pointGauge_iff`). If `n`
is invertible in `B`, every oper is carried by such a transformation to one given by a matrix of
trace zero with ones on the subdiagonal
(`TauCeti.ProjectiveGeneralLinear.IsOper.exists_pointGauge_eq_tangentOfMatrix`).

The rest of the file is about `n = 2`, where the condition is that the lower-left entry of `A` is a
unit. If `2` is invertible in `B`, every oper is carried by an upper triangular gauge transformation
to exactly one connection of the form `D + [[0, q], [1, 0]]`
(`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent`), and the only upper triangular
gauge transformations between two connections of this form are the scalars, which are trivial in
`PGL₂` (`TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_eq_iff`). So `q` is a coordinate on
the space of opers, and opers have no automorphisms. Explicitly, the gauge transformation of
`[[a, b], [ψ, c]]` by `[[ψ, x], [0, 1]]` with `x = (c - a + ψ'/ψ)/2` gives `q = ψ b + x² - x'`. For
`ψ = 1` and `c = -a` this is `q = b + a² + a'`.

The scalar differential operators of opers, and the existence and uniqueness of the canonical form
which follow from them, are in
`TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Scalar.Basic`.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operMatrix q`: the matrix `[[0, q], [1, 0]]`.
* `TauCeti.ProjectiveGeneralLinear.operTangent q`: the corresponding `PGL₂`-connection.
* `TauCeti.ProjectiveGeneralLinear.IsOper`: the oper condition.

## Main results

* `Derivation.matrixGauge_GL2Borel_mk`: the entries of the gauge transform of a `2 × 2` matrix by an
  upper triangular one.
* `TauCeti.ProjectiveGeneralLinear.not_isOper_zero`: for `n ≥ 2` the trivial connection is not an
  oper.
* `TauCeti.ProjectiveGeneralLinear.IsOper.exists_pointGauge_eq_tangentOfMatrix`: if `n` is
  invertible, every `PGLₙ`-oper is given, up to an upper triangular gauge transformation, by a
  matrix of trace zero with ones on the subdiagonal.
* `TauCeti.ProjectiveGeneralLinear.exists_matrixGauge_eq_of_pointGauge_eq`: if `n` is not a zero
  divisor, an upper triangular gauge transformation between the connections of two matrices with
  ones on the subdiagonal, zeros below it and the same trace comes from an upper unitriangular one
  between the matrices.
* `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff`: the
  gauge transformations to canonical form.
* `TauCeti.ProjectiveGeneralLinear.exists_isOper_pointGauge`: over a differential field with a
  nonzero derivation every `PGL₂`-connection is gauge equivalent to an oper. For `PGLₙ`, in
  characteristic zero, this is
  `TauCeti.ProjectiveGeneralLinear.exists_isOper_pointGauge_pointOfMatrix`.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_eq_iff`: if `2` is not a zero divisor,
  opers in canonical form have no automorphisms and are pairwise not isomorphic. The isomorphisms
  over any `B` are in `TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_eq_iff_exists`.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_smul_map_eq_operTangent`: the transformation
  law of `q` under a change of variables, with the Schwarzian as inhomogeneous term.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.
-/

public section

open Matrix WithConv

namespace Derivation

/-- The gauge transform of a `2 × 2` connection matrix by the upper triangular matrix
`[[a, b], [0, d]]`. -/
theorem matrixGauge_GL2Borel_mk {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (a d : Aˣ) (b : A) (M : Matrix (Fin 2) (Fin 2) A) :
    D.matrixGauge (TauCeti.GL2Borel.mk a d b) M =
      !![M 0 0 + ↑a⁻¹ * b * M 1 0 - ↑a⁻¹ * D a,
        ↑d⁻¹ * (a * M 0 1 + b * (M 1 1 - M 0 0 + ↑a⁻¹ * D a) - ↑a⁻¹ * b ^ 2 * M 1 0 - D b);
        d * ↑a⁻¹ * M 1 0, M 1 1 - ↑a⁻¹ * b * M 1 0 - ↑d⁻¹ * D d] := by
  have ha := a.mul_inv
  have hd := d.mul_inv
  rw [matrixGauge_def, TauCeti.GL2Borel.inv_mk, TauCeti.GL2Borel.coe_mk, TauCeti.GL2Borel.coe_mk,
    Matrix.eta_fin_two M]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * ha
  · linear_combination (-(↑d⁻¹ : A) * b * M 0 0) * ha
  · ring
  · linear_combination (M 1 1 - ↑a⁻¹ * b * M 1 0) * hd

/-- The lower-left entry of the gauge transform of a `2 × 2` connection matrix by the lower
transvection `[[1, 0], [x, 1]]`. -/
theorem matrixGauge_transvection_one_zero_apply_one_zero {R A : Type*} [CommSemiring R]
    [CommRing A] [Algebra R A] (D : Derivation R A A) (h : (1 : Fin 2) ≠ 0) (x : A)
    (M : Matrix (Fin 2) (Fin 2) A) :
    D.matrixGauge (SpecialLinearGroup.transvection h x : GL (Fin 2) A) M 1 0 =
      M 1 0 + x * (M 0 0 - M 1 1) - x ^ 2 * M 0 1 - D x := by
  rw [matrixGauge_def, Matrix.eta_fin_two M]
  simp [Matrix.inv_def, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two_of]
  ring

end Derivation

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The connection matrix `[[0, q], [1, 0]]` of a `PGL₂`-oper in canonical form. -/
def operMatrix (q : B) : Matrix (Fin 2) (Fin 2) B := !![0, q; 1, 0]

theorem operMatrix_def (q : B) : operMatrix q = !![0, q; 1, 0] := (rfl)

@[simp]
theorem operMatrix_apply_zero_zero (q : B) : operMatrix q 0 0 = 0 := by simp [operMatrix_def]

@[simp]
theorem operMatrix_apply_zero_one (q : B) : operMatrix q 0 1 = q := by simp [operMatrix_def]

@[simp]
theorem operMatrix_apply_one_zero (q : B) : operMatrix q 1 0 = 1 := by simp [operMatrix_def]

@[simp]
theorem operMatrix_apply_one_one (q : B) : operMatrix q 1 1 = 0 := by simp [operMatrix_def]

@[simp]
theorem map_operMatrix {C F : Type*} [CommRing C] [FunLike F B C] [RingHomClass F B C] (f : F)
    (q : B) :
    (operMatrix q).map f = operMatrix (f q) := by
  simp [← Matrix.ext_iff, Fin.forall_fin_two]

variable (R) in
/-- The `PGL₂`-oper in canonical form `D + [[0, q], [1, 0]]`, as a tangent vector of `PGL₂` with
values in `B`. -/
noncomputable def operTangent (q : B) :
    Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B) :=
  tangentOfMatrix 2 (operMatrix q)

theorem operTangent_def (q : B) : operTangent R q = tangentOfMatrix 2 (operMatrix q) := (rfl)

/-- The canonical form is natural in the coefficient algebra. -/
@[simp]
theorem mapValue_operTangent {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) (q : B) :
    Derivation.mapValue φ (operTangent R q) = operTangent R (φ q) := by
  rw [operTangent_def, mapValue_tangentOfMatrix, map_operMatrix, operTangent_def]

/-- Distinct canonical forms are distinct `PGL₂`-connections. -/
theorem operTangent_injective : Function.Injective (operTangent R (B := B)) := fun q q' h ↦ by
  obtain ⟨c, hc⟩ := (tangentOfMatrix_eq_iff 2).mp h
  simpa [scalar_apply] using congr($hc 0 1)

@[simp]
theorem operTangent_inj {q q' : B} : operTangent R q = operTangent R q' ↔ q = q' :=
  operTangent_injective.eq_iff

/-- A connection on the trivial `PGLₙ`-torsor over `B` is an **oper**, for the Borel subgroup of
upper triangular matrices, if it is given by an upper Hessenberg matrix whose subdiagonal entries
are units. For `n = 2` the condition is that the lower-left entry is a unit
(`TauCeti.ProjectiveGeneralLinear.isOper_tangentOfMatrix_two_iff`). The condition does not depend on
the choice of the matrix (`TauCeti.ProjectiveGeneralLinear.isOper_tangentOfMatrix_iff`). -/
def IsOper {n : ℕ} (d : Derivation R (coordinateHopfAlgebra n R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) B, A.IsUpperHessenberg ∧
    (∀ ⦃j⦄, ¬IsMax j → IsUnit (A (Order.succ j) j)) ∧ tangentOfMatrix n A = d

/-- The connection given by a matrix is an oper exactly when the matrix is upper Hessenberg and its
subdiagonal entries are units. -/
theorem isOper_tangentOfMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) B} :
    IsOper (tangentOfMatrix (R := R) n A) ↔
      A.IsUpperHessenberg ∧ ∀ ⦃j⦄, ¬IsMax j → IsUnit (A (Order.succ j) j) := by
  refine ⟨?_, fun h ↦ ⟨A, h.1, h.2, rfl⟩⟩
  rintro ⟨A', hA', hu, h⟩
  obtain ⟨c, rfl⟩ := (tangentOfMatrix_eq_iff n).mp h
  have hc : (scalar (Fin n) c).IsUpperTriangular := by
    rw [scalar_apply]
    exact blockTriangular_diagonal _
  refine ⟨by simpa using hA'.sub hc.isUpperHessenberg, fun j hj ↦ ?_⟩
  simpa [scalar_apply, (Order.lt_succ_of_not_isMax hj).ne'] using hu hj

/-- The connection given by a `2 × 2` matrix is an oper exactly when the lower-left entry is a
unit. -/
@[simp]
theorem isOper_tangentOfMatrix_two_iff {A : Matrix (Fin 2) (Fin 2) B} :
    IsOper (tangentOfMatrix (R := R) 2 A) ↔ IsUnit (A 1 0) := by
  rw [isOper_tangentOfMatrix_iff, Fin.forall_not_isMax_iff (p := fun j i ↦ IsUnit (A i j)),
    Fin.forall_fin_one, Fin.succ_zero_eq_one, Fin.castSucc_zero]
  exact and_iff_right (isUpperHessenberg_fin_iff.2 fun i j hij ↦ by omega)

/-- For `n ≥ 2` the trivial connection on the trivial `PGLₙ`-torsor is not an oper. -/
theorem not_isOper_zero [Nontrivial B] {m : ℕ} (hm : m ≠ 0) :
    ¬ IsOper (0 : Derivation R (coordinateHopfAlgebra (m + 1) R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (m + 1) R) B)) := by
  rw [← map_zero (tangentOfMatrix (R := R) (B := B) (m + 1)), isOper_tangentOfMatrix_iff,
    Fin.forall_not_isMax_iff (p := fun j i ↦ IsUnit ((0 : Matrix _ _ B) i j))]
  exact fun h ↦ not_isUnit_zero (h.2 ⟨0, Nat.pos_of_ne_zero hm⟩)

@[simp]
theorem isOper_operTangent (q : B) : IsOper (operTangent R q) := by
  rw [operTangent_def, isOper_tangentOfMatrix_two_iff]
  simp

/-- An oper stays an oper after a change of coefficients, such as the restriction from the formal
disc to the punctured disc. -/
theorem IsOper.mapValue {n : ℕ} {C : Type*} [CommRing C] [Algebra R C]
    {d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)} (hd : IsOper d)
    (φ : B →ₐ[R] C) : IsOper (Derivation.mapValue φ d) := by
  obtain ⟨A, hA, hu, rfl⟩ := hd
  rw [mapValue_tangentOfMatrix, isOper_tangentOfMatrix_iff]
  exact ⟨hA.map (map_zero φ), fun j hj ↦ (hu hj).map φ⟩

/-! ### Upper triangular gauge transformations -/

section Gauge

variable (D : Derivation R B B)

/-- An upper triangular matrix has the same image in `PGL₂` as one with lower-right entry `1`. -/
theorem exists_pointOfMatrix_GL2Borel_mk_eq {g : GL (Fin 2) B} (hg : g ∈ GL2Borel B) :
    ∃ (s : Bˣ) (x : B), pointOfMatrix (R := R) 2 (GL2Borel.mk s 1 x) = pointOfMatrix 2 g := by
  rw [← GL2Mirabolic.center_sup_eq_gl2Borel, Subgroup.mem_sup_of_normal_left] at hg
  obtain ⟨z, hz, p, hp, rfl⟩ := hg
  obtain ⟨s, x, rfl⟩ := GL2Mirabolic.mem_iff_exists_mk.mp hp
  exact ⟨s, x, by rw [map_mul, (pointOfMatrix_eq_one_iff 2).mpr hz, one_mul]⟩

variable {D} in
/-- An upper triangular gauge transform of an oper is an oper. -/
theorem IsOper.pointGauge {n : ℕ} {d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)} (hd : IsOper d)
    {g : GL (Fin n) B} (hg : g ∈ upperTriangularGroup (Fin n) B) :
    IsOper (D.pointGauge (pointOfMatrix n g) d) := by
  obtain ⟨A, hA, hu, rfl⟩ := hd
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, isOper_tangentOfMatrix_iff]
  refine ⟨D.isUpperHessenberg_matrixGauge hg hA, fun j hj ↦ ?_⟩
  rw [D.matrixGauge_apply_succ ⟨g, hg⟩ hA hj]
  exact (Units.isUnit _).mul (hu hj)

/-- Being an oper is invariant under upper triangular gauge transformations. -/
@[simp]
theorem isOper_pointGauge_iff {n : ℕ} {g : GL (Fin n) B} (hg : g ∈ upperTriangularGroup (Fin n) B)
    {d : Derivation R (coordinateHopfAlgebra n R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra n R) B)} :
    IsOper (D.pointGauge (pointOfMatrix n g) d) ↔ IsOper d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pointGauge hg⟩
  have h' := h.pointGauge (D := D) (inv_mem hg)
  rwa [map_inv, Derivation.pointGauge_inv_pointGauge] at h'

variable {D} in
/-- If `n = m + 1` is invertible in `B`, every `PGLₙ`-oper is carried by an upper triangular gauge
transformation to a connection given by a unit upper Hessenberg matrix of trace zero. -/
theorem IsOper.exists_pointGauge_eq_tangentOfMatrix {m : ℕ} [Invertible ((m + 1 : ℕ) : B)]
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
    hA'.add_isUpperTriangular (by rw [scalar_apply]; exact blockTriangular_diagonal _), ?_, ?_⟩
  · have : ((m + 1 : ℕ) : B) * c = A'.trace := mul_invOf_cancel_left' _ _
    simp [scalar_apply, ← this]
  · rw [pointGauge_pointOfMatrix_tangentOfMatrix, tangentOfMatrix_eq_iff]
    exact ⟨c, by rw [map_neg, neg_add_cancel_right]⟩

variable {D} in
/-- Let `A` and `A'` be unit upper Hessenberg matrices of order `n = m + 1` with the same trace. If
`n` is not a zero divisor in `B`, then an upper triangular gauge transformation between the
`PGLₙ`-connections they define comes from an upper unitriangular gauge transformation between the
matrices. -/
theorem exists_matrixGauge_eq_of_pointGauge_eq {m : ℕ} (hm : IsLeftRegular ((m + 1 : ℕ) : B))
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

/-- **Gauge transformations to canonical form.** The matrix `[[s, x], [0, 1]]` carries the
`PGL₂`-connection `[[a, b], [ψ, c]]` to `[[0, q], [1, 0]]` exactly when `ψ = s`,
`2 x = c - a + s'/s` and `q = s b + x² - x'`. -/
theorem tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff {s : Bˣ} {x q : B}
    {A : Matrix (Fin 2) (Fin 2) B} :
    tangentOfMatrix 2 (D.matrixGauge (GL2Borel.mk s 1 x) A) = operTangent R q ↔
      A 1 0 = s ∧ 2 * x = A 1 1 - A 0 0 + D.logDeriv (.ofMul s) ∧
        q = s * A 0 1 + x ^ 2 - D x := by
  have hs := s.mul_inv
  rw [operTangent_def, tangentOfMatrix_eq_iff, D.matrixGauge_GL2Borel_mk, operMatrix_def]
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, scalar_apply, Derivation.logDeriv_apply,
    smul_eq_mul, inv_one, Units.val_one, D.map_one_eq_zero, one_mul, mul_zero, sub_zero]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.add_apply,
    diagonal_apply_eq, diagonal_apply_ne _ (zero_ne_one' (Fin 2)),
    diagonal_apply_ne _ (one_ne_zero' (Fin 2)), zero_add, add_zero]
  constructor
  · rintro ⟨c, ⟨h00, h01⟩, h10, h11⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (s : B) * h10 - A 1 0 * hs
    · linear_combination h00 - h11 - 2 * x * h10
    · linear_combination -h01 - x * (h00 - h11) + x ^ 2 * h10
  · rintro ⟨hψ, hx, rfl⟩
    have h10 : ↑s⁻¹ * A 1 0 = 1 := by rw [hψ, s.inv_mul]
    refine ⟨A 1 1 - x, ⟨?_, ?_⟩, h10, ?_⟩
    · linear_combination x * h10 + hx
    · linear_combination -x ^ 2 * h10 - x * hx
    · linear_combination -x * h10

/-- The upper triangular gauge transformations between two connections `D + [[0, q], [1, 0]]`, over
any `B`, are given by the matrices `[[1, x], [0, 1]]` with `2 x = 0`. -/
theorem pointGauge_operTangent_eq_iff_exists {g : GL (Fin 2) B} (hg : g ∈ GL2Borel B) {q q' : B} :
    D.pointGauge (pointOfMatrix 2 g) (operTangent R q) = operTangent R q' ↔
      ∃ x : B, 2 * x = 0 ∧ pointOfMatrix (R := R) 2 g = pointOfMatrix 2 (GL2Borel.mk 1 1 x) ∧
        q' = q + x ^ 2 - D x := by
  constructor
  · intro h
    obtain ⟨s, x, h'⟩ := exists_pointOfMatrix_GL2Borel_mk_eq (R := R) hg
    rw [← h', operTangent_def q, pointGauge_pointOfMatrix_tangentOfMatrix,
      tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff] at h
    obtain ⟨hs, hx, hq⟩ := h
    obtain rfl : s = 1 := Units.ext (by simpa using hs.symm)
    exact ⟨x, by simpa using hx, h'.symm, by simpa using hq⟩
  · rintro ⟨x, hx, h, hq⟩
    rw [h, operTangent_def q, pointGauge_pointOfMatrix_tangentOfMatrix,
      tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff]
    simp [hx, hq]

/-- **Opers in canonical form are rigid.** If `2` is not a zero divisor in `B`, an upper triangular
gauge transformation between two connections `D + [[0, q], [1, 0]]` is trivial in `PGL₂`, and the
two connections are equal. -/
theorem pointGauge_operTangent_eq_iff (h2 : IsLeftRegular (2 : B)) {g : GL (Fin 2) B}
    (hg : g ∈ GL2Borel B) {q q' : B} :
    D.pointGauge (pointOfMatrix 2 g) (operTangent R q) = operTangent R q' ↔
      pointOfMatrix (R := R) 2 g = 1 ∧ q = q' := by
  simp [pointGauge_operTangent_eq_iff_exists D hg, h2.mul_left_eq_zero_iff, eq_comm]

/-- Opers in canonical form whose coordinates differ after multiplication by `2` are not isomorphic:
no upper triangular gauge transformation carries one to the other. If `2` is not a zero divisor in
`B`, this applies to any two different coordinates. -/
theorem pointGauge_operTangent_ne {g : GL (Fin 2) B} (hg : g ∈ GL2Borel B) {q q' : B}
    (hq : 2 * q ≠ 2 * q') :
    D.pointGauge (pointOfMatrix 2 g) (operTangent R q) ≠ operTangent R q' := by
  rw [Ne, pointGauge_operTangent_eq_iff_exists D hg]
  rintro ⟨x, hx, -, rfl⟩
  have hD : 2 * D x = 0 := by simpa [two_mul] using congrArg D hx
  exact hq (by linear_combination hD - x * hx)

/-- **Rank-one oper reduction.** Over a field `K` with a nonzero derivation, of any characteristic,
every connection on the trivial `PGL₂`-torsor is a gauge transform of an oper. The gauge
transformation can be taken in the unipotent group opposite to the Borel subgroup. -/
theorem exists_isOper_pointGauge {K : Type*} [Field K] [Algebra R K] {D : Derivation R K K}
    (hD : D ≠ 0) (d : Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) K)) :
    ∃ x : K, IsOper (D.pointGauge (pointOfMatrix 2
      (SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) x : GL (Fin 2) K)) d) := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective 2 d
  suffices ∃ x, A 1 0 + x * (A 0 0 - A 1 1) - x ^ 2 * A 0 1 - D x ≠ 0 from this.imp fun x hx ↦ by
    rwa [pointGauge_pointOfMatrix_tangentOfMatrix, isOper_tangentOfMatrix_two_iff,
      D.matrixGauge_transvection_one_zero_apply_one_zero, isUnit_iff_ne_zero]
  -- Otherwise `D x = A 0 1 * (x * (1 - x))` for all `x`, and the Leibniz rule for `x ^ 2` forces
  -- `D = 0`.
  by_contra! h
  have h0 : A 1 0 = 0 := by simpa using h 0
  have h1 : A 0 0 - A 1 1 = A 0 1 := by
    linear_combination h 1 - h0 + D.map_one_eq_zero
  have hx (x : K) : D x = A 0 1 * (x * (1 - x)) := by
    linear_combination -h x + h0 + x * h1
  have h2 (x : K) : A 0 1 * (x * (1 - x)) ^ 2 = 0 := by
    have := D.leibniz_pow x 2
    rw [hx x, hx (x ^ 2)] at this
    simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at this
    linear_combination -this
  exact hD (Derivation.ext fun x ↦ by simpa [hx x] using h2 x)

/-! ### Change of variables -/

variable [Invertible (2 : B)]

/-- **Rescaling the derivation.** The gauge transformation `[[v, v' / (2 v)], [0, 1]]` brings the
connection `D + v [[0, q], [1, 0]]` to canonical form, with coordinate `v² q - (1/2) S(v)`, where
`S(v) = (v'/v)' - (1/2) (v'/v)²` is the Schwarzian of `v` along `D`. -/
theorem pointGauge_smul_operMatrix (v : Bˣ) (q : B) :
    D.pointGauge (pointOfMatrix 2 (GL2Borel.mk v 1 (⅟(2 : B) * D.logDeriv (.ofMul v))))
        (tangentOfMatrix 2 ((v : B) • operMatrix q)) =
      operTangent R ((v : B) ^ 2 * q - ⅟(2 : B) * D.schwarzian v) := by
  rw [pointGauge_pointOfMatrix_tangentOfMatrix,
    tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff]
  refine ⟨by simp, by simp, ?_⟩
  rw [D.schwarzian_def, D.leibniz, D.map_invOf_ofNat]
  simp only [Matrix.smul_apply, operMatrix_apply_zero_one, smul_eq_mul]
  ring

omit [Invertible (2 : B)] in
/-- **The canonical form of an oper after a change of variables.** Let `σ : B →+* C` satisfy the
chain rule `D' (σ b) = v σ(D b)` for a unit `v` of `C`, so that `D + A` pulls back to
`D' + v σ(A)`. If an upper triangular gauge transformation brings `D + A` to the canonical form with
coordinate `q`, then one brings the pullback to the canonical form with coordinate
`v² σ(q) - (1/2) S(v)`, where `S(v)` is the Schwarzian of `v` along `D'`. By
`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent` no other coordinate has this
property. -/
theorem exists_pointGauge_smul_map_eq_operTangent {R' C : Type*} [CommRing R'] [CommRing C]
    [Algebra R' C] [Invertible (2 : C)] (D' : Derivation R' C C) {σ : B →+* C} {v : Cˣ}
    (hσ : ∀ b, D' (σ b) = v * σ (D b)) {A : Matrix (Fin 2) (Fin 2) B} {q : B}
    (hA : ∃ g ∈ GL2Borel B,
      D.pointGauge (pointOfMatrix 2 g) (tangentOfMatrix 2 A) = operTangent R q) :
    ∃ g ∈ GL2Borel C, D'.pointGauge (pointOfMatrix 2 g)
        (tangentOfMatrix 2 ((v : C) • A.map σ)) =
      operTangent R' ((v : C) ^ 2 * σ q - ⅟(2 : C) * D'.schwarzian v) := by
  obtain ⟨g, hg, h⟩ := hA
  -- transport `g` along `σ`, and then rescale
  refine ⟨GL2Borel.mk v 1 (⅟(2 : C) * D'.logDeriv (.ofMul v)) *
    Matrix.GeneralLinearGroup.map σ g, mul_mem (GL2Borel.mk_mem _ _ _) ?_, ?_⟩
  · rw [GL2Borel.mem_iff] at hg ⊢
    simp [hg]
  rw [map_mul, Derivation.pointGauge_mul, pointGauge_pointOfMatrix_tangentOfMatrix,
    D.matrixGauge_smul_map D' hσ, ← pointGauge_smul_operMatrix]
  congr 1
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, operTangent_def, tangentOfMatrix_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [tangentOfMatrix_eq_iff, hc]
  refine ⟨v * σ c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar_apply]

end Gauge

end TauCeti.ProjectiveGeneralLinear
