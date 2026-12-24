/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Gauge
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.Derivation.Matrix
public import TauCeti.RingTheory.Derivation.Schwarzian
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
import TauCeti.RingTheory.Derivation.Basic

/-!
# Opers for `PGL₂` and their canonical form

Let `B` be a commutative ring with a derivation `D`, such as `R⸨t⸩` or `R⟦t⟧` with `d/dt`. A
connection on the trivial `PGL₂`-torsor over `B` is an operator `D + A` with `A` a `2 × 2` matrix
modulo scalars. It is an **oper**, for the Borel subgroup of upper triangular matrices, if the
lower-left entry of `A` is a unit (`TauCeti.ProjectiveGeneralLinear.IsOper`). This entry is the
second fundamental form of the reduction to the Borel subgroup.

If `2` is invertible in `B`, every oper is carried by an upper triangular gauge transformation to
exactly one connection of the form `D + [[0, q], [1, 0]]`
(`TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent`), and the only upper triangular
gauge transformations between two connections of this form are the scalars, which are trivial in
`PGL₂` (`TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_eq_iff`). So `q` is a coordinate on
the space of opers, and opers have no automorphisms. Explicitly, the gauge transformation of
`[[a, b], [ψ, c]]` by `[[ψ, x], [0, 1]]` with `x = (c - a + ψ'/ψ)/2` gives `q = ψ b + x² - x'`. For
`ψ = 1` and `c = -a` this is `q = b + a² + a'`.

Eliminating the first coordinate of a horizontal section turns the system `y' + A y = 0`,
`A = [[0, q], [1, 0]]`, into the scalar equation `y₂'' = q y₂` of the operator `D² - q`
(`TauCeti.ProjectiveGeneralLinear.operOperator`).

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operMatrix q`: the matrix `[[0, q], [1, 0]]`.
* `TauCeti.ProjectiveGeneralLinear.operTangent q`: the corresponding `PGL₂`-connection.
* `TauCeti.ProjectiveGeneralLinear.IsOper`: the oper condition.
* `TauCeti.ProjectiveGeneralLinear.operOperator D q`: the scalar operator `D² - q`.

## Main results

* `Derivation.matrixGauge_GL2Borel_mk`: the entries of the gauge transform of a `2 × 2` matrix by an
  upper triangular one.
* `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff`: the
  gauge transformations to canonical form.
* `TauCeti.ProjectiveGeneralLinear.IsOper.existsUnique_operTangent`: existence and uniqueness of
  the canonical form.
* `TauCeti.ProjectiveGeneralLinear.exists_isOper_pointGauge`: over a differential field with a
  nonzero derivation every `PGL₂`-connection is gauge equivalent to an oper.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq`: over a field in which `2`
  is invertible, with a nonzero derivation, every connection is gauge equivalent to an oper in
  canonical form.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_eq_iff`: if `2` is not a zero divisor,
  opers in canonical form have no automorphisms and are pairwise not isomorphic. The isomorphisms
  over any `B` are in `TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_eq_iff_exists`.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_smul_map_eq_operTangent`: the transformation
  law of `q` under a change of variables, with the Schwarzian as inhomogeneous term.
* `TauCeti.ProjectiveGeneralLinear.horizontal_operMatrix_iff`: horizontal sections are solutions of
  the scalar equation.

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

/-- A connection on the trivial `PGL₂`-torsor over `B` is an **oper**, for the Borel subgroup of
upper triangular matrices, if it is given by a matrix whose lower-left entry is a unit. This entry
does not depend on the choice of the matrix
(`TauCeti.ProjectiveGeneralLinear.isOper_tangentOfMatrix_iff`). -/
def IsOper (d : Derivation R (coordinateHopfAlgebra 2 R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B)) : Prop :=
  ∃ A : Matrix (Fin 2) (Fin 2) B, IsUnit (A 1 0) ∧ tangentOfMatrix 2 A = d

/-- The connection given by a matrix is an oper exactly when the lower-left entry is a unit. -/
@[simp]
theorem isOper_tangentOfMatrix_iff {A : Matrix (Fin 2) (Fin 2) B} :
    IsOper (tangentOfMatrix (R := R) 2 A) ↔ IsUnit (A 1 0) := by
  refine ⟨?_, fun h ↦ ⟨A, h, rfl⟩⟩
  rintro ⟨A', hA', h⟩
  obtain ⟨c, rfl⟩ := (tangentOfMatrix_eq_iff 2).mp h
  simpa [scalar_apply] using hA'

@[simp]
theorem isOper_operTangent (q : B) : IsOper (operTangent R q) := by
  rw [operTangent_def, isOper_tangentOfMatrix_iff]
  simp

/-- An oper stays an oper after a change of coefficients, such as the restriction from the formal
disc to the punctured disc. -/
theorem IsOper.mapValue {C : Type*} [CommRing C] [Algebra R C]
    {d : Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B)} (hd : IsOper d)
    (φ : B →ₐ[R] C) : IsOper (Derivation.mapValue φ d) := by
  obtain ⟨A, hA, rfl⟩ := hd
  rw [mapValue_tangentOfMatrix, isOper_tangentOfMatrix_iff, Matrix.map_apply]
  exact hA.map φ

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

/-- Being an oper is invariant under upper triangular gauge transformations. -/
@[simp]
theorem isOper_pointGauge_iff {g : GL (Fin 2) B} (hg : g ∈ GL2Borel B)
    {d : Derivation R (coordinateHopfAlgebra 2 R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B)} :
    IsOper (D.pointGauge (pointOfMatrix 2 g) d) ↔ IsOper d := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective 2 d
  obtain ⟨s, x, h⟩ := exists_pointOfMatrix_GL2Borel_mk_eq (R := R) hg
  rw [← h, pointGauge_pointOfMatrix_tangentOfMatrix, isOper_tangentOfMatrix_iff,
    isOper_tangentOfMatrix_iff, D.matrixGauge_GL2Borel_mk]
  simp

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

variable [Invertible (2 : B)]

/-- **Every `PGL₂`-oper has a unique canonical form.** If `2` is invertible in `B`, an oper on
the trivial torsor is carried by an upper triangular gauge transformation to
`D + [[0, q], [1, 0]]` for exactly one `q`. -/
theorem IsOper.existsUnique_operTangent {d : Derivation R (coordinateHopfAlgebra 2 R)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra 2 R) B)} (hd : IsOper d) :
    ∃! q : B, ∃ g ∈ GL2Borel B, D.pointGauge (pointOfMatrix 2 g) d = operTangent R q := by
  obtain ⟨A, ⟨s, hs⟩, rfl⟩ := hd
  set x : B := ⅟(2 : B) * (A 1 1 - A 0 0 + D.logDeriv (.ofMul s))
  refine ⟨s * A 0 1 + x ^ 2 - D x, ⟨_, GL2Borel.mk_mem s 1 x, ?_⟩, ?_⟩
  · rw [pointGauge_pointOfMatrix_tangentOfMatrix,
      tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff]
    exact ⟨hs.symm, mul_invOf_cancel_left' _ _, rfl⟩
  · rintro q ⟨g, hg, h⟩
    obtain ⟨s', x', h'⟩ := exists_pointOfMatrix_GL2Borel_mk_eq (R := R) hg
    rw [← h', pointGauge_pointOfMatrix_tangentOfMatrix,
      tangentOfMatrix_matrixGauge_GL2Borel_mk_eq_operTangent_iff] at h
    obtain ⟨hs', hx, hq⟩ := h
    obtain rfl : s' = s := Units.ext (hs'.symm.trans hs.symm)
    obtain rfl : x' = x := by
      rw [← mul_right_inj_of_invertible (2 : B), hx, mul_invOf_cancel_left']
    exact hq

omit [Invertible (2 : B)] in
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
    rwa [pointGauge_pointOfMatrix_tangentOfMatrix, isOper_tangentOfMatrix_iff,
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

omit [Invertible (2 : B)] in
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

/-! ### Change of variables -/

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
  have h2 : D ⅟(2 : B) = 0 := by
    rw [D.leibniz_invOf, D.map_ofNat, smul_zero]
  rw [D.schwarzian_def, D.leibniz, h2]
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

/-! ### The scalar operator -/

section Operator

variable (D : Derivation R B B)

/-- The scalar differential operator `D² - q` of the oper `D + [[0, q], [1, 0]]`. -/
def operOperator (q : B) : Module.End R B := (D : B →ₗ[R] B) ^ 2 - LinearMap.mulLeft R q

@[simp]
theorem operOperator_apply (q y : B) : operOperator D q y = D (D y) - q * y := by
  simp [operOperator, sq]

/-- **Elimination.** A vector `y` is a horizontal section of `D + [[0, q], [1, 0]]` exactly when
`y₁ = -y₂'` and `y₂` is killed by `D² - q`. -/
theorem horizontal_operMatrix_iff {q : B} {y : Fin 2 → B} :
    D ∘ y + operMatrix q *ᵥ y = 0 ↔ y 0 = -D (y 1) ∧ operOperator D q (y 1) = 0 := by
  simp only [funext_iff, Fin.forall_fin_two, operOperator_apply, Pi.add_apply,
    Function.comp_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two,
    operMatrix_apply_zero_zero, operMatrix_apply_zero_one, operMatrix_apply_one_zero,
    operMatrix_apply_one_one, zero_mul, zero_add, one_mul, add_zero]
  constructor
  · rintro ⟨h0, h1⟩
    have h : y 0 = -D (y 1) := by linear_combination h1
    rw [h, map_neg] at h0
    exact ⟨h, by linear_combination -h0⟩
  · rintro ⟨h, h'⟩
    rw [h, map_neg]
    exact ⟨by linear_combination -h', by ring⟩

end Operator

end TauCeti.ProjectiveGeneralLinear
