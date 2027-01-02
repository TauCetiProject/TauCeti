/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Diagonal matrices in the special linear group

The diagonal torus of `SL_n` is the preimage of the diagonal torus of `GL_n`. A unit in a
commutative ring also defines a determinant-one diagonal matrix by placing the unit and its
inverse in two distinct diagonal positions. This generalizes Mathlib's field-valued
`Matrix.SpecialLinearGroup.diag2n` construction. The coordinate-separation predicate records
whether determinant-one diagonal matrices can distinguish every pair of coordinate lines;
a unit whose square is not one supplies such separation. Conjugation `g ↦ diag(1, d) g diag(1, d)⁻¹`
by the invertible, not necessarily determinant-one, diagonal matrix `diag(1, d)` is an
endomorphism of `SL₂`.

## Main declarations

* `Matrix.SpecialLinearGroup.diag2nUnit`: the two-coordinate diagonal matrix attached to a unit.
* `Matrix.SpecialLinearGroup.diagonalTorus`: the diagonal torus of `SL_n`.
* `Matrix.SpecialLinearGroup.mem_diagonalTorus_two_iff`: a matrix of `SL₂` is diagonal exactly when
  its off-diagonal entries vanish.
* `Matrix.SpecialLinearGroup.apply_self_ne_zero_of_mem_diagonalTorus`: the diagonal entries of an
  element of the diagonal torus are nonzero.
* `Matrix.SpecialLinearGroup.DiagonalTorusSeparatesCoordinates`: coordinate separation by the torus.
* `Matrix.SpecialLinearGroup.diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one`: a sufficient
  condition for coordinate separation over a commutative ring.
* `Matrix.SpecialLinearGroup.prod_diag_eq_one_of_isDiag`: the diagonal entries of a diagonal
  matrix of determinant one multiply to one.
* `Matrix.SpecialLinearGroup.adjugate_eq_diagonal_inv_of_isDiag`: the adjugate of a diagonal
  matrix of determinant one inverts its diagonal entries.
* `Matrix.SpecialLinearGroup.center_le_diagonalTorus` and
  `Matrix.SpecialLinearGroup.diagonalTorus_two_eq_center_iff`: the centre of `SL_n` lies in the
  diagonal torus, and in rank two the two agree exactly when every unit has square one.
* `Matrix.GeneralLinearGroup.exists_toGL_mul_eq`: every invertible matrix is a determinant-one
  matrix times a diagonal matrix.
* `Matrix.GeneralLinearGroup.slFactor`: in rank two, the explicit determinant-one factor `g` of
  `γ = g diag(1, det γ)` (`Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL`, and as a matrix
  identity `Matrix.GeneralLinearGroup.coe_eq_slFactor_mul_diagonal`; on row vectors,
  `Matrix.GeneralLinearGroup.vecMul_eq_vecMul_slFactor`).
* `Matrix.SpecialLinearGroup.diag2nUnit_mul`, `Matrix.SpecialLinearGroup.diag2nUnit_pow`:
  multiplicativity in the defining unit, and compatibility with powers.
* `Matrix.SpecialLinearGroup.diag2nUnit_mem_center_iff`: in rank two, `diag(a, a⁻¹)` is central
  exactly when `a ^ 2 = 1`.
* `Matrix.SpecialLinearGroup.map_diag2nUnit`: naturality under a ring homomorphism.
* `TauCeti.diagInvGL`: the homomorphism `μ ↦ diag(μ, μ⁻¹)` from `Rˣ` to `GL₂(R)`, the image of
  `Matrix.SpecialLinearGroup.diag2nUnit` (`Matrix.SpecialLinearGroup.toGL_diag2nUnit_zero_one`).
* `Matrix.SpecialLinearGroup.diag2nUnit_decompose`: a two-coordinate unit diagonal matrix is a
  product of six transvections.
* `Matrix.SpecialLinearGroup.diag2n_decompose`: a two-coordinate diagonal matrix over a field is
  a product of six transvections.
* `Matrix.SpecialLinearGroup.conjDiagonal`: conjugation `g ↦ diag(1, d) g diag(1, d)⁻¹` of `SL₂`
  by the element `Matrix.GeneralLinearGroup.diagonal ![1, d]` of `GL₂`, for a unit `d`, with its
  inverse
  `conjDiagonal d⁻¹` and its naturality (`Matrix.SpecialLinearGroup.map_conjDiagonal`).

## References

The definition of `diag2nUnit` and its determinant proof generalize and are adapted from Mathlib's
`Matrix.SpecialLinearGroup.diag2n`.
-/

public section

namespace TauCeti

universe u v w

noncomputable section

/-- The determinant-one diagonal matrix with a unit in position `i`, its inverse in position
`j`, and ones in every other position. This generalizes Mathlib's
`Matrix.SpecialLinearGroup.diag2n`; the determinant proof is adapted from that construction. -/
noncomputable def _root_.Matrix.SpecialLinearGroup.diag2nUnit {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (a : Rˣ) : Matrix.SpecialLinearGroup m R :=
  ⟨Matrix.diagonal (fun r ↦
      if r = i then (a : R) else if r = j then ((a⁻¹ : Rˣ) : R) else 1), by
    rw [Matrix.det_diagonal]
    simp [Finset.prod_ite, hij.symm,
      Finset.card_eq_one (s := {r : m | r = i}).2 ⟨i, by grind⟩]⟩

/-- The matrix underlying `diag2nUnit` is its defining diagonal matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_coe {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    (Matrix.SpecialLinearGroup.diag2nUnit hij a).val = Matrix.diagonal (fun r ↦
      if r = i then (a : R) else if r = j then ((a⁻¹ : Rˣ) : R) else 1) :=
  by rw [Matrix.SpecialLinearGroup.diag2nUnit]

/-- Forgetting determinant one identifies a two-coordinate unit diagonal with its `GL`
diagonal matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.toGL_diag2nUnit {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.diag2nUnit hij a) =
      Matrix.GeneralLinearGroup.diagonal (fun r ↦ if r = i then a else if r =
          j then a⁻¹ else 1) := by
  apply Units.ext
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.diag2nUnit_coe, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  funext r
  split_ifs <;> rfl

/-- Inverting a two-coordinate unit diagonal matrix inverts its defining unit. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_inv {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    (Matrix.SpecialLinearGroup.diag2nUnit hij a)⁻¹ =
      Matrix.SpecialLinearGroup.diag2nUnit hij a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.diagonal_mul_diagonal, Matrix.SpecialLinearGroup.coe_one, Matrix.diagonal_eq_one]
  funext r
  split_ifs <;> simp_all

/-- The two-coordinate unit diagonal matrix is multiplicative in its defining unit. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_mul {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a b : Rˣ) :
    Matrix.SpecialLinearGroup.diag2nUnit hij (a * b) =
      Matrix.SpecialLinearGroup.diag2nUnit hij a * Matrix.SpecialLinearGroup.diag2nUnit hij b := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  split_ifs <;> simp [mul_comm]

/-- A power of a two-coordinate unit diagonal matrix is the one attached to that power of its
defining unit. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_pow {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) (n : ℕ) :
    Matrix.SpecialLinearGroup.diag2nUnit hij a ^ n =
      Matrix.SpecialLinearGroup.diag2nUnit hij (a ^ n) :=
  (map_pow (MonoidHom.mk' (Matrix.SpecialLinearGroup.diag2nUnit hij)
    (Matrix.SpecialLinearGroup.diag2nUnit_mul hij)) a n).symm

/-- Mapping the coefficients of a unit diagonal matrix maps its defining unit. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.map_diag2nUnit
    {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (f : R →+* S) (a : Rˣ) :
    Matrix.SpecialLinearGroup.map f (Matrix.SpecialLinearGroup.diag2nUnit hij a) =
      Matrix.SpecialLinearGroup.diag2nUnit hij (Units.map f a) := by
  ext r s
  simp [Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.diagonal_apply, apply_ite f]

/-- The unit diagonal family takes the identity unit to the identity matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_one {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) :
    Matrix.SpecialLinearGroup.diag2nUnit hij (1 : Rˣ) = 1 := by
  ext r s
  simp [Matrix.SpecialLinearGroup.diag2nUnit_coe, Matrix.diagonal_apply, Matrix.one_apply]

/-- Over a field, the unit construction specializes to Mathlib's two-coordinate diagonal
matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_mk0 {K : Type u} [Field K]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (b : K) (hb : b ≠ 0) :
    Matrix.SpecialLinearGroup.diag2nUnit hij (Units.mk0 b hb) =
      Matrix.SpecialLinearGroup.diag2n hij b hb := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.diag2nUnit_coe, Matrix.SpecialLinearGroup.diag2n_coe,
    Units.val_mk0, Units.val_inv_eq_inv_val]

section diagInvGL

section CommSemiring

variable {R : Type u} [CommSemiring R]

/-- The diagonal matrix `diag(μ, μ⁻¹)`, as a homomorphism from the units of `R` to `GL₂(R)`. -/
def diagInvGL : Rˣ →* GL (Fin 2) R where
  toFun μ := Matrix.GeneralLinearGroup.diagonal ![μ, μ⁻¹]
  map_one' := by
    rw [← map_one Matrix.GeneralLinearGroup.diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  map_mul' μ ν := by
    rw [← map_mul]
    congr 1
    ext i
    fin_cases i <;> simp [mul_comm]

theorem diagInvGL_apply (μ : Rˣ) :
    diagInvGL μ = Matrix.GeneralLinearGroup.diagonal ![μ, μ⁻¹] := (rfl)

@[simp]
theorem coe_diagInvGL (μ : Rˣ) :
    (diagInvGL μ : Matrix (Fin 2) (Fin 2) R) = !![(μ : R), 0; 0, ((μ⁻¹ : Rˣ) : R)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagInvGL_apply]

theorem diagInvGL_injective : Function.Injective (diagInvGL (R := R)) := fun μ ν h ↦ by
  simpa using congrFun (Matrix.GeneralLinearGroup.diagonal_injective h) 0

@[simp]
theorem diagInvGL_inj {μ ν : Rˣ} : diagInvGL μ = diagInvGL ν ↔ μ = ν :=
  diagInvGL_injective.eq_iff

end CommSemiring

variable {R : Type u} [CommRing R]

@[simp]
theorem diagInvGL_neg_one : diagInvGL (-1 : Rˣ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `diag(μ, μ⁻¹)` is the image in `GL₂(R)` of the special linear matrix
`Matrix.SpecialLinearGroup.diag2nUnit`. -/
theorem _root_.Matrix.SpecialLinearGroup.toGL_diag2nUnit_zero_one (μ : Rˣ) :
    Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) μ) =
      diagInvGL μ := by
  rw [Matrix.SpecialLinearGroup.toGL_diag2nUnit, diagInvGL_apply]
  congr 1
  ext r
  fin_cases r <;> simp

/-- The matrices `diag(μ, μ⁻¹)` are natural in the ring. -/
@[simp]
theorem map_diagInvGL {S : Type w} [CommRing S] (f : R →+* S) (μ : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagInvGL μ) = diagInvGL (Units.map (f : R →* S) μ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end diagInvGL

/-- A two-coordinate unit diagonal matrix is a product of six transvections.
The factorization and proof generalize and are adapted from Mathlib's
`Matrix.SpecialLinearGroup.diag2_decompose`. -/
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_decompose
    {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    Matrix.SpecialLinearGroup.diag2nUnit hij a =
      Matrix.SpecialLinearGroup.transvection hij (a : R) *
        Matrix.SpecialLinearGroup.transvection hij.symm (-((a⁻¹ : Rˣ) : R)) *
        Matrix.SpecialLinearGroup.transvection hij (a : R) *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  ext p q
  simp only [Matrix.mul_add, mul_one, Matrix.add_mul, one_mul, Matrix.single_mul_single_same,
    mul_neg, Units.mul_inv,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, neg_mul, Units.inv_mul, neg_neg,
    ne_eq, hij, not_false_eq_true,
    Matrix.single_mul_single_of_ne, Matrix.add_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j
  all_goals simp_all [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]

/-- A two-coordinate diagonal matrix over a field is a product of six transvections. -/
theorem _root_.Matrix.SpecialLinearGroup.diag2n_decompose {K : Type u} [Field K]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (a : K) (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij a *
        Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij a *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
  simpa only [Matrix.SpecialLinearGroup.diag2nUnit_mk0, Units.val_mk0,
    Units.val_inv_eq_inv_val] using
    Matrix.SpecialLinearGroup.diag2nUnit_decompose hij (Units.mk0 a ha)

/-- Every invertible matrix over a commutative ring is a determinant-one matrix times a diagonal
matrix. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_toGL_mul_eq {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] (g : GL m R) :
    ∃ x : Matrix.SpecialLinearGroup m R, ∃ t : m → Rˣ,
      Matrix.SpecialLinearGroup.toGL x * Matrix.GeneralLinearGroup.diagonal t = g := by
  obtain ⟨u, hu⟩ := exists_det_mul_diagGL_eq_one g
  let x : Matrix.SpecialLinearGroup m R :=
    ⟨(g * Matrix.GeneralLinearGroup.diagonal u : GL m R), by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, hu, Units.val_one]⟩
  refine ⟨x, u⁻¹, ?_⟩
  have hx : Matrix.SpecialLinearGroup.toGL x = g * Matrix.GeneralLinearGroup.diagonal u :=
      Units.ext rfl
  rw [hx, map_inv, mul_inv_cancel_right]

/-- The special linear factor `g = γ diag(1, det γ)⁻¹` of an invertible `2 × 2` matrix `γ`, so
that `γ = g diag(1, det γ)` (`Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL`). Unlike
`Matrix.GeneralLinearGroup.exists_toGL_mul_eq`, it is an explicit choice of factor. -/
def _root_.Matrix.GeneralLinearGroup.slFactor {R : Type u} [CommRing R] (γ : GL (Fin 2) R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨(γ * (Matrix.GeneralLinearGroup.diagonal ![1, Matrix.GeneralLinearGroup.det γ])⁻¹ : GL (Fin 2)
      R), by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_inv, det_diagGL_one_left,
      mul_inv_cancel, Units.val_one]⟩

section slFactor

variable {R : Type u} [CommRing R]

/-- The special linear factor of `γ` is `γ diag(1, det γ)⁻¹`. -/
theorem _root_.Matrix.GeneralLinearGroup.toGL_slFactor (γ : GL (Fin 2) R) :
    Matrix.SpecialLinearGroup.toGL γ.slFactor =
      γ * (Matrix.GeneralLinearGroup.diagonal ![1, Matrix.GeneralLinearGroup.det γ])⁻¹ :=
  Units.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.GeneralLinearGroup.slFactor]

/-- An invertible `2 × 2` matrix `γ` is its special linear factor times `diag(1, det γ)`. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL (γ : GL (Fin 2) R) :
    Matrix.SpecialLinearGroup.toGL γ.slFactor * Matrix.GeneralLinearGroup.diagonal ![1,
        Matrix.GeneralLinearGroup.det γ] =
      γ := by
  rw [Matrix.GeneralLinearGroup.toGL_slFactor, inv_mul_cancel_right]

/-- An invertible `2 × 2` matrix `γ` is, as a matrix, its special linear factor times
`diag(1, det γ)`: the matrix form of `Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL`. -/
theorem _root_.Matrix.GeneralLinearGroup.coe_eq_slFactor_mul_diagonal (γ : GL (Fin 2) R) :
    (γ : Matrix (Fin 2) (Fin 2) R) =
      (γ.slFactor : Matrix (Fin 2) (Fin 2) R) *
        Matrix.diagonal ![1, (Matrix.GeneralLinearGroup.det γ : R)] := by
  conv_lhs => rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ]
  rw [Units.val_mul, diagGL_coe_fin_two, Units.val_one,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

open scoped Matrix in
/-- A row vector times an invertible `2 × 2` matrix `γ`: multiply by the special linear factor of
`γ`, then multiply the second coordinate by `det γ`. -/
theorem _root_.Matrix.GeneralLinearGroup.vecMul_eq_vecMul_slFactor (γ : GL (Fin 2) R)
    (v : Fin 2 → R) :
    v ᵥ* (γ : Matrix (Fin 2) (Fin 2) R) =
      ![(v ᵥ* (γ.slFactor : Matrix (Fin 2) (Fin 2) R)) 0,
        Matrix.GeneralLinearGroup.det γ * (v ᵥ* (γ.slFactor : Matrix (Fin 2) (Fin 2) R)) 1] := by
  rw [Matrix.GeneralLinearGroup.coe_eq_slFactor_mul_diagonal γ, ← Matrix.vecMul_vecMul,
    Matrix.vecMul_diagonal_vec2, mul_one, mul_comm]

/-- An invertible `2 × 2` matrix of determinant one is its own special linear factor. -/
theorem _root_.Matrix.GeneralLinearGroup.toGL_slFactor_of_det_eq_one {γ : GL (Fin 2) R}
    (hγ : Matrix.GeneralLinearGroup.det γ = 1) :
    Matrix.SpecialLinearGroup.toGL γ.slFactor = γ := by
  have h : Matrix.GeneralLinearGroup.diagonal ![(1 : Rˣ), 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp [Matrix.GeneralLinearGroup.toGL_slFactor, hγ, h]

/-- The special linear factor of an element of `SL(2, R)` is the element itself. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.slFactor_toGL (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (Matrix.SpecialLinearGroup.toGL g).slFactor = g :=
  Matrix.SpecialLinearGroup.toGL_injective <|
    Matrix.GeneralLinearGroup.toGL_slFactor_of_det_eq_one
      (Matrix.SpecialLinearGroup.coeToGL_det g)

/-- The special linear factor of `diag(1, d)` is the identity. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.slFactor_diagGL (d : Rˣ) :
    (Matrix.GeneralLinearGroup.diagonal ![1, d]).slFactor = 1 := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [Matrix.GeneralLinearGroup.toGL_slFactor, map_one, det_diagGL_one_left, mul_inv_cancel]

end slFactor

end

end TauCeti

open Matrix TauCeti

namespace Matrix.SpecialLinearGroup

universe u

noncomputable section

variable {R : Type u} {n : ℕ} [CommRing R]

variable (R n) in
/-- The diagonal torus of `SL_n(R)`: the determinant-one invertible diagonal matrices, that is,
the preimage of the diagonal torus of `GL_n(R)`. -/
def diagonalTorus : Subgroup (SpecialLinearGroup (Fin n) R) :=
  (TauCeti.diagonalTorus R n).comap toGL

instance : IsMulCommutative (diagonalTorus R n) :=
  (TauCeti.diagonalTorus R n).comap_injective_isMulCommutative toGL_injective

/-- An element of `SL_n(R)` lies in its diagonal torus exactly when it lies in the diagonal torus
of `GL_n(R)`. -/
theorem mem_diagonalTorus_iff_toGL_mem {g : SpecialLinearGroup (Fin n) R} :
    g ∈ diagonalTorus R n ↔ toGL g ∈ TauCeti.diagonalTorus R n :=
  Subgroup.mem_comap

/-- An element of `SL_n(R)` lies in its diagonal torus exactly when it is a diagonal matrix. -/
@[simp]
theorem mem_diagonalTorus_iff {g : SpecialLinearGroup (Fin n) R} :
    g ∈ diagonalTorus R n ↔ (g : Matrix (Fin n) (Fin n) R).IsDiag := by
  rw [mem_diagonalTorus_iff_toGL_mem, TauCeti.mem_diagonalTorus_iff, coe_GL_coe_matrix]

/-- A matrix of `SL₂` over a commutative ring is diagonal exactly when its two off-diagonal entries
vanish. -/
theorem mem_diagonalTorus_two_iff {g : SpecialLinearGroup (Fin 2) R} :
    g ∈ diagonalTorus R 2 ↔ g 0 1 = 0 ∧ g 1 0 = 0 :=
  mem_diagonalTorus_iff.trans isDiag_fin_two_iff

/-- A diagonal entry of an element of the diagonal torus of `SL_n(R)` is nonzero. -/
theorem apply_self_ne_zero_of_mem_diagonalTorus [Nontrivial R] {g : SpecialLinearGroup (Fin n) R}
    (hg : g ∈ diagonalTorus R n) (i : Fin n) : (g : Matrix (Fin n) (Fin n) R) i i ≠ 0 := by
  have h := TauCeti.isUnit_apply_of_isDiag
    (TauCeti.mem_diagonalTorus_iff.mp (mem_diagonalTorus_iff_toGL_mem.mp hg)) i
  rw [coe_GL_coe_matrix] at h
  exact h.ne_zero

/-- The centre of `SL_n(R)` lies in the diagonal torus: a central matrix is scalar. -/
theorem center_le_diagonalTorus :
    Subgroup.center (SpecialLinearGroup (Fin n) R) ≤ diagonalTorus R n := fun g hg ↦ by
  obtain ⟨r, -, hr⟩ := mem_center_iff.mp hg
  rw [mem_diagonalTorus_iff, ← hr, Matrix.scalar_apply]
  exact Matrix.isDiag_diagonal _

/-- The determinant-one diagonal torus separates coordinates if each pair of distinct coordinates
receives different values under some diagonal element of determinant one. -/
def DiagonalTorusSeparatesCoordinates (R : Type u) [CommRing R] (n : ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ t : Fin n → Rˣ, ∏ r, (t r : R) = 1 ∧ t i ≠ t j

/-- Coordinate separation is witnessed by a determinant-one unit diagonal with different
entries at each chosen pair of distinct coordinates. -/
theorem diagonalTorusSeparatesCoordinates_iff :
    DiagonalTorusSeparatesCoordinates R n ↔
      ∀ i j : Fin n, i ≠ j → ∃ t : Fin n → Rˣ, ∏ r, (t r : R) = 1 ∧ t i ≠ t j :=
  (Iff.rfl)

/-- A unit whose square is not one makes the determinant-one diagonal torus separate
coordinates. -/
theorem diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one
    (hR : ∃ a : Rˣ, a ^ 2 ≠ 1) : DiagonalTorusSeparatesCoordinates R n := by
  obtain ⟨a, ha⟩ := hR
  intro i j hij
  refine ⟨Pi.mulSingle i a * Pi.mulSingle j a⁻¹, ?_, ?_⟩
  · simp only [Pi.mul_apply, Units.val_mul, Finset.prod_mul_distrib,
      ← Units.coe_prod, Fintype.prod_pi_mulSingle', Units.mul_inv]
  · simpa [Pi.mulSingle_apply, hij, hij.symm, eq_inv_iff_mul_eq_one, ← sq] using ha

/-- **In rank two the determinant-one diagonal torus separates the two coordinates exactly when
some unit has square different from one.** A determinant-one diagonal matrix is `diag(a, a⁻¹)`,
and its two entries differ exactly when `a ^ 2 ≠ 1`. Over `𝔽₂` and `𝔽₃` every unit has square
one, so there the torus of `SL₂` does not separate coordinates. -/
theorem diagonalTorusSeparatesCoordinates_two_iff :
    DiagonalTorusSeparatesCoordinates R 2 ↔ ∃ a : Rˣ, a ^ 2 ≠ 1 := by
  refine ⟨fun hsep ↦ ?_, diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one⟩
  obtain ⟨t, htprod, htne⟩ := hsep 0 1 (by decide)
  have h01 : t 0 * t 1 = 1 := Units.ext (by simpa [Fin.prod_univ_two] using htprod)
  exact ⟨t 0, fun hsq ↦ htne (mul_left_cancel ((sq (t 0)).symm.trans (hsq.trans h01.symm)))⟩

/-- In rank two, the matrix `diag(a, a⁻¹)` is central exactly when `a ^ 2 = 1`. -/
theorem diag2nUnit_mem_center_iff (h : (0 : Fin 2) ≠ 1) {a : Rˣ} :
    diag2nUnit h a ∈ Subgroup.center (SpecialLinearGroup (Fin 2) R) ↔ a ^ 2 = 1 := by
  rw [mem_center_iff, sq, mul_eq_one_iff_eq_inv]
  refine ⟨fun ⟨r, _, hr⟩ ↦ ?_, fun ha ↦ ⟨a, ?_, ?_⟩⟩
  · have h0 : r = a := by simpa [diag2nUnit_coe] using congrFun (congrFun hr 0) 0
    have h1 : r = (a⁻¹ : Rˣ) := by simpa [diag2nUnit_coe] using congrFun (congrFun hr 1) 1
    exact Units.ext (h0.symm.trans h1)
  · simpa [sq, ← ha] using a.mul_inv
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2nUnit_coe, ← ha]

/-- **In rank two the diagonal torus is the centre exactly when every unit has square one.** A
determinant-one diagonal matrix is `diag(a, a⁻¹)`, which is scalar exactly when `a ^ 2 = 1`. Over
`𝔽₂` and `𝔽₃` every unit has square one, so there the diagonal torus of `SL₂` is the centre. -/
theorem diagonalTorus_two_eq_center_iff :
    diagonalTorus R 2 = Subgroup.center (SpecialLinearGroup (Fin 2) R) ↔ ∀ a : Rˣ, a ^ 2 = 1 := by
  refine ⟨fun h a ↦ ?_, fun h ↦ le_antisymm (fun g hg ↦ ?_) center_le_diagonalTorus⟩
  · have hmem : diag2nUnit (show (0 : Fin 2) ≠ 1 by decide) a ∈ diagonalTorus R 2 := by
      rw [mem_diagonalTorus_iff, diag2nUnit_coe]
      exact Matrix.isDiag_diagonal _
    exact (diag2nUnit_mem_center_iff _).1 (h ▸ hmem)
  · -- A determinant-one diagonal matrix is `diag(a, a⁻¹)`, which is scalar when `a ^ 2 = 1`.
    have hdiag := mem_diagonalTorus_iff.mp hg
    have hdet := g.det_coe
    rw [Matrix.det_fin_two, hdiag (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at hdet
    have hsq : g 0 0 ^ 2 = 1 := congrArg Units.val (h (Units.mkOfMulEqOne _ _ hdet))
    have h11 : g 1 1 = g 0 0 :=
      calc g.val 1 1 = g.val 0 0 ^ 2 * g.val 1 1 := by rw [hsq, one_mul]
        _ = g.val 0 0 := by rw [sq, mul_assoc, hdet, mul_one]
    refine mem_center_iff.mpr ⟨g 0 0, hsq, (Matrix.scalar_apply _).trans ?_⟩
    refine Eq.trans ?_ hdiag.diagonal_diag
    congr 1 with i
    fin_cases i
    exacts [rfl, h11.symm]

/-- Coordinate separation implies that the unit group is nontrivial when there are at least two
coordinates. -/
theorem DiagonalTorusSeparatesCoordinates.nontrivial_of_not_subsingleton
    (hsep : DiagonalTorusSeparatesCoordinates R n) (hn : ¬ Subsingleton (Fin n)) :
    Nontrivial Rˣ := by
  let _ : Nontrivial (Fin n) := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
  obtain ⟨t, _, ht⟩ := hsep i j hij
  exact nontrivial_of_ne (t i) (t j) ht

end

end Matrix.SpecialLinearGroup

namespace Matrix.SpecialLinearGroup

/-- **The diagonal entries of a diagonal matrix of determinant one multiply to one**, since the
determinant of a diagonal matrix is the product of its diagonal entries. -/
theorem prod_diag_eq_one_of_isDiag {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] {A : SpecialLinearGroup n R} (hA : (A : Matrix n n R).IsDiag) :
    ∏ i, (A : Matrix n n R) i i = 1 := by
  rw [← det_diagonal]
  exact (congrArg det hA.diagonal_diag).trans A.prop

/-- **The adjugate of a diagonal matrix of determinant one** is the diagonal matrix of the
inverses of its diagonal entries, over a field. -/
theorem adjugate_eq_diagonal_inv_of_isDiag {K : Type*} [Field K] {n : Type*} [Fintype n]
    [DecidableEq n] {A : SpecialLinearGroup n K} (hA : (A : Matrix n n K).IsDiag) :
    (A : Matrix n n K).adjugate = diagonal fun i => (A i i)⁻¹ := by
  have hprod := prod_diag_eq_one_of_isDiag hA
  conv_lhs => rw [← hA.diagonal_diag]
  rw [adjugate_diagonal]
  exact congrArg diagonal (funext fun i => eq_inv_of_mul_eq_one_left
    ((Finset.prod_erase_mul _ _ (Finset.mem_univ i)).trans hprod))

end Matrix.SpecialLinearGroup

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups
open TauCeti

variable {R : Type*} [CommRing R]

/-- The matrix of `(Matrix.GeneralLinearGroup.diagonal ![1, d])⁻¹` is `diag(1, d⁻¹)`. -/
private theorem coe_diagGL_one_inv (d : Rˣ) :
    (((Matrix.GeneralLinearGroup.diagonal ![1, d])⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      diagonal ![1, ((d⁻¹ : Rˣ) : R)] := by
  rw [← map_inv, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugation `g ↦ diag(1, d) g diag(1, d)⁻¹` of `SL(2, R)` by the diagonal element
`Matrix.GeneralLinearGroup.diagonal ![1, d]` of `GL(2, R)`, following the convention `x ↦ a x a⁻¹`
of
`MulAut.conj`. -/
def conjDiagonal (d : Rˣ) : SL(2, R) →* SL(2, R) where
  toFun g := .mk ((Matrix.GeneralLinearGroup.diagonal ![1, d] : Matrix (Fin 2) (Fin 2) R) * g *
      ((Matrix.GeneralLinearGroup.diagonal ![1, d])⁻¹ : GL (Fin 2) R)) <| by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul, det_coe]
  map_one' := by
    ext : 1
    rw [coe_mk, coe_one, Matrix.mul_one, Units.mul_inv]
  map_mul' g h := by
    ext : 1
    simp only [coe_mk, coe_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((Matrix.GeneralLinearGroup.diagonal ![1,
        d])⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R),
      Units.inv_mul, Matrix.one_mul]

/-- The matrix of `conjDiagonal d g` is `diag(1, d) g diag(1, d)⁻¹`. -/
@[simp]
theorem coe_conjDiagonal (d : Rˣ) (g : SL(2, R)) :
    (conjDiagonal d g : Matrix (Fin 2) (Fin 2) R) =
      diagonal ![1, (d : R)] * g * diagonal ![1, ((d⁻¹ : Rˣ) : R)] := by
  rw [conjDiagonal, MonoidHom.coe_mk, OneHom.coe_mk, coe_mk, diagGL_coe_fin_two, Units.val_one,
    coe_diagGL_one_inv]

/-- In `GL(2, R)`, `conjDiagonal d g` is the conjugate of `g` by
`Matrix.GeneralLinearGroup.diagonal ![1, d]`. -/
theorem toGL_conjDiagonal (d : Rˣ) (g : SL(2, R)) :
    toGL (conjDiagonal d g) = Matrix.GeneralLinearGroup.diagonal ![1,
        d] * toGL g * (Matrix.GeneralLinearGroup.diagonal ![1, d])⁻¹ :=
  Units.ext (rfl)

/-- Diagonal conjugation is natural in the ring: a ring homomorphism `f` sends the conjugate of
`g` by `diag(1, d)` to the conjugate of `f g` by `diag(1, f d)`. -/
@[simp]
theorem map_conjDiagonal {S : Type*} [CommRing S] (f : R →+* S) (d : Rˣ) (g : SL(2, R)) :
    map f (conjDiagonal d g) = conjDiagonal (Units.map (f : R →* S) d) (map f g) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal conjugation sends `g` to `g'` exactly when their matrices satisfy
`g' diag(1, d) = diag(1, d) g`. -/
theorem conjDiagonal_eq_iff (d : Rˣ) {g g' : SL(2, R)} :
    conjDiagonal d g = g' ↔
      (g' : Matrix (Fin 2) (Fin 2) R) * diagonal ![1, (d : R)] = diagonal ![1, (d : R)] * g := by
  rw [← toGL_inj, toGL_conjDiagonal, mul_inv_eq_iff_eq_mul, eq_comm, Units.ext_iff,
    Units.val_mul, Units.val_mul, diagGL_coe_fin_two, Units.val_one, coe_GL_coe_matrix,
    coe_GL_coe_matrix]

/-- Conjugation by `diag(1, d)⁻¹` undoes conjugation by `diag(1, d)`. -/
@[simp]
theorem conjDiagonal_inv_conjDiagonal (d : Rˣ) (g : SL(2, R)) :
    conjDiagonal d⁻¹ (conjDiagonal d g) = g := by
  have h : Matrix.GeneralLinearGroup.diagonal ![1, d⁻¹] = (Matrix.GeneralLinearGroup.diagonal ![1,
      d] : GL (Fin 2) R)⁻¹ := by
    rw [← map_inv]
    congr 1
    ext i : 1
    fin_cases i <;> simp
  rw [← toGL_inj, toGL_conjDiagonal, toGL_conjDiagonal, h, inv_inv]
  group

/-- Conjugation by `diag(1, d)` undoes conjugation by `diag(1, d)⁻¹`. -/
@[simp]
theorem conjDiagonal_conjDiagonal_inv (d : Rˣ) (g : SL(2, R)) :
    conjDiagonal d (conjDiagonal d⁻¹ g) = g := by
  simpa using conjDiagonal_inv_conjDiagonal d⁻¹ g

end Matrix.SpecialLinearGroup
