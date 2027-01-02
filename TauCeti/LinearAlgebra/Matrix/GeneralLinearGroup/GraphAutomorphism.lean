/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.Data.Fin.Rev
import Mathlib.Tactic.FinCases

/-!
# The pinned type-A graph automorphism on matrices

Inverse transpose is an automorphism of `GL_n(A)` over any commutative semiring. Over a
commutative ring, conjugating it by the signed reversal matrix gives the pinned type-`A_r`
graph automorphism

```text
g ↦ Q (g⁻¹)ᵀ Q⁻¹,
```

where `Q` reverses the standard basis and alternates its signs. The sign correction is essential:
it makes the automorphism carry each positive simple-root transvection to the positive
simple-root transvection at the reversed Dynkin node, with the parameter unchanged. Without it,
inverse transpose would introduce a minus sign.

The construction is over an arbitrary commutative ring and is natural under ring homomorphisms.
It is the matrix-points input for the graph automorphism of the full-weight type-`A` Chevalley
carrier.

## Main definitions

* `Matrix.GeneralLinearGroup.inverseTranspose`: the automorphism `g ↦ (g⁻¹)ᵀ`.
* `TauCeti.typeAGraphConjugator`: the signed reversal matrix `Q`.
* `TauCeti.typeAGraphAutomorphism`: the pinned graph automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹`.
* `TauCeti.typeAGraphMulAut`: the action of `{1, -1}` in which `-1` acts by this automorphism.

## Main results

* `TauCeti.typeAGraphAutomorphism_eq_iff_mul_conjugator_mul_transpose_eq` and
  `TauCeti.typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq`: the automorphism carries
  `g` to `h` exactly when `h * Q * gᵀ = Q`, equivalently when `gᵀ * Q * h = Q`.
* `TauCeti.typeAGraphAutomorphism_transvectionUnit`: the sign-free equation on every positive
  simple-root subgroup.
* `TauCeti.typeAGraphAutomorphism_transvectionUnit_lower`: the corresponding equation on every
  negative simple-root subgroup.
* `TauCeti.typeAGraphAutomorphism_transvectionUnit_of_ne`: the equation on the root subgroup of an
  arbitrary root `ε_i - ε_j`, where the parameter is rescaled by the sign `(-1) ^ (i + j + 1)`.
* `TauCeti.typeAGraphAutomorphism_diagGL`: the automorphism reverses and inverts diagonal entries.
* `TauCeti.typeAGraphAutomorphism_apply_apply`: the signed entrywise formula on the inverse matrix.
* `TauCeti.transpose_typeAGraphConjugator`: `Qᵀ = (-1) ^ r • Q`.
* `TauCeti.det_typeAGraphAutomorphism`, `TauCeti.charpoly_typeAGraphAutomorphism`: the image of `g`
  has the determinant and the characteristic polynomial of `g⁻¹`.
* `TauCeti.typeAGraphAutomorphism_permutationGL`: the image of the matrix of a permutation that
  commutes with the reversal.
* `TauCeti.typeAGraphAutomorphism_mem_upperTriangularGroup_iff`: preservation of
  upper triangularity.
* `TauCeti.typeAGraphAutomorphism_mul_self`: the automorphism has order dividing two.
* `TauCeti.map_typeAGraphAutomorphism`: the construction is natural in the coefficient ring.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.15.
* R. Steinberg, *Lectures on Chevalley Groups*, §10.
-/

public section

open Matrix

namespace TauCeti

universe u

variable {A : Type u}

section Ring

variable [Ring A]

/-- The alternating diagonal signs used to pin the type-`A_r` graph automorphism. -/
private def typeAGraphSign (i : Fin (r + 1)) : Aˣ := (-1 : Aˣ) ^ (i : ℕ)

private theorem typeAGraphSign_inv (i : Fin (r + 1)) :
    (typeAGraphSign (A := A) i)⁻¹ = typeAGraphSign (A := A) i := by
  apply inv_eq_iff_mul_eq_one.mpr
  simp only [typeAGraphSign, ← pow_add, ← two_mul (i : ℕ), pow_mul]
  simp

private theorem coe_typeAGraphSign (i : Fin (r + 1)) :
    ((typeAGraphSign (A := A) i : Aˣ) : A) = (-1 : A) ^ (i : ℕ) := by
  simp [typeAGraphSign]

/-- The signed reversal matrix `Q` used in the pinned type-`A_r` graph automorphism. It first
reverses the standard basis and then applies alternating signs. -/
def typeAGraphConjugator (r : ℕ) (A : Type u) [Ring A] : GL (Fin (r + 1)) A :=
  GeneralLinearGroup.diagonal (typeAGraphSign (A := A)) * permutationGL (k := A) Fin.revPerm

/-- The signed reversal matrix has its alternating signs on the anti-diagonal. -/
@[simp]
theorem typeAGraphConjugator_apply (r : ℕ) (i j : Fin (r + 1)) :
    (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) i j =
      if j = i.rev then (-1 : A) ^ (i : ℕ) else 0 := by
  rw [typeAGraphConjugator, coe_mul_permutationGL_apply]
  have h : (i = j.rev) ↔ (j = i.rev) := by
    rw [← Fin.rev_eq_iff, eq_comm]
  simp only [Fin.revPerm_apply, GeneralLinearGroup.coe_diagonal_apply_apply, coe_typeAGraphSign, h]

/-- The signed reversal form in dimension three. -/
theorem coe_typeAGraphConjugator_two :
    (typeAGraphConjugator 2 A : Matrix (Fin 3) (Fin 3) A) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typeAGraphConjugator_apply]

/-- The signed reversal matrix reverses coordinates and applies alternating signs. -/
theorem coe_typeAGraphConjugator_mulVec (r : ℕ) (w : Fin (r + 1) → A) :
    (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *ᵥ w =
      fun i : Fin (r + 1) ↦ (-1 : A) ^ (i : ℕ) * w i.rev := by
  ext i
  simp [mulVec, dotProduct, typeAGraphConjugator_apply, ite_mul]

/-- In dimension three the signed reversal matrix acts by `w ↦ (w 2, -w 1, w 0)`. -/
theorem coe_typeAGraphConjugator_two_mulVec (w : Fin 3 → A) :
    (typeAGraphConjugator 2 A : Matrix (Fin 3) (Fin 3) A) *ᵥ w = ![w 2, -w 1, w 0] := by
  rw [coe_typeAGraphConjugator_mulVec]
  ext i
  fin_cases i <;> simp

/-- The bilinear pairing for the signed reversal form in arbitrary dimension. -/
theorem dotProduct_typeAGraphConjugator_mulVec (r : ℕ) (v w : Fin (r + 1) → A) :
    v ⬝ᵥ ((typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *ᵥ w) =
      ∑ i : Fin (r + 1), (-1 : A) ^ (i : ℕ) * (v i * w i.rev) := by
  rw [coe_typeAGraphConjugator_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← ((Commute.neg_one_left (v i)).pow_left (i : ℕ)).eq, mul_assoc]

/-- The bilinear pairing for the signed reversal form in dimension three. -/
theorem dotProduct_typeAGraphConjugator_two_mulVec (v w : Fin 3 → A) :
    v ⬝ᵥ ((typeAGraphConjugator 2 A : Matrix (Fin 3) (Fin 3) A) *ᵥ w) =
      v 0 * w 2 - v 1 * w 1 + v 2 * w 0 := by
  simp [dotProduct_typeAGraphConjugator_mulVec, Fin.sum_univ_three, sub_eq_add_neg]

/-- The transpose of the signed reversal matrix is `(-1) ^ r` times the matrix: the form of Gram
matrix `Q` is symmetric for even `r` and skew-symmetric for odd `r`. -/
theorem transpose_typeAGraphConjugator (r : ℕ) :
    (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)ᵀ =
      (-1 : A) ^ r • (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) := by
  ext i j
  simp only [transpose_apply, typeAGraphConjugator_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : j = i.rev
  · subst h
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    simp only [Fin.rev_rev, ↓reduceIte]
    rw [← pow_add, show r + (i : ℕ) = (i.rev : ℕ) + 2 * i by rw [Fin.val_rev]; omega, pow_add,
      pow_mul, neg_one_sq, one_pow, mul_one]
  · have h' : i ≠ j.rev := fun h' ↦ h (by rw [h', Fin.rev_rev])
    simp only [h, h', ↓reduceIte, mul_zero]

private theorem permutationGL_rev_inv {A : Type u} [Semiring A] (r : ℕ) :
    (permutationGL (k := A) (Fin.revPerm : Equiv.Perm (Fin (r + 1))))⁻¹ =
      permutationGL (k := A) Fin.revPerm := by
  rw [← map_inv]
  congr 1

/-- The square of the signed reversal matrix is the scalar matrix `(-1)^r I`. -/
theorem typeAGraphConjugator_mul_self (r : ℕ) :
    typeAGraphConjugator r A * typeAGraphConjugator r A =
      Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r) := by
  let d : GL (Fin (r + 1)) A := GeneralLinearGroup.diagonal (typeAGraphSign (A := A))
  let p : GL (Fin (r + 1)) A := permutationGL (k := A) Fin.revPerm
  have hp : p * p = 1 :=
    inv_eq_iff_mul_eq_one.mp (permutationGL_rev_inv (A := A) r)
  have hpd : p * d * p⁻¹ = GeneralLinearGroup.diagonal (fun i => typeAGraphSign (A := A) i.rev) :=
      by
    simpa only [p, d, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply] using
      permutationGL_mul_diagGL_mul_inv (k := A)
        (Fin.revPerm : Equiv.Perm (Fin (r + 1))) (typeAGraphSign (A := A))
  -- Normalize the public conjugator definition to the local names used in the calculation.
  change (d * p) * (d * p) = _
  calc
    _ = d * (p * d * p⁻¹) * (p * p) := by group
    _ = d * GeneralLinearGroup.diagonal (fun i => typeAGraphSign (A := A) i.rev) * 1 :=
        by rw [hpd, hp]
    _ = GeneralLinearGroup.diagonal (fun i =>
        typeAGraphSign (A := A) i * typeAGraphSign (A := A) i.rev) := by
      rw [mul_one, ← map_mul]
      rfl
    _ = GeneralLinearGroup.diagonal (fun _ : Fin (r + 1) => (-1 : Aˣ) ^ r) := by
      congr 1
      funext i
      simp only [typeAGraphSign, ← pow_add]
      congr 1
      simp [Fin.val_rev]
      omega
    _ = Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r) := diagGL_const _

/-- The signed reversal matrix in dimension three squares to one. -/
@[simp]
theorem typeAGraphConjugator_two_mul_self :
    typeAGraphConjugator 2 A * typeAGraphConjugator 2 A = 1 := by
  simpa only [neg_one_sq, map_one] using typeAGraphConjugator_mul_self (A := A) 2

/-- The signed reversal matrix in dimension three is its own inverse. -/
@[simp]
theorem typeAGraphConjugator_two_inv :
    (typeAGraphConjugator 2 A)⁻¹ = typeAGraphConjugator 2 A :=
  inv_eq_of_mul_eq_one_right typeAGraphConjugator_two_mul_self

/-- Conjugation by the signed reversal matrix reverses the diagonal entries. -/
@[simp]
theorem typeAGraphConjugator_mul_diagGL_mul_inv (r : ℕ) (d : Fin (r + 1) → Aˣ) :
    typeAGraphConjugator r A * GeneralLinearGroup.diagonal d * (typeAGraphConjugator r A)⁻¹ =
      GeneralLinearGroup.diagonal (fun i => d i.rev) := by
  let s : Fin (r + 1) → Aˣ := typeAGraphSign (A := A)
  let p : GL (Fin (r + 1)) A := permutationGL (k := A) Fin.revPerm
  have hp : p * GeneralLinearGroup.diagonal d * p⁻¹ = GeneralLinearGroup.diagonal (fun i =>
      d i.rev) := by
    simpa only [p, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply] using
      permutationGL_mul_diagGL_mul_inv (k := A)
        (Fin.revPerm : Equiv.Perm (Fin (r + 1))) d
  -- Normalize the public conjugator definition to the local signed diagonal and reversal.
  change (GeneralLinearGroup.diagonal s * p) * GeneralLinearGroup.diagonal d *
      (GeneralLinearGroup.diagonal s * p)⁻¹ = _
  calc
    _ = GeneralLinearGroup.diagonal s * (p * GeneralLinearGroup.diagonal d * p⁻¹) *
        (GeneralLinearGroup.diagonal s)⁻¹ := by group
    _ = GeneralLinearGroup.diagonal s * GeneralLinearGroup.diagonal (fun i => d i.rev) *
        (GeneralLinearGroup.diagonal s)⁻¹ := by rw [hp]
    _ = GeneralLinearGroup.diagonal (fun i => d i.rev) := by
      rw [← map_inv]
      simp only [← map_mul]
      congr 1
      funext i
      have hcomm := (Commute.neg_one_left (d i.rev)).pow_left (i : ℕ)
      simpa only [s, typeAGraphSign, Pi.mul_apply, Pi.inv_apply] using
        hcomm.mul_inv_cancel

/-- The signed reversal matrix normalizes the diagonal torus. -/
theorem typeAGraphConjugator_mem_normalizer_diagonalTorus (r : ℕ) :
    typeAGraphConjugator r A ∈
      Subgroup.normalizer (diagonalTorus A (r + 1) : Set (GL (Fin (r + 1)) A)) := by
  rw [typeAGraphConjugator]
  exact mul_mem
    (Subgroup.le_normalizer (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩))
    (permutationGL_mem_normalizer Fin.revPerm)

/-- Entrywise base change carries the signed reversal matrix to the signed reversal matrix. -/
@[simp]
theorem map_typeAGraphConjugator {B : Type*} [Ring B] (f : A →+* B) (r : ℕ) :
    Units.map (MonoidHom.ofClass (f.mapMatrix (m := Fin (r + 1)))) (typeAGraphConjugator r A) =
      typeAGraphConjugator r B := by
  apply Units.ext
  ext i j
  simp [typeAGraphConjugator, typeAGraphSign, Fin.rev_eq_iff]

/-- Entrywise base change carries the underlying signed reversal matrix to the same matrix
in the target ring. -/
@[simp]
theorem map_coe_typeAGraphConjugator {B : Type*} [Ring B] (f : A →+* B) (r : ℕ) :
    (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A).map f =
      (typeAGraphConjugator r B : Matrix (Fin (r + 1)) (Fin (r + 1)) B) := by
  have hmap := congrArg Units.val (map_typeAGraphConjugator f r)
  rwa [Units.coe_map, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] at hmap

end Ring

variable [CommRing A]

/-- **The pinned graph automorphism of the type-`A_r` matrix group.** It is signed reverse
inverse transpose, `g ↦ Q (g⁻¹)ᵀ Q⁻¹`. -/
def typeAGraphAutomorphism (r : ℕ) (A : Type u) [CommRing A] :
    GL (Fin (r + 1)) A ≃* GL (Fin (r + 1)) A :=
  Matrix.GeneralLinearGroup.inverseTranspose.trans (MulAut.conj (typeAGraphConjugator r A))

/-- The type-`A` graph automorphism is conjugated inverse transpose. -/
theorem typeAGraphAutomorphism_apply (r : ℕ) (g : GL (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A g =
      typeAGraphConjugator r A * Matrix.GeneralLinearGroup.inverseTranspose g *
        (typeAGraphConjugator r A)⁻¹ :=
  (rfl)

/-- The graph automorphism reverses the two indices of the inverse matrix and multiplies
its entries by the alternating row and column signs. -/
@[simp]
theorem typeAGraphAutomorphism_apply_apply (r : ℕ) (g : GL (Fin (r + 1)) A)
    (i j : Fin (r + 1)) :
    (typeAGraphAutomorphism r A g : Matrix (Fin (r + 1)) (Fin (r + 1)) A) i j =
      (-1 : A) ^ (i : ℕ) *
        ((g⁻¹ : GL (Fin (r + 1)) A) : Matrix (Fin (r + 1)) (Fin (r + 1)) A) j.rev i.rev *
        (-1 : A) ^ (j : ℕ) := by
  have hmiddle := coe_permutationGL_inv_mul_mul_permutationGL_apply
    Fin.revPerm (Matrix.GeneralLinearGroup.inverseTranspose g) i j
  rw [permutationGL_rev_inv] at hmiddle
  -- Regroup the signed conjugation so diagonal multiplication acts only on the outside.
  rw [typeAGraphAutomorphism_apply, typeAGraphConjugator, _root_.mul_inv_rev,
    ← mul_assoc, mul_assoc (GeneralLinearGroup.diagonal _),
        mul_assoc (GeneralLinearGroup.diagonal _),
    permutationGL_rev_inv, ← map_inv (GeneralLinearGroup.diagonal (R := A))]
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply,
      GeneralLinearGroup.coe_diagonal_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, hmiddle]
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, typeAGraphSign]

/-- Inverse transpose fixes the signed reversal matrix. -/
@[simp]
theorem inverseTranspose_typeAGraphConjugator (r : ℕ) :
    Matrix.GeneralLinearGroup.inverseTranspose (typeAGraphConjugator r A) =
      typeAGraphConjugator r A := by
  simp only [typeAGraphConjugator, map_mul, inverseTranspose_diagGL,
    inverseTranspose_permutationGL, typeAGraphSign_inv]

/-- The inverse of the native signed reversal matrix is its transpose. -/
theorem typeAGraphConjugator_inv_eq_transpose (r : ℕ) :
    (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)⁻¹ =
      (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)ᵀ := by
  have h := congrArg
    (fun g : GeneralLinearGroup (Fin (r + 1)) A ↦
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) A))
    (inverseTranspose_typeAGraphConjugator (A := A) r)
  rw [GeneralLinearGroup.coe_inverseTranspose] at h
  simpa only [transpose_transpose, GeneralLinearGroup.coe_inv] using
    congrArg Matrix.transpose h

private theorem typeAGraphAutomorphism_eq_iff_gl (r : ℕ) (g h : GL (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A g = h ↔
      h * typeAGraphConjugator r A * (Matrix.GeneralLinearGroup.inverseTranspose g)⁻¹ =
        typeAGraphConjugator r A := by
  rw [typeAGraphAutomorphism_apply, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- **The pinned type-`A` graph automorphism, read as an invariance equation.** The automorphism
carries `g` to `h` exactly when `h * Q * gᵀ = Q`, with `Q` the signed reversal matrix.

Composing with an entrywise ring endomorphism `σ` and taking `g = σ h` reads the equation as the
invariance of the `σ`-sesquilinear form of Gram matrix `Q` under `h`, in the transposed form
recorded by `TauCeti.typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq`. That is the
shape of a unitarity condition, but not yet that condition: `σ` is only assumed to be a ring
endomorphism, and `Q` is the reversal matrix with alternating signs, so `Qᵀ = (-1) ^ r • Q`.
For involutive `σ`, even `r` gives a Hermitian form and odd `r` gives a skew-Hermitian form,
which is again Hermitian exactly where `-1 = 1`, as in characteristic two. -/
@[simp]
theorem typeAGraphAutomorphism_eq_iff_mul_conjugator_mul_transpose_eq (r : ℕ)
    (g h : GL (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A g = h ↔
      (h : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *
            (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *
            (g : Matrix (Fin (r + 1)) (Fin (r + 1)) A).transpose =
          (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) := by
  rw [typeAGraphAutomorphism_eq_iff_gl, ← Units.val_inj]
  simp only [Units.val_mul, ← map_inv, Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]

-- The square of the signed reversal matrix is a scalar, hence central, so the two outer factors of
-- an invariance equation may be exchanged.
private theorem mul_typeAGraphConjugator_mul_swap (r : ℕ) {a b : GL (Fin (r + 1)) A}
    (h : a * typeAGraphConjugator r A * b = typeAGraphConjugator r A) :
    b * typeAGraphConjugator r A * a = typeAGraphConjugator r A := by
  have hb : b = (a * typeAGraphConjugator r A)⁻¹ * typeAGraphConjugator r A :=
    eq_inv_mul_iff_mul_eq.mpr h
  subst hb
  calc (a * typeAGraphConjugator r A)⁻¹ * typeAGraphConjugator r A *
        typeAGraphConjugator r A * a
      = (a * typeAGraphConjugator r A)⁻¹ *
          (typeAGraphConjugator r A * typeAGraphConjugator r A) * a := by group
    _ = (a * typeAGraphConjugator r A)⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r) * a) := by
        rw [typeAGraphConjugator_mul_self, mul_assoc]
    _ = (a * typeAGraphConjugator r A)⁻¹ *
          (a * (typeAGraphConjugator r A * typeAGraphConjugator r A)) := by
        rw [Matrix.GeneralLinearGroup.scalar_commute, typeAGraphConjugator_mul_self]
    _ = typeAGraphConjugator r A := by group

/-- **The invariance equation of the pinned type-`A` graph automorphism, transposed.** The
automorphism carries `g` to `h` exactly when `gᵀ * Q * h = Q`.

The two outer factors of `TauCeti.typeAGraphAutomorphism_eq_iff_mul_conjugator_mul_transpose_eq`
may be exchanged because the square of the signed reversal matrix is a scalar. Composing with an
entrywise ring endomorphism `σ` and taking `g = σ h`, this is the equation `h* * Q * h = Q` saying
that `h` is an isometry of the `σ`-sesquilinear form of Gram matrix `Q`, with `h* = (σ h)ᵀ`. It is
the classical unitarity condition only where that form is Hermitian, which needs `σ` an involution,
not assumed here, and needs `Qᵀ = Q`: since `Qᵀ = (-1) ^ r • Q`, even `r` gives that outright,
while odd `r` gives a skew-Hermitian form, again Hermitian exactly where `-1 = 1`, as in
characteristic two. For `σ` the identity the form is bilinear, symmetric for even `r` and
alternating for odd `r`. -/
theorem typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq (r : ℕ)
    (g h : GL (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A g = h ↔
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) A).transpose *
            (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *
            (h : Matrix (Fin (r + 1)) (Fin (r + 1)) A) =
          (typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) := by
  rw [typeAGraphAutomorphism_eq_iff_gl]
  refine Iff.trans ⟨mul_typeAGraphConjugator_mul_swap r, mul_typeAGraphConjugator_mul_swap r⟩ ?_
  rw [← Units.val_inj]
  simp only [Units.val_mul, ← map_inv, Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]

/-- Applying the pinned type-`A` graph automorphism twice is the identity. -/
@[simp]
theorem typeAGraphAutomorphism_typeAGraphAutomorphism (r : ℕ)
    (g : GL (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A (typeAGraphAutomorphism r A g) = g := by
  rw [typeAGraphAutomorphism_apply, typeAGraphAutomorphism_apply, map_mul, map_mul,
    inverseTranspose_typeAGraphConjugator,
    Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose, map_inv,
    inverseTranspose_typeAGraphConjugator]
  calc
    typeAGraphConjugator r A *
          (typeAGraphConjugator r A * g * (typeAGraphConjugator r A)⁻¹) *
        (typeAGraphConjugator r A)⁻¹ =
        (typeAGraphConjugator r A * typeAGraphConjugator r A) * g *
          (typeAGraphConjugator r A * typeAGraphConjugator r A)⁻¹ := by group
    _ = Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r) * g *
          (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r))⁻¹ := by
      rw [typeAGraphConjugator_mul_self]
    _ = g := by
      rw [Matrix.GeneralLinearGroup.scalar_commute]
      group

/-- The graph automorphism inverts the determinant. -/
@[simp]
theorem det_typeAGraphAutomorphism (r : ℕ) (g : GL (Fin (r + 1)) A) :
    (typeAGraphAutomorphism r A g).det = g.det⁻¹ := by
  rw [typeAGraphAutomorphism_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm,
    GeneralLinearGroup.det_inverseTranspose]

/-- The image of `g` under the graph automorphism has the characteristic polynomial of `g⁻¹`. -/
theorem charpoly_typeAGraphAutomorphism (r : ℕ) (g : GL (Fin (r + 1)) A) :
    (typeAGraphAutomorphism r A g).val.charpoly = (g⁻¹).val.charpoly := by
  rw [typeAGraphAutomorphism_apply, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv,
    charpoly_units_conj, GeneralLinearGroup.coe_inverseTranspose, charpoly_transpose]

/-- On the permutation matrix of a permutation that commutes with the reversal, the graph
automorphism is conjugation by the diagonal matrix with alternating signs. -/
theorem typeAGraphAutomorphism_permutationGL (r : ℕ) {σ : Equiv.Perm (Fin (r + 1))}
    (hσ : Commute σ Fin.revPerm) :
    typeAGraphAutomorphism r A (permutationGL σ) =
      GeneralLinearGroup.diagonal (fun i : Fin (r + 1) ↦ (-1) ^ (i : ℕ)) * permutationGL σ *
        (GeneralLinearGroup.diagonal fun i : Fin (r + 1) ↦ (-1) ^ (i : ℕ))⁻¹ := by
  have h := Fin.commute_revPerm_iff.1 hσ
  ext i j
  rw [typeAGraphAutomorphism_apply_apply, diagGL_mul_mul_inv_apply, ← map_inv, permutationGL_coe,
    permutationGL_coe, inv_inv]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h, Equiv.Perm.inv_def, ← inv_pow,
    Equiv.symm_apply_eq, eq_comm (a := i)]

/-- Signed reverse inverse transpose preserves the upper-triangular subgroup over every
commutative ring. -/
@[simp↓]
theorem typeAGraphAutomorphism_mem_upperTriangularGroup_iff (r : ℕ)
    (g : GL (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A g ∈ upperTriangularGroup (Fin (r + 1)) A ↔
      g ∈ upperTriangularGroup (Fin (r + 1)) A := by
  have hpres (h : GL (Fin (r + 1)) A)
      (hh : h ∈ upperTriangularGroup (Fin (r + 1)) A) :
      typeAGraphAutomorphism r A h ∈ upperTriangularGroup (Fin (r + 1)) A := by
    have hinv := (upperTriangularGroup (Fin (r + 1)) A).inv_mem hh
    rw [UpperTriangularGroup.mem_iff] at hinv ⊢
    intro i j hji
    have hz := hinv (i := j.rev) (j := i.rev) (Fin.rev_lt_rev.mpr hji)
    simp only [typeAGraphAutomorphism_apply_apply, hz, mul_zero, zero_mul]
  refine ⟨fun h => ?_, hpres g⟩
  simpa only [typeAGraphAutomorphism_typeAGraphAutomorphism] using
    hpres (typeAGraphAutomorphism r A g) h

/-- The pinned type-`A` graph automorphism has order dividing two. -/
@[simp]
theorem typeAGraphAutomorphism_mul_self (r : ℕ) :
    typeAGraphAutomorphism r A * typeAGraphAutomorphism r A = 1 := by
  apply DFunLike.ext _ _
  intro g
  exact typeAGraphAutomorphism_typeAGraphAutomorphism r g

/-- **The action of `{1, -1}` on `GL_{r+1}(A)`** in which `-1` acts by the pinned type-`A` graph
automorphism. -/
def typeAGraphMulAut (r : ℕ) (A : Type u) [CommRing A] : ℤˣ →* MulAut (GL (Fin (r + 1)) A) :=
  intUnitsHomOfMulSelfEqOne (typeAGraphAutomorphism r A) (typeAGraphAutomorphism_mul_self r)

/-- The sign `-1` acts by the graph automorphism. The sign `1` acts trivially by `map_one`. -/
@[simp]
theorem typeAGraphMulAut_neg_one (r : ℕ) :
    typeAGraphMulAut r A (-1) = typeAGraphAutomorphism r A :=
  intUnitsHomOfMulSelfEqOne_neg_one _ _

private theorem typeAGraphAutomorphism_transvectionUnit_aux (r : ℕ)
    {i j : Fin (r + 1)} (hij : i ≠ j) (c : A) :
    typeAGraphAutomorphism r A (transvectionUnit hij c) =
      transvectionUnit (Fin.rev_injective.ne hij.symm)
        ((typeAGraphSign (A := A) j.rev : A) * (-c) *
          ((typeAGraphSign (A := A) i.rev)⁻¹ : Aˣ)) := by
  rw [typeAGraphAutomorphism_apply, inverseTranspose_transvectionUnit]
  let d : GL (Fin (r + 1)) A := GeneralLinearGroup.diagonal (typeAGraphSign (A := A))
  let p : GL (Fin (r + 1)) A := permutationGL (k := A) Fin.revPerm
  -- Unfold the public conjugator into the local diagonal/reversal factors; rewriting cannot
  -- match this factorization beneath both multiplication and inversion at once.
  change (d * p) * transvectionUnit hij.symm (-c) * (d * p)⁻¹ = _
  calc
    _ = d * (p * transvectionUnit hij.symm (-c) * p⁻¹) * d⁻¹ := by group
    _ = d * transvectionUnit (Fin.rev_injective.ne hij.symm) (-c) * d⁻¹ := by
      congr 2
      simpa only [p, permutationGL_rev_inv, Fin.revPerm_symm, Fin.revPerm_apply] using
        permutationGL_inv_mul_transvectionUnit_mul_permutationGL Fin.revPerm hij.symm (-c)
    _ = _ := by rw [diagGL_mul_transvectionUnit_mul_inv]

/-- **The pinned graph automorphism on an arbitrary root subgroup.** For every root `ε_i - ε_j` of
the type-`A_r` system, that is every pair of distinct matrix indices, the automorphism carries the
elementary transvection `x_{ij}(c)` to `x_{rev j, rev i}(ε c)` with the sign

```text
ε = (-1) ^ (i + j + 1).
```

The reversal of the two indices is the reversal of the Bourbaki numbering, and the sign is the one
produced by the signed conjugator `TauCeti.typeAGraphConjugator` of this construction: it is what
the alternating diagonal signs of `Q` contribute once the reversal has moved the transvection. The
sign is `1` whenever the sum `i + j` is odd, which it is on every simple root, where
`TauCeti.typeAGraphAutomorphism_transvectionUnit` records the sign-free equation; it is `-1` on the
roots with even index sum, for instance on `ε_0 - ε_2` once the rank is at least two, and that value
differs from `1` exactly when `(-1 : A) ≠ 1`. Whether some other parametrization of the root
subgroups makes every sign trivial at once is not addressed here; for that question see
R. W. Carter, *Simple Groups of Lie Type*, §12.2. -/
@[simp]
theorem typeAGraphAutomorphism_transvectionUnit_of_ne (r : ℕ) {i j : Fin (r + 1)}
    (hij : i ≠ j) (c : A) :
    typeAGraphAutomorphism r A (transvectionUnit hij c) =
      transvectionUnit (Fin.rev_injective.ne hij.symm)
        ((-1 : A) ^ ((i : ℕ) + (j : ℕ) + 1) * c) := by
  rw [typeAGraphAutomorphism_transvectionUnit_aux, typeAGraphSign_inv]
  congr 1
  rw [coe_typeAGraphSign, coe_typeAGraphSign]
  calc ((-1 : A) ^ (j.rev : ℕ)) * (-c) * ((-1 : A) ^ (i.rev : ℕ))
      = (-1 : A) ^ ((j.rev : ℕ) + (i.rev : ℕ) + 1) * c := by
        rw [pow_add, pow_add, pow_one]
        ring
    _ = (-1 : A) ^ ((i : ℕ) + (j : ℕ) + 1) * c := by
        rw [Fin.neg_one_pow_rev_add_rev_add_one]

/-- **The pinned graph automorphism reverses the positive simple-root subgroups without changing
their parameters.** In Bourbaki numbering, the node `i` is carried to `i.rev`. The sign that
`TauCeti.typeAGraphAutomorphism_transvectionUnit_of_ne` attaches to a general root is trivial here,
the two matrix indices `i` and `i + 1` of a simple root having odd sum. That general equation is
the `@[simp]` form, and `simp` reaches this one through it, so this lemma is not itself `simp`. -/
theorem typeAGraphAutomorphism_transvectionUnit (r : ℕ) (i : Fin r) (c : A) :
    typeAGraphAutomorphism r A
        (transvectionUnit (Fin.castSucc_lt_succ (i := i)).ne c) =
      transvectionUnit (Fin.castSucc_lt_succ (i := i.rev)).ne c := by
  have hsign : (-1 : A) ^ ((i.castSucc : ℕ) + ((i.succ : Fin (r + 1)) : ℕ) + 1) = 1 :=
    Even.neg_one_pow ⟨(i : ℕ) + 1, by simp only [Fin.val_castSucc, Fin.val_succ]; omega⟩
  simpa only [Fin.rev_succ, Fin.rev_castSucc, hsign, one_mul] using
    typeAGraphAutomorphism_transvectionUnit_of_ne r (Fin.castSucc_lt_succ (i := i)).ne c

/-- The pinned graph automorphism reverses the negative simple-root subgroups without changing
their parameters. As for the positive simple roots,
`TauCeti.typeAGraphAutomorphism_transvectionUnit_of_ne` is the `@[simp]` form that `simp` uses to
reach this one. -/
theorem typeAGraphAutomorphism_transvectionUnit_lower (r : ℕ) (i : Fin r) (c : A) :
    typeAGraphAutomorphism r A
        (transvectionUnit (Fin.castSucc_lt_succ (i := i)).ne' c) =
      transvectionUnit (Fin.castSucc_lt_succ (i := i.rev)).ne' c := by
  have hsign : (-1 : A) ^ (((i.succ : Fin (r + 1)) : ℕ) + (i.castSucc : ℕ) + 1) = 1 :=
    Even.neg_one_pow ⟨(i : ℕ) + 1, by simp only [Fin.val_castSucc, Fin.val_succ]; omega⟩
  simpa only [Fin.rev_castSucc, Fin.rev_succ, hsign, one_mul] using
    typeAGraphAutomorphism_transvectionUnit_of_ne r (Fin.castSucc_lt_succ (i := i)).ne' c

/-- On the diagonal torus, the pinned graph automorphism reverses and inverts the diagonal
entries. -/
@[simp]
theorem typeAGraphAutomorphism_diagGL (r : ℕ) (d : Fin (r + 1) → Aˣ) :
    typeAGraphAutomorphism r A (GeneralLinearGroup.diagonal d) =
      GeneralLinearGroup.diagonal (fun i => (d i.rev)⁻¹) := by
  rw [typeAGraphAutomorphism_apply, inverseTranspose_diagGL,
    typeAGraphConjugator_mul_diagGL_mul_inv]

/-- The pinned graph automorphism inverts the scalar matrices. -/
@[simp]
theorem typeAGraphAutomorphism_scalar (r : ℕ) (u : Aˣ) :
    typeAGraphAutomorphism r A (GeneralLinearGroup.scalar (Fin (r + 1)) u) =
      GeneralLinearGroup.scalar (Fin (r + 1)) u⁻¹ := by
  rw [← diagGL_const, ← diagGL_const, typeAGraphAutomorphism_diagGL]

/-- On `GL_1`, the pinned graph automorphism is the inverse. -/
theorem typeAGraphAutomorphism_zero (g : GL (Fin 1) A) : typeAGraphAutomorphism 0 A g = g⁻¹ := by
  apply Units.ext
  ext i j
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  simp

/-- The pinned type-`A` graph automorphism is natural in the coefficient ring. -/
@[simp]
theorem map_typeAGraphAutomorphism {B : Type*} [CommRing B] (f : A →+* B) (r : ℕ)
    (g : GL (Fin (r + 1)) A) :
    Matrix.GeneralLinearGroup.map f (typeAGraphAutomorphism r A g) =
      typeAGraphAutomorphism r B (Matrix.GeneralLinearGroup.map f g) := by
  rw [typeAGraphAutomorphism_apply, typeAGraphAutomorphism_apply]
  simp only [Matrix.GeneralLinearGroup.map, RingHom.toMonoidHom_eq_coe, map_mul, map_inv,
    RingHom.map_inverseTranspose, map_typeAGraphConjugator]

end TauCeti
