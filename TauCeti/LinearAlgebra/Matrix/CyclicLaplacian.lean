/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.MonoidAlgebra.Circulant
import TauCeti.LinearAlgebra.Matrix.Circulant

/-!
# The cyclic Laplacian

For a natural number `m`, the *cyclic Laplacian* `TauCeti.cyclicLaplacian m R` is the circulant
matrix indexed by `ZMod m` of the element `2 - u - u⁻¹` of the group ring `R[ℤ/m]`, where `u` is
the generator `1` of `ℤ/m`. Its entry in row `i` and column `j` is
`2 δ_{i,j} - δ_{i,j+1} - δ_{i,j-1}`, counted with multiplicity when the two neighbours `j + 1` and
`j - 1` coincide. So it is the Laplacian of the cycle with `m` vertices, where for `m = 2` the
two edges join the same two vertices (the first row is `(2, -2)`) and for `m = 1` the edge is a
loop (the matrix is zero).

Let `C → B` be the cyclic cover of degree `m` of an elliptic curve with two branch points, with
an integral symplectic basis `(a_i, b_i)_{i ∈ ℤ/m}` of its first homology on which the deck
generator acts by `i ↦ i + 1`. The local monodromies at two degenerations of the family are then
the block matrices `[[1, σ L], [0, 1]]` and `[[1, 0], [τ L, 1]]`, for `L` the cyclic Laplacian
and signs `σ, τ`, as in Theorem 4.5 of the OpenAI preprint. This file develops the cyclic
Laplacian as a matrix over an arbitrary ring.

* It acts on a vector by `(L x)_i = 2 x_i - x_{i-1} - x_{i+1}`
  (`TauCeti.cyclicLaplacian_mulVec_apply`), so it kills the constant vectors
  (`TauCeti.cyclicLaplacian_mulVec_const`).
* It is symmetric, and its quadratic form is the sum of the squared differences of adjacent
  coordinates: `∑ i, x_i (L y)_i = ∑ i, (x_i - x_{i+1}) (y_i - y_{i+1})`
  (`TauCeti.dotProduct_cyclicLaplacian_mulVec`).
* It is the matrix of multiplication by `2 - u - u⁻¹` on `R[ℤ/m]` in the basis of group
  elements (`TauCeti.leftMulMatrix_basis_eq_cyclicLaplacian`).
* It multiplies an additive character `ψ` of `ℤ/m`, viewed as a vector, by `2 - ψ 1 - ψ (-1)`
  (`TauCeti.cyclicLaplacian_mulVec_addChar`). This is the value of
  `2 - u - u⁻¹` at `u = ψ 1`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Theorem 4.5.
-/

public section

open Matrix

namespace TauCeti

section Ring

variable (m : ℕ) (R : Type*) [Ring R]

/-- The *cyclic Laplacian*: the circulant matrix indexed by `ZMod m` of `2 - u - u⁻¹`, with
entries `2 δ_{i,j} - δ_{i,j+1} - δ_{i,j-1}` counted with multiplicity. -/
def cyclicLaplacian : Matrix (ZMod m) (ZMod m) R :=
  circulant (Pi.single 0 2 - Pi.single 1 1 - Pi.single (-1) 1)

theorem cyclicLaplacian_def :
    cyclicLaplacian m R = circulant (Pi.single 0 2 - Pi.single 1 1 - Pi.single (-1) 1) :=
  (rfl)

variable {m R}

/-- The entries of the cyclic Laplacian. -/
theorem cyclicLaplacian_apply (i j : ZMod m) :
    cyclicLaplacian m R i j =
      (if i = j then 2 else 0) - (if i = j + 1 then 1 else 0) - if i = j - 1 then 1 else 0 := by
  have h₁ : i - j = 1 ↔ i = j + 1 := sub_eq_iff_eq_add'
  have h₂ : i - j = -1 ↔ i = j - 1 := by rw [sub_eq_iff_eq_add', sub_eq_add_neg]
  simp only [cyclicLaplacian_def, circulant_apply, Pi.sub_apply, Pi.single_apply, sub_eq_zero, h₁,
    h₂]

/-- The cyclic Laplacian is symmetric. -/
theorem isSymm_cyclicLaplacian : (cyclicLaplacian m R).IsSymm := by
  refine circulant_isSymm_iff.2 fun i ↦ ?_
  simp only [Pi.sub_apply, Pi.single_apply, neg_eq_iff_eq_neg, neg_zero, neg_neg]
  exact sub_right_comm (α := R) _ _ _

@[simp]
theorem cyclicLaplacian_transpose : (cyclicLaplacian m R)ᵀ = cyclicLaplacian m R :=
  isSymm_cyclicLaplacian

/-- For `m = 1` the cyclic Laplacian is zero. -/
@[simp]
theorem cyclicLaplacian_one : cyclicLaplacian 1 R = 0 := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim _ _
  simp [cyclicLaplacian_apply, Subsingleton.elim (i + 1) i, Subsingleton.elim (i - 1) i]
  norm_num

variable [NeZero m]

/-- The cyclic Laplacian acts by `(L x)_i = 2 x_i - x_{i-1} - x_{i+1}`. -/
@[simp]
theorem cyclicLaplacian_mulVec_apply (x : ZMod m → R) (i : ZMod m) :
    (cyclicLaplacian m R *ᵥ x) i = 2 * x i - x (i - 1) - x (i + 1) := by
  simp only [mulVec, dotProduct, cyclicLaplacian_apply, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib]
  simp [eq_comm (a := i), ← eq_sub_iff_add_eq, sub_eq_iff_eq_add]

/-- The cyclic Laplacian kills the constant vectors: its rows sum to zero. -/
@[simp]
theorem cyclicLaplacian_mulVec_const (c : R) : cyclicLaplacian m R *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [cyclicLaplacian_mulVec_apply, Pi.zero_apply, two_mul, add_sub_cancel_right, sub_self]

/-- **The quadratic form of the cyclic Laplacian**:
`∑ i, x_i (L y)_i = ∑ i, (x_i - x_{i+1}) (y_i - y_{i+1})`. -/
theorem dotProduct_cyclicLaplacian_mulVec (x y : ZMod m → R) :
    x ⬝ᵥ (cyclicLaplacian m R *ᵥ y) = ∑ i, (x i - x (i + 1)) * (y i - y (i + 1)) := by
  have h₁ : ∑ i, x (i + 1) * y (i + 1) = ∑ i, x i * y i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have h₂ : ∑ i, x (i + 1) * y i = ∑ i, x i * y (i - 1) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ by simp
  simp only [dotProduct, cyclicLaplacian_mulVec_apply, two_mul, mul_sub, mul_add, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂]
  abel

/-- The cyclic Laplacian multiplies an additive character `ψ` of `ℤ/m`, viewed as a vector, by
`2 - ψ 1 - ψ (-1)`. Over a nontrivial ring `ψ` is nonzero, since `ψ 0 = 1`, so it is an
eigenvector. -/
theorem cyclicLaplacian_mulVec_addChar (ψ : AddChar (ZMod m) R) :
    cyclicLaplacian m R *ᵥ ⇑ψ = (2 - ψ 1 - ψ (-1)) • ⇑ψ := by
  rw [cyclicLaplacian_def, circulant_mulVec_addChar]
  congr 1
  simp only [Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_zero, AddChar.map_zero_eq_one, mul_one,
    one_mul, neg_neg]
  exact sub_right_comm _ _ _

end Ring

section CommRing

variable {m : ℕ} [NeZero m] {R : Type*} [CommRing R]

/-- The cyclic Laplacian is the matrix of multiplication by `2 - u - u⁻¹` on the group ring
`R[ℤ/m]`, in its basis of group elements, where `u` is the generator `1` of `ℤ/m`. -/
theorem leftMulMatrix_basis_eq_cyclicLaplacian :
    Algebra.leftMulMatrix (AddMonoidAlgebra.basis (ZMod m) R)
        (2 - AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single (-1) 1) =
      cyclicLaplacian m R := by
  rw [AddMonoidAlgebra.leftMulMatrix_basis_eq_circulant, cyclicLaplacian_def]
  congr 1
  ext i
  simp [AddMonoidAlgebra.coeff_ofNat, Finsupp.single_apply, Pi.single_apply, eq_comm]

end CommRing

end TauCeti
