/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Elements of the general linear group acting on vectors

Let `H` be a subgroup of `GL n R`. The matrix of a product `g * h` in `H` acts on a column vector
by `h` and then by `g` (`Matrix.GeneralLinearGroup.coe_subgroup_mul_mulVec`). Proofs that follow
vectors through products of elements of `H` use this instead of pushing the product through the
coercions `H → GL n R → Matrix n n R` by hand.

The linear automorphism `Matrix.GeneralLinearGroup.toLin g` of `n → R` acts on a vector as
multiplication by the matrix `g` (`Matrix.GeneralLinearGroup.toLin_smul_eq_mulVec`), and so does its
linear equivalence (`Matrix.GeneralLinearGroup.toLinearEquiv_toLin_apply`).

An element of `GL n R` sends nonzero row vectors to nonzero row vectors
(`Matrix.GeneralLinearGroup.vecMul_ne_zero`). Hence, for an `R`-algebra `A`, it sends an
`R`-linearly independent family `v : n → A` to an `R`-linearly independent family `g *ᵥ v`
(`Matrix.GeneralLinearGroup.linearIndependent_map_mulVec`): the entries of `g` act on `v` through
`algebraMap R A`.

For `A ∈ GL₂(R)`, the coordinates of `A • v` are `A i 0 * v 0 + A i 1 * v 1`
(`Matrix.GeneralLinearGroup.smul_fin_two_apply`).
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [Semiring R]

/-- For a subgroup `H` of `GL n R`, the matrix of a product `g * h` in `H` acts on a vector by `h`
and then by `g`. This is `Matrix.mulVec_mulVec` read backwards, for elements of `H`. It is not a
simp lemma: `simp` pushes the coercions through the product instead. -/
theorem coe_subgroup_mul_mulVec {H : Subgroup (GL n R)} (g h : H) (v : n → R) :
    (((g * h : H) : GL n R) : Matrix n n R) *ᵥ v =
      ((g : GL n R) : Matrix n n R) *ᵥ (((h : GL n R) : Matrix n n R) *ᵥ v) := by
  rw [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec]

/-- The action of the linear automorphism `toLin g` on a vector is multiplication by the matrix
`g`. -/
@[simp]
theorem toLin_smul_eq_mulVec {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R] (g : GL n R)
    (v : n → R) : toLin g • v = (g : Matrix n n R) *ᵥ v := by
  rw [Units.smul_def, Module.End.smul_def, toLin_apply, mulVecLin_apply]

/-- The linear equivalence of an invertible matrix `g` is `z ↦ g *ᵥ z`. -/
@[simp]
theorem toLinearEquiv_toLin_apply {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (g : GL n R) (z : n → R) :
    (toLin g).toLinearEquiv z = g.val *ᵥ z := by
  rw [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, toLin_apply, mulVecLin_apply]

/-- An element of the general linear group sends nonzero row vectors to nonzero row vectors,
since multiplication by an invertible matrix is injective
(`Matrix.vecMul_injective_of_isUnit`). -/
theorem vecMul_ne_zero (g : GL n R) {v : n → R} (hv : v ≠ 0) : v ᵥ* (g : Matrix n n R) ≠ 0 := by
  simpa only [zero_vecMul] using (vecMul_injective_of_isUnit g.isUnit).ne hv

/-- **An invertible matrix preserves linear independence.** If `v : n → A` is linearly independent
over `R` and `g ∈ GL n R`, then so is the family `g *ᵥ v`, whose members are the `R`-linear
combinations `∑ j, g i j • v j`. A relation `∑ i, c i • (g *ᵥ v) i = 0` is the relation
`∑ j, (c ᵥ* g) j • v j = 0`, and `c ᵥ* g = 0` forces `c = 0`. -/
theorem linearIndependent_map_mulVec {n R A : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [CommRing A] [Algebra R A] (g : GL n R) {v : n → A} (hv : LinearIndependent R v) :
    LinearIndependent R ((g : Matrix n n R).map (algebraMap R A) *ᵥ v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  have hsum : ∑ j, (c ᵥ* (g : Matrix n n R)) j • v j =
      ∑ i, c i • ((g : Matrix n n R).map (algebraMap R A) *ᵥ v) i := by
    simp only [vecMul, mulVec, dotProduct, Matrix.map_apply, Finset.sum_smul, Finset.smul_sum,
      ← Algebra.smul_def, smul_smul]
    exact Finset.sum_comm
  have hc' : c ᵥ* (g : Matrix n n R) = 0 := funext (hv _ (hsum.trans hc))
  by_contra hne
  exact vecMul_ne_zero g (fun h ↦ hne fun i ↦ congrFun h i) hc'

/-- The coordinates of `A • v`, for `A ∈ GL₂(R)` and a vector `v ∈ R²`. This is the `GL₂` version
of `Matrix.SpecialLinearGroup.smul_fin_two_apply`. -/
theorem smul_fin_two_apply {S : Type*} [Semiring S] (A : GL (Fin 2) S) (v : Fin 2 → S) (i : Fin 2) :
    (A • v) i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [Units.smul_def, smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_two]

end Matrix.GeneralLinearGroup
