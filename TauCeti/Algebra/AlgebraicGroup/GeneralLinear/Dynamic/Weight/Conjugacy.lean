/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Conjugacy
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Cocharacters of `GL_n` over a field are conjugate to weight cocharacters

Let `k` be a field. Each cocharacter of `GL_n` over `k` is conjugate, by a rational point, to a
weight cocharacter `t ↦ diag(t ^ w 0, …, t ^ w (n - 1))`. Over every commutative ring, this file
also gives the matrix description of the dynamic parabolic and Levi subgroups of a conjugate of a
weight cocharacter, so over a field it describes these subgroups for each cocharacter, and it shows
that conjugation by permutation matrices permutes the weights.

## Main results

* `BialgHom.exists_eq_conjCocharacter_weightCocharacter`: each cocharacter of `GL_n` over a field is
  conjugate to a weight cocharacter.
* `TauCeti.GeneralLinear.conjCocharacter_weightCocharacter_permutationGL`: conjugation by a
  permutation matrix permutes the weights.
* `TauCeti.GeneralLinear.Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff` and
  `TauCeti.GeneralLinear.Dynamic.mem_levi_conjCocharacter_weightCocharacter_iff`: the matrices in
  `P(gλg⁻¹)` and in `Z(gλg⁻¹)` for a weight cocharacter `λ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u v

section Field

variable {k : Type u} [Field k] {n : ℕ}

/-- **Each cocharacter of `GL_n` over a field is conjugate to a weight cocharacter**
`t ↦ diag(t ^ w 0, …, t ^ w (n - 1))`, by a rational point. -/
theorem _root_.BialgHom.exists_eq_conjCocharacter_weightCocharacter
    (l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k) :
    ∃ (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) (w : Fin n → ℤ),
      l = (weightCocharacter (R := k) w).conjCocharacter g := by
  obtain ⟨P, t, h⟩ :=
    exists_mul_map_eq_map_mul_diagGL ((Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toCoalgEquiv).2
        (TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top k (Multiplicative ℤ))) l
  rw [← genericPoint_self] at h
  -- At `T = 1` the cocharacter has the value `1`, so the diagonal entries `t j` are powers of `T`.
  have ht (j : Fin n) : laurentEval (R := k) (1 : kˣ) (t j : LaurentPolynomial k) = 1 := by
    have h1 := congrArg (Matrix.GeneralLinearGroup.map
      (((laurentEval (R := k) (1 : kˣ)).restrictScalars k : LaurentPolynomial k →ₐ[k] k) :
        LaurentPolynomial k →+* k)) h
    simp only [map_mul, ← pointsMulEquiv_mapValue, mapValue_laurentEval_genericPoint, map_one,
      one_mul, left_eq_mul] at h1
    simpa using congrArg (fun M : GL (Fin n) k ↦ (M : Matrix (Fin n) (Fin n) k) j j) h1
  choose w hw using fun j ↦ LaurentPolynomial.exists_eq_genericUnit_zpow (ht j)
  have ht' : weightDiagonalUnits w (LaurentPolynomial.genericUnit k) = t :=
    funext fun j ↦ by rw [weightDiagonalUnits_apply, hw j]
  refine ⟨(pointsMulEquiv (R := k) (A := k) n).symm P, w, genericPoint_injective ?_⟩
  apply (pointsMulEquiv (R := k) (A := LaurentPolynomial k) n).injective
  simp only [genericPoint_conjCocharacter, map_mul, map_inv, pointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply, genericPoint_eq_pointsHom (weightCocharacter w),
    pointsMulEquiv_pointsHom_weightCocharacter, ht', eq_mul_inv_iff_mul_eq]
  exact h

end Field

/-- **Permutation matrices permute the weights of a weight cocharacter.** The conjugate of
`t ↦ diag(t ^ w i)` by the permutation matrix of `σ` is `t ↦ diag(t ^ w (σ⁻¹ i))`. -/
@[simp]
theorem conjCocharacter_weightCocharacter_permutationGL {R : Type u} [CommRing R] {n : ℕ}
    (w : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    (weightCocharacter (R := R) w).conjCocharacter
      (generalLinearToPoint n (permutationGL σ)) =
        weightCocharacter (w ∘ ⇑σ⁻¹) := by
  rw [← pointsMulEquiv_symm_apply]
  apply genericPoint_injective
  apply (pointsMulEquiv (R := R) (A := LaurentPolynomial R) n).injective
  rw [genericPoint_conjCocharacter]
  simp only [map_mul, map_inv, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
    genericPoint_eq_pointsHom, pointsMulEquiv_pointsHom_weightCocharacter]
  rw [map_permutationGL, permutationGL_mul_diagGL_mul_inv]
  exact congrArg _ (funext fun i ↦ by simp only [weightDiagonalUnits_apply, Function.comp_apply])

namespace Dynamic

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

/-- For the weight cocharacter `λ` of `w`, the point `x` lies in `P(gλg⁻¹)` exactly when the matrix
of `g⁻¹xg` is block triangular: its entry at `(i, j)` vanishes whenever `w i < w j`. -/
@[simp] theorem mem_parabolic_conjCocharacter_weightCocharacter_iff (w : Fin n → ℤ)
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R))
    (x : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    x ∈ parabolic A ((weightCocharacter (R := R) w).conjCocharacter g) ↔
      ((Matrix.GeneralLinearGroup.map (algebraMap R A) (pointsMulEquiv n g))⁻¹ *
        pointsMulEquiv n x * Matrix.GeneralLinearGroup.map (algebraMap R A)
          (pointsMulEquiv n g)).val.BlockTriangular (OrderDual.toDual ∘ w) := by
  rw [mem_parabolic_conjCocharacter_iff, mem_parabolic_weightCocharacter_iff, map_mul, map_mul,
    map_inv, pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]

/-- For the weight cocharacter `λ` of `w`, the point `x` lies in `Z(gλg⁻¹)` exactly when the matrix
of `g⁻¹xg` is block diagonal: its entry at `(i, j)` vanishes whenever `w i ≠ w j`. -/
@[simp] theorem mem_levi_conjCocharacter_weightCocharacter_iff (w : Fin n → ℤ)
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R))
    (x : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    x ∈ levi A ((weightCocharacter (R := R) w).conjCocharacter g) ↔
      ∀ i j, w i ≠ w j →
        ((Matrix.GeneralLinearGroup.map (algebraMap R A) (pointsMulEquiv n g))⁻¹ *
          pointsMulEquiv n x * Matrix.GeneralLinearGroup.map (algebraMap R A)
            (pointsMulEquiv n g)).val i j = 0 := by
  rw [mem_levi_conjCocharacter_iff, mem_levi_weightCocharacter_iff, map_mul, map_mul, map_inv,
    pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]

section BasisCoordinates

open Matrix.GeneralLinearGroup

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Membership in the conjugate weight parabolic is vanishing of the lower-weight coordinates. -/
theorem mem_parabolic_conjCocharacter_weightCocharacter_iff_repr (w : Fin n → ℤ)
    (P A : GL (Fin n) k) :
    (pointsMulEquiv n).symm A ∈
        parabolic k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) ↔
      ∀ i j, w i < w j →
        (P • Pi.basisFun k (Fin n)).repr (A.val.mulVec ((P • Pi.basisFun k (Fin n)) j)) i = 0 := by
  simp only [Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff,
    smul_basisFun_repr_mulVec, Units.val_mul,
    MulEquiv.apply_symm_apply, Algebra.algebraMap_self, Matrix.GeneralLinearGroup.map_id,
    MonoidHom.id_apply, Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual]

/-- Membership in the conjugate weight Levi is vanishing of unequal-weight coordinates. -/
theorem mem_levi_conjCocharacter_weightCocharacter_iff_repr (w : Fin n → ℤ)
    (P A : GL (Fin n) k) :
    (pointsMulEquiv n).symm A ∈
        levi k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) ↔
      ∀ i j, w i ≠ w j →
        (P • Pi.basisFun k (Fin n)).repr (A.val.mulVec ((P • Pi.basisFun k (Fin n)) j)) i = 0 := by
  simp only [Dynamic.mem_levi_conjCocharacter_weightCocharacter_iff,
    smul_basisFun_repr_mulVec, Units.val_mul,
    MulEquiv.apply_symm_apply, Algebra.algebraMap_self, Matrix.GeneralLinearGroup.map_id,
    MonoidHom.id_apply]

end BasisCoordinates

end Dynamic

end TauCeti.GeneralLinear
