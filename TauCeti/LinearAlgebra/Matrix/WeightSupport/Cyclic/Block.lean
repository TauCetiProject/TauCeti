/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Submodule
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Cyclic families of square matrices as one graded matrix

A family of square matrices `C_i`, `i ∈ Fin r`, with the same index type `m`, regarded as linear
maps `V_{i+1} → V_i` between free modules with basis `m`, with the indices read cyclically, is one
square matrix on `⨁ i, V_i`. It has weight one (`Matrix.weightSubmodule`) for the degree with
values in `ℤ/r` for which `V_i` has degree `-i`.

## Main definitions

* `Matrix.cyclicBlockDegree`: the degree on the coordinates of `⨁ i, V_i`.
* `Matrix.cyclicBlockMatrix`: the matrix with the blocks `C_i`.

## Main results

* `Matrix.cyclicBlockDegree_sub_eq_one_iff`: the degrees of two coordinates differ by one exactly
  when their summands are cyclic successors.
* `Matrix.card_cyclicBlockDegree_eq`: every element of `ℤ/r` is the degree of as many
  coordinates as `m` has elements.
* `Matrix.mulVec_apply_of_mem_weightSubmodule_cyclicBlockDegree`: a matrix of weight one for this
  degree acts through its blocks `V_{i+1} → V_i`.
* `Matrix.cyclicBlockMatrix_mem_weightSubmodule`,
  `Matrix.cyclicBlockMatrix_eq_of_mem_weightSubmodule`: the matrix with the blocks `C_i` has weight
  one, and every matrix of weight one is the matrix with its own blocks.
* `Matrix.cyclicBlockMatrix_pow_mulVec_apply`: the powers of the matrix with the blocks `C_i` act
  through the composites of consecutive blocks.
* `Matrix.cyclicBlockMatrix_pow_eq_smul_one_iff`: its `r`th power is the scalar `c` exactly when
  every composite of the blocks once around the cycle is `c`; for `r ≥ 1` blocks of size one, this
  says that their product is `c` (`Matrix.cyclicBlockMatrix_pow_eq_smul_one_iff_prod_eq`).
-/

public section

namespace Matrix

variable {r : ℕ} {m A : Type*}

/-- The degree on the coordinates of `⨁ i, A^m`: the `i`th summand has degree `-i`, so that a
transition from the `(i + 1)`st to the `i`th summand has degree one. -/
def cyclicBlockDegree (r : ℕ) (m : Type*) (p : Fin r × m) : ZMod r := -((p.1 : ℕ) : ZMod r)

/-- The coordinates of the `i`th summand have degree `-i`. -/
@[simp]
theorem cyclicBlockDegree_apply (p : Fin r × m) :
    cyclicBlockDegree r m p = -((p.1 : ℕ) : ZMod r) := by
  rw [cyclicBlockDegree]

/-- The degree of a coordinate of the `i`th summand is one more than the degree of a coordinate of
the `j`th summand if and only if `j` is the cyclic successor of `i`. -/
theorem cyclicBlockDegree_sub_eq_one_iff {p p' : Fin r × m} :
    cyclicBlockDegree r m p - cyclicBlockDegree r m p' = 1 ↔ p'.1 = finRotate r p.1 := by
  rw [← ZMod.natCast_fin_val_injective.eq_iff, ZMod.natCast_finRotate, cyclicBlockDegree_apply,
    cyclicBlockDegree_apply, neg_sub_neg, sub_eq_iff_eq_add']

/-- Every element of `ℤ/r`, `r ≥ 1`, is the degree of as many coordinates of `⨁ i, A^m` as `m`
has elements. -/
theorem card_cyclicBlockDegree_eq [NeZero r] [Fintype m] (i : ZMod r) :
    Fintype.card {p : Fin r × m // cyclicBlockDegree r m p = i} = Fintype.card m := by
  simp only [cyclicBlockDegree_apply, neg_eq_iff_eq_neg]
  rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun s : Fin r ↦ ((s : ℕ) : ZMod r) = -i)), Fintype.card_prod,
    ZMod.card_subtype_natCast_fin_val_eq, one_mul]

/-- For a matrix `T` of degree one, the `i`th component of `T v` is the product of the block of `T`
from the `(i + 1)`st to the `i`th summand with the `(i + 1)`st component of `v`. -/
theorem mulVec_apply_of_mem_weightSubmodule_cyclicBlockDegree [Semiring A] [Fintype m]
    {T : Matrix (Fin r × m) (Fin r × m) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r m) 1) (v : Fin r × m → A) (i : Fin r)
    (x : m) : (T *ᵥ v) (i, x) =
      ((of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ fun y ↦ v (finRotate r i, y)) x := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (finRotate r i)]
  · simp only [mulVec, dotProduct, of_apply]
  · refine fun j _ hj ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [mem_weightSubmodule.1 hT _ _ fun hd ↦ hj (cyclicBlockDegree_sub_eq_one_iff.1 hd), zero_mul]
  · simp

/-- The matrix of degree one with the blocks `C i` from the `(i + 1)`st to the `i`th summand. -/
def cyclicBlockMatrix [Zero A] (C : Fin r → Matrix m m A) :
    Matrix (Fin r × m) (Fin r × m) A :=
  of fun p p' ↦ if p'.1 = finRotate r p.1 then C p.1 p.2 p'.2 else 0

/-- The entries of `cyclicBlockMatrix C` from the `(i + 1)`st to the `i`th summand are those of
`C i`, and all others vanish. -/
@[simp]
theorem cyclicBlockMatrix_apply [Zero A] (C : Fin r → Matrix m m A)
    (p p' : Fin r × m) :
    cyclicBlockMatrix C p p' = if p'.1 = finRotate r p.1 then C p.1 p.2 p'.2 else 0 := by
  rw [cyclicBlockMatrix, of_apply]

/-- The matrix with the blocks `C i` has degree one. -/
theorem cyclicBlockMatrix_mem_weightSubmodule [Semiring A]
    (C : Fin r → Matrix m m A) :
    cyclicBlockMatrix C ∈ weightSubmodule A (cyclicBlockDegree r m) 1 :=
  mem_weightSubmodule.2 fun p p' hpp ↦ by
    rw [cyclicBlockMatrix_apply, ite_eq_right fun hp ↦ hpp (cyclicBlockDegree_sub_eq_one_iff.2 hp)]

/-- The block of `cyclicBlockMatrix C` from the `(i + 1)`st to the `i`th summand is `C i`. -/
theorem cyclicBlockMatrix_block [Zero A] (C : Fin r → Matrix m m A) (i : Fin r) :
    (of fun x y ↦ cyclicBlockMatrix C (i, x) (finRotate r i, y)) = C i := by
  ext x y
  simp only [cyclicBlockMatrix_apply, of_apply, ite_true]

/-- A matrix of degree one is the matrix with its own blocks. -/
theorem cyclicBlockMatrix_eq_of_mem_weightSubmodule [Semiring A]
    {T : Matrix (Fin r × m) (Fin r × m) A} (hT : T ∈ weightSubmodule A (cyclicBlockDegree r m) 1) :
    cyclicBlockMatrix (fun i ↦ of fun x y ↦ T (i, x) (finRotate r i, y)) = T := by
  ext p p'
  rw [cyclicBlockMatrix_apply, of_apply]
  split_ifs with hj
  · rw [← hj]
  · exact (mem_weightSubmodule.1 hT _ _ fun hd ↦ hj (cyclicBlockDegree_sub_eq_one_iff.1 hd)).symm

/-! ### Powers of the matrix with given blocks -/

/-- Applying a map that preserves zero to the entries of the matrix with the blocks `C i` applies
it to the blocks. -/
theorem cyclicBlockMatrix_map [Zero A] {B : Type*} [Zero B] (C : Fin r → Matrix m m A) (f : A → B)
    (hf : f 0 = 0) : (cyclicBlockMatrix C).map f = cyclicBlockMatrix fun i ↦ (C i).map f := by
  ext p p'
  simp only [map_apply, cyclicBlockMatrix_apply, apply_ite f, hf]

/-- The `i`th component of the `n`th power of the matrix with the blocks `C`, applied to a vector
`v`, is the product `C_i C_{i+1} ⋯ C_{i+n-1}`, with the indices read cyclically, applied to the
`(i + n)`th component of `v`. -/
theorem cyclicBlockMatrix_pow_mulVec_apply [Semiring A] [Fintype m] [DecidableEq m]
    (C : Fin r → Matrix m m A) (n : ℕ) (v : Fin r × m → A) (i : Fin r) (x : m) :
    (cyclicBlockMatrix C ^ n *ᵥ v) (i, x) =
      (((List.range n).map fun k ↦ C ((finRotate r)^[k] i)).prod *ᵥ
        fun y ↦ v ((finRotate r)^[n] i, y)) x := by
  induction n generalizing i x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, mulVec_apply_of_mem_weightSubmodule_cyclicBlockDegree
      (cyclicBlockMatrix_mem_weightSubmodule C), cyclicBlockMatrix_block, funext (ih _),
      mulVec_mulVec, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Function.comp_def]

/-- The `r`th power of the matrix with the blocks `C` is the scalar `c` if and only if every
composite `C_i C_{i+1} ⋯ C_{i+r-1}` of the blocks once around the cycle is `c`. -/
theorem cyclicBlockMatrix_pow_eq_smul_one_iff [Semiring A] [Fintype m] [DecidableEq m]
    {C : Fin r → Matrix m m A} {c : A} :
    cyclicBlockMatrix C ^ r = c • 1 ↔
      ∀ i, ((List.range r).map fun k ↦ C ((finRotate r)^[k] i)).prod = c • 1 := by
  have key (v : Fin r × m → A) (i : Fin r) (x : m) : (cyclicBlockMatrix C ^ r *ᵥ v) (i, x) =
      (((List.range r).map fun k ↦ C ((finRotate r)^[k] i)).prod *ᵥ fun y ↦ v (i, y)) x := by
    rw [cyclicBlockMatrix_pow_mulVec_apply, ← Equiv.Perm.coe_pow, Fin.finRotate_pow_self,
      Equiv.Perm.one_apply]
  refine ⟨fun h i ↦ mulVec_injective <| funext fun w ↦ funext fun x ↦ ?_,
    fun h ↦ mulVec_injective <| funext fun v ↦ funext fun ⟨i, x⟩ ↦ ?_⟩
  · have := key (fun p ↦ w p.2) i x
    rw [h, smul_mulVec, one_mulVec] at this
    rw [← this, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.smul_apply]
  · rw [key, h, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.smul_apply]

/-- If the `r`th power of the matrix with the blocks `C` is the scalar `c`, then after applying a
ring homomorphism `f` to the blocks it is the scalar `f c`. -/
theorem cyclicBlockMatrix_map_pow_eq_smul_one [Semiring A] [Fintype m] [DecidableEq m] {B : Type*}
    [Semiring B] {C : Fin r → Matrix m m A} {c : A} (h : cyclicBlockMatrix C ^ r = c • 1)
    (f : A →+* B) : (cyclicBlockMatrix fun i ↦ (C i).map f) ^ r = f c • 1 := by
  rw [← cyclicBlockMatrix_map C f (map_zero f), ← RingHom.mapMatrix_apply, ← map_pow, h]
  ext p p'
  simp [Matrix.one_apply, apply_ite f]

/-- For two blocks, the square of the matrix with the blocks `C` is the scalar `c` if and only if
the blocks compose to `c` in both orders. -/
theorem cyclicBlockMatrix_pow_two_eq_smul_one_iff [Semiring A] [Fintype m] [DecidableEq m]
    {C : Fin 2 → Matrix m m A} {c : A} :
    cyclicBlockMatrix C ^ 2 = c • 1 ↔ C 0 * C 1 = c • 1 ∧ C 1 * C 0 = c • 1 := by
  rw [cyclicBlockMatrix_pow_eq_smul_one_iff, Fin.forall_fin_two]
  simp [List.range_succ]

/-- For `r ≥ 1` blocks of size one, the `r`th power of the matrix with the blocks `C` is the scalar
`c` if and only if the product of the entries of the blocks is `c`. -/
theorem cyclicBlockMatrix_pow_eq_smul_one_iff_prod_eq [NeZero r] [CommSemiring A] [Fintype m]
    [DecidableEq m] [Unique m] {C : Fin r → Matrix m m A} {c : A} :
    cyclicBlockMatrix C ^ r = c • 1 ↔ ∏ i, C i default default = c := by
  have key (i : Fin r) : ((List.range r).map fun k ↦ C ((finRotate r)^[k] i)).prod
      default default = ∏ i, C i default default := by
    have h (l : List (Matrix m m A)) : l.prod default default =
        (l.map fun M ↦ M default default).prod := by
      obtain rfl : Unique.fintype = ‹Fintype m› := Subsingleton.elim _ _
      rw [← uniqueRingEquiv_apply l.prod, map_list_prod, funext uniqueRingEquiv_apply]
    rw [h, List.map_map, ← Equiv.prod_comp (finCycle i), ← List.prod_ofFn, List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun k _ ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, finCycle_apply, add_comm, ← finCycle_apply,
      finCycle_eq_finRotate_iterate]
  rw [cyclicBlockMatrix_pow_eq_smul_one_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · simpa [key] using congr_fun₂ (h 0) default default
  · ext x y
    rw [Unique.eq_default x, Unique.eq_default y, key, h]
    simp

end Matrix
