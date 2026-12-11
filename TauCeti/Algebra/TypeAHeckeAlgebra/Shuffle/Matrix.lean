/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination

/-!
# Fixed-coordinate matrices of the shuffle module

Let the rest generators `g_j = s T_j` of a module `U` over the Hecke algebra on `l` strands be
given by matrices `G j` in a basis indexed by `ι`. The shuffle module `Sh_k(U)` then has the
product basis indexed by `ShuffleMask k l × ι`, and the generator `g_i = s T_i` of the Hecke
algebra on `k + l` strands has the explicit matrix
`TauCeti.TypeAHeckeAlgebra.shuffleMatrix k s G i`: the scalar `s ^ 2` on two selected
positions, the symmetric block `[[s ^ 2 - 1, -s], [-s, 0]]` on a mixed pair of masks, and
`G j` on two rest positions.

These matrices are defined for every scalar `s`, with no inverse of `s` and no division by
`s ^ 2 - 1`. They are therefore continuous in `s` whenever the rest matrices are, symmetric when
the rest matrices are, and commute with `1 ⊗ P` for every matrix `P` commuting with the rest
matrices. At a unit `s = q` they are the matrices of `q • shuffleRep k ρ (T q i)` in the product
basis `TauCeti.TypeAHeckeAlgebra.shuffleBasis`.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.shuffleBasis`: the product basis of `ShuffleMask k l → U`.
* `TauCeti.TypeAHeckeAlgebra.shuffleMatrix`: the explicit generator matrices.

## Main results

* `TauCeti.TypeAHeckeAlgebra.shuffleMatrix_eq_toMatrix`: at a unit parameter, the explicit
  matrix is the matrix of the shuffle action of `g_i`.
* `TauCeti.TypeAHeckeAlgebra.transpose_shuffleMatrix`: symmetric rest matrices give symmetric
  shuffle matrices.
* `TauCeti.TypeAHeckeAlgebra.commute_shuffleMatrix_one_kronecker`: an operator on the rest
  coordinates commuting with the rest generators, extended by the identity on masks, commutes
  with every shuffle generator.
* `TauCeti.TypeAHeckeAlgebra.continuous_shuffleMatrix`: continuity in the parameter.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, for induction from parabolic subalgebras.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R] {k l : ℕ} {ι : Type*}

section Basis

variable {U : Type*} [AddCommGroup U] [Module R U]

variable (k l) in
/-- The product basis of the shuffle carrier `ShuffleMask k l → U`: the vector `b u` placed at
the mask `S`. -/
noncomputable def shuffleBasis (b : Module.Basis ι R U) :
    Module.Basis (ShuffleMask k l × ι) R (ShuffleMask k l → U) :=
  (Pi.basis fun _ : ShuffleMask k l => b).reindex (Equiv.sigmaEquivProd _ _)

/-- The basis vector of `shuffleBasis` at `(S, u)` is `b u` placed at the mask `S`. -/
@[simp]
theorem shuffleBasis_apply (b : Module.Basis ι R U) (x : ShuffleMask k l × ι) :
    shuffleBasis k l b x = Pi.single x.1 (b x.2) := by
  classical
  rcases x with ⟨S, u⟩
  ext S' : 1
  simp only [shuffleBasis, Module.Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply,
    Pi.basis_apply]

/-- The `(S, u)` coordinate of a shuffle vector is the `u` coordinate of its value at `S`. -/
@[simp]
theorem shuffleBasis_repr_apply (b : Module.Basis ι R U) (f : ShuffleMask k l → U)
    (x : ShuffleMask k l × ι) :
    (shuffleBasis k l b).repr f x = b.repr (f x.1) x.2 := by
  rcases x with ⟨S, u⟩
  simp [shuffleBasis, Pi.basis_repr]

end Basis

section Matrix

variable [DecidableEq ι]

variable (k) in
/-- The fixed-coordinate matrix of `g_i = s T_i` on the shuffle carrier, from the matrices `G j`
of the rest generators `g_j`. Two selected positions give `s ^ 2`, a mixed pair of masks the
block `[[s ^ 2 - 1, -s], [-s, 0]]`, and two rest positions the rest matrix at the index of the
first position among the rest positions. -/
def shuffleMatrix (s : R) (G : Fin (l - 1) → Matrix ι ι R) (i : Fin (k + l - 1)) :
    Matrix (ShuffleMask k l × ι) (ShuffleMask k l × ι) R :=
  Matrix.of fun x y =>
    if ha : BraidGroup.strand i ∈ x.1.val then
      if BraidGroup.strandSucc i ∈ x.1.val then (if y = x then s ^ 2 else 0)
      else (if y = x then s ^ 2 - 1 else 0) -
        (if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0)
    else if hb : BraidGroup.strandSucc i ∈ x.1.val then
      -(if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0)
    else if y.1 = x.1 then
      G ⟨x.1.restIndex (BraidGroup.strand i),
        ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb⟩ x.2 y.2
    else 0

/-- The entries of a shuffle matrix. -/
theorem shuffleMatrix_apply (s : R) (G : Fin (l - 1) → Matrix ι ι R) (i : Fin (k + l - 1))
    (x y : ShuffleMask k l × ι) :
    shuffleMatrix k s G i x y =
      if ha : BraidGroup.strand i ∈ x.1.val then
        if BraidGroup.strandSucc i ∈ x.1.val then (if y = x then s ^ 2 else 0)
        else (if y = x then s ^ 2 - 1 else 0) -
          (if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0)
      else if hb : BraidGroup.strandSucc i ∈ x.1.val then
        -(if y = (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2) then s else 0)
      else if y.1 = x.1 then
        G ⟨x.1.restIndex (BraidGroup.strand i),
          ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb⟩ x.2 y.2
      else 0 :=
  (rfl)

private theorem swap_eq_iff {a b : Fin (k + l)} {S S' : ShuffleMask k l} :
    S' = S.swap a b ↔ S = S'.swap a b := by
  constructor <;> rintro rfl <;> simp [ShuffleMask.swap_swap]

/-- Symmetric rest matrices give symmetric shuffle matrices. -/
theorem transpose_shuffleMatrix (s : R) {G : Fin (l - 1) → Matrix ι ι R}
    (hG : ∀ j, (G j)ᵀ = G j) (i : Fin (k + l - 1)) :
    (shuffleMatrix k s G i)ᵀ = shuffleMatrix k s G i := by
  ext x y : 1
  by_cases hxy : y = x
  · subst hxy; rfl
  rcases x with ⟨S, u⟩
  rcases y with ⟨S', v⟩
  have hyx : (S, u) ≠ (S', v) := Ne.symm hxy
  simp only [transpose_apply, shuffleMatrix_apply, hxy, hyx, ↓reduceIte]
  by_cases hS : S' = S
  · subst hS
    have huv : v ≠ u := fun h => hxy (by rw [h])
    simp only [Prod.mk.injEq, huv, Ne.symm huv, and_false, ↓reduceIte]
    split_ifs
    all_goals first
      | rfl
      | exact congrFun (congrFun (hG _) _) _
  by_cases hw : S' = S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)
  · subst hw
    have hne : S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) ≠ S := hS
    by_cases ha : BraidGroup.strand i ∈ S.val <;> by_cases hb : BraidGroup.strandSucc i ∈ S.val
    · exact absurd (ShuffleMask.swap_eq_self (by simp [ha, hb])) hne
    · simp [ha, hb, ShuffleMask.mem_swap, ShuffleMask.swap_swap, eq_comm (a := u)]
    · simp [ha, hb, ShuffleMask.mem_swap, ShuffleMask.swap_swap, eq_comm (a := u)]
    · exact absurd (ShuffleMask.swap_eq_self (by simp [ha, hb])) hne
  · have hw' : S ≠ S'.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) :=
      fun h => hw (swap_eq_iff.mpr h)
    simp [hS, Ne.symm hS, hw, hw']

variable [Fintype ι]

/-- The shuffle matrix acts on a coordinate vector as the shuffle generator `g_i` acts on a
function on masks: by `s ^ 2` on two selected positions, by the mixed block on a selected and a
rest position, and by the rest matrix on two rest positions. -/
theorem shuffleMatrix_mulVec_apply (s : R) (G : Fin (l - 1) → Matrix ι ι R)
    (i : Fin (k + l - 1)) (f : ShuffleMask k l × ι → R) (x : ShuffleMask k l × ι) :
    (shuffleMatrix k s G i *ᵥ f) x =
      if ha : BraidGroup.strand i ∈ x.1.val then
        if BraidGroup.strandSucc i ∈ x.1.val then s ^ 2 * f x
        else (s ^ 2 - 1) * f x -
          s * f (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2)
      else if hb : BraidGroup.strandSucc i ∈ x.1.val then
        -(s * f (x.1.swap (BraidGroup.strand i) (BraidGroup.strandSucc i), x.2))
      else
        (G ⟨x.1.restIndex (BraidGroup.strand i),
          ShuffleMask.restIndex_lt_sub_one (by simp [Fin.lt_def]) ha hb⟩ *ᵥ
            fun v => f (x.1, v)) x.2 := by
  classical
  simp only [mulVec, dotProduct, shuffleMatrix_apply]
  split_ifs <;>
    simp [ite_mul, sub_mul, neg_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]

omit [DecidableEq ι] in
/-- The operator `1 ⊗ P` acts on the rest coordinates of each mask separately. -/
theorem one_kronecker_mulVec_apply (P : Matrix ι ι R)
    (f : ShuffleMask k l × ι → R) (x : ShuffleMask k l × ι) :
    ((1 : Matrix (ShuffleMask k l) (ShuffleMask k l) R) ⊗ₖ P *ᵥ f) x =
      (P *ᵥ fun v => f (x.1, v)) x.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.1 (fun S _ hS => by simp [one_apply_ne' hS]) (by simp)]
  simp

/-- An operator on the rest coordinates that commutes with every rest generator commutes, after
extension by the identity on masks, with every shuffle generator. -/
theorem commute_shuffleMatrix_one_kronecker (s : R)
    {G : Fin (l - 1) → Matrix ι ι R} {P : Matrix ι ι R} (hP : ∀ j, Commute P (G j))
    (i : Fin (k + l - 1)) :
    Commute (shuffleMatrix k s G i) ((1 : Matrix (ShuffleMask k l) (ShuffleMask k l) R) ⊗ₖ P) := by
  rw [Commute, SemiconjBy, ext_iff_mulVec]
  intro f
  ext x
  simp only [← mulVec_mulVec, shuffleMatrix_mulVec_apply, one_kronecker_mulVec_apply]
  split_ifs
  · simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  · simp [mulVec, dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_left_comm]
  · simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  · rw [mulVec_mulVec, ← (hP _).eq, ← mulVec_mulVec]

/-- At a unit parameter `q`, if the rest matrices are the matrices of the rest generators
`g_j = q T_j` in a basis `b`, then the shuffle matrices are the matrices of the shuffle generators
`g_i = q T_i` in the product basis. -/
theorem shuffleMatrix_eq_toMatrix {U : Type*} [AddCommGroup U] [Module R U] {q : Rˣ}
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (b : Module.Basis ι R U)
    {G : Fin (l - 1) → Matrix ι ι R}
    (hG : ∀ j, G j = LinearMap.toMatrix b b ((q : R) • ρ (T q j))) (i : Fin (k + l - 1)) :
    shuffleMatrix k (q : R) G i =
      LinearMap.toMatrix (shuffleBasis k l b) (shuffleBasis k l b)
        ((q : R) • shuffleRep k ρ (T q i)) := by
  ext ⟨S, u⟩ ⟨S', v⟩ : 1
  rw [LinearMap.toMatrix_apply, shuffleBasis_repr_apply, shuffleBasis_apply,
    LinearMap.smul_apply, Pi.smul_apply, shuffleMatrix_apply]
  dsimp only
  by_cases ha : BraidGroup.strand i ∈ S.val <;> by_cases hb : BraidGroup.strandSucc i ∈ S.val
  · rw [shuffleRep_T_apply_of_mem_of_mem ρ ha hb]
    obtain rfl | h := eq_or_ne S' S
    · by_cases huv : v = u <;> simp [ha, hb, huv, sq]
    · simp [ha, hb, h, h.symm]
  · rw [shuffleRep_T_apply_of_mem_of_notMem ρ ha hb]
    have hne : S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i) ≠ S := fun h =>
      hb (by rw [← h]; simpa [ShuffleMask.mem_swap] using ha)
    obtain rfl | h := eq_or_ne S' S
    · by_cases huv : v = u
      · simp [ha, hb, huv, hne.symm]
        linear_combination (Units.mul_inv q)
      · simp [ha, hb, huv, hne.symm]
    · obtain rfl | hw := eq_or_ne S' (S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i))
      · by_cases huv : v = u <;> simp [ha, hb, huv, hne]
      · simp [ha, hb, h, h.symm, hw, Ne.symm hw]
  · rw [shuffleRep_T_apply_of_notMem_of_mem ρ ha hb]
    obtain rfl | hw := eq_or_ne S' (S.swap (BraidGroup.strand i) (BraidGroup.strandSucc i))
    · by_cases huv : v = u <;> simp [ha, hb, huv]
    · simp [ha, hb, hw, Ne.symm hw]
  · rw [shuffleRep_T_apply_of_notMem_of_notMem ρ ha hb]
    simp only [ha, hb, ↓reduceDIte]
    rw [hG]
    obtain rfl | h := eq_or_ne S' S
    · simp [LinearMap.toMatrix_apply]
    · simp [h, h.symm]

end Matrix

section Continuity

variable [DecidableEq ι] {X : Type*} [TopologicalSpace X] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- Shuffle matrices depend continuously on the parameter and the rest matrices. -/
@[fun_prop]
theorem continuous_shuffleMatrix {s : X → R} {G : X → Fin (l - 1) → Matrix ι ι R}
    (hs : Continuous s) (hG : ∀ j, Continuous fun t => G t j) (i : Fin (k + l - 1)) :
    Continuous fun t => shuffleMatrix k (s t) (G t) i := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [shuffleMatrix_apply]
  split_ifs <;> fun_prop

end Continuity


end TauCeti.TypeAHeckeAlgebra
