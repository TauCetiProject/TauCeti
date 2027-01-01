/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.DoubleCoset
public import TauCeti.GroupTheory.Perm.WreathProduct.FiberSubgroup
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Double cosets of block subgroups in wreath products

For any base group `D` and finite index type, the double cosets of two fibre subgroups are
classified by the level matrices of their top permutations. The left subgroup's colouring
indexes columns and the right subgroup's colouring indexes rows. For two blocks with
decidable membership, `TauCeti.WreathProduct.blockSubgroup_eq_fiberSubgroup_decide`
specializes this classification to matrices with rows and columns indexed by `Bool`.

## Main definitions

* `TauCeti.WreathProduct.doubleCosetQuotientEquivLevelMatrices`: the bijection induced by
  the level matrix.

## Main results

* `TauCeti.WreathProduct.mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq`: the double-coset
  criterion in terms of level matrices of top permutations.
* `TauCeti.WreathProduct.mem_doubleCoset_fiberSubgroup_iff_occCount_eq`: the double-coset
  criterion in terms of colour-pair counts.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

open Finset

namespace TauCeti.WreathProduct

variable {D : Type*} [Group D] {ι : Type*}

/-- For a base group `D` and finite index type, `g` and `g'` lie in the same double coset if and
only if the pairs `(c' x, c (g.right x))` and `(c' x, c (g'.right x))` have equal counts for
every label pair. The left subgroup preserves `c` and the right preserves `c'`. -/
theorem mem_doubleCoset_fiberSubgroup_iff_occCount_eq [Finite ι] {κ κ' : Type*}
    (c : ι → κ) (c' : ι → κ') (g g' : WreathProduct D ι) :
    g' ∈ DoubleCoset.doubleCoset g (fiberSubgroup D c : Set (WreathProduct D ι))
        (fiberSubgroup D c' : Set (WreathProduct D ι)) ↔
      ∀ b : κ' × κ, Function.occCount (fun x ↦ (c' x, c (g.right x))) b =
        Function.occCount (fun x ↦ (c' x, c (g'.right x))) b := by
  rw [fiberSubgroup_eq_comap c, fiberSubgroup_eq_comap c',
    DoubleCoset.mem_doubleCoset_comap_iff_of_surjective SemidirectProduct.rightHom_surjective,
    SemidirectProduct.rightHom_eq_right]
  exact TauCeti.mem_doubleCoset_fiberSubgroup_iff_occCount_eq c c' g.right g'.right

section LevelMatrix

variable {κ κ' : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq κ']

/-- For any base group and finite index type, with decidable equality on the label types,
two wreath-product elements lie in the same double coset of the subgroups preserving the
labellings exactly when their top permutations have the same level matrix. -/
theorem mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq (c : ι → κ) (c' : ι → κ')
    (g g' : WreathProduct D ι) :
    g' ∈ DoubleCoset.doubleCoset g (fiberSubgroup D c : Set (WreathProduct D ι))
        (fiberSubgroup D c') ↔ levelMatrix c' c g.right = levelMatrix c' c g'.right := by
  rw [fiberSubgroup_eq_comap c, fiberSubgroup_eq_comap c',
    DoubleCoset.mem_doubleCoset_comap_iff_of_surjective SemidirectProduct.rightHom_surjective,
    SemidirectProduct.rightHom_eq_right]
  exact TauCeti.mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq c c' g.right g'.right

variable [Fintype κ] [Fintype κ']

/-- For a base group `D` and finite index type, level matrices of top permutations classify the
double cosets of the fibre subgroups. The finite label types have decidable equality. The
margins count the fibres of `c'` for rows and of `c` for columns. -/
noncomputable def doubleCosetQuotientEquivLevelMatrices (c : ι → κ) (c' : ι → κ') :
    DoubleCoset.Quotient (fiberSubgroup D c : Set (WreathProduct D ι)) (fiberSubgroup D c') ≃
      {A : Matrix κ' κ ℕ // A.HasMarginals (fun i ↦ #{x | c' x = i}) (fun j ↦ #{x | c x = j})} :=
  (DoubleCoset.quotientEquivOfSurjective SemidirectProduct.rightHom_surjective
      (fiberSubgroup_eq_comap c).symm (by
        rw [fiberSubgroup_eq_comap c',
          Subgroup.map_comap_eq_self_of_surjective SemidirectProduct.rightHom_surjective])).trans
    (TauCeti.doubleCosetQuotientEquivLevelMatrices c c')

/-- For any base group and finite index type, a representative maps to the level matrix of
its top permutation. The label types are finite and have decidable equality. -/
@[simp]
theorem doubleCosetQuotientEquivLevelMatrices_apply_mk (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    doubleCosetQuotientEquivLevelMatrices c c' (DoubleCoset.mk _ _ g) =
      ⟨levelMatrix c' c g.right, by simp⟩ := by
  rw [doubleCosetQuotientEquivLevelMatrices, Equiv.trans_apply,
    DoubleCoset.quotientEquivOfSurjective_apply_mk,
    TauCeti.doubleCosetQuotientEquivLevelMatrices_apply_mk, SemidirectProduct.rightHom_eq_right]

/-- For any base group, the inverse sends a representative's level matrix back to its
double coset. The index and label types are finite and the label types have decidable
equality. -/
@[simp]
theorem doubleCosetQuotientEquivLevelMatrices_symm_apply_levelMatrix (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    (doubleCosetQuotientEquivLevelMatrices c c').symm ⟨levelMatrix c' c g.right, by simp⟩ =
      DoubleCoset.mk _ _ g := by
  apply (Equiv.symm_apply_eq _).2
  exact (doubleCosetQuotientEquivLevelMatrices_apply_mk c c' g).symm

end LevelMatrix

end TauCeti.WreathProduct
