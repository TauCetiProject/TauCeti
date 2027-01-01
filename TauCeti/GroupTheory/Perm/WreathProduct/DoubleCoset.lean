/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.DoubleCoset
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Data.Bool.Basic
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Double cosets of block subgroups in wreath products

For a colouring `c : ι → κ`, the elements of the wreath product `WreathProduct D ι` whose top
permutation preserves the colour of every point form a subgroup. For a subset `A ⊆ ι`, the block
subgroup consists of those elements whose top permutation preserves `A` and its complement.

On a finite index type, the double cosets of two fibre subgroups are classified by the
level matrices of their top permutations. The block case uses Boolean membership indicators.
The subgroup associated to a colouring is the product of the wreath products on its fibres,
which describes the intersections appearing in Mackey's formula.

## Main definitions

* `TauCeti.WreathProduct.fiberSubgroup`: elements whose top permutation preserves a colouring.
* `TauCeti.WreathProduct.blockSubgroup`: elements whose top permutation preserves a subset.
* `TauCeti.WreathProduct.doubleCosetQuotientEquivLevelMatrices`: the bijection induced by
  the level matrix.
* `TauCeti.WreathProduct.fiberSubgroupMulEquivPi`: decomposition over the fibres of a colouring.

## Main results

* `TauCeti.WreathProduct.mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq`: the double-coset
  criterion in terms of level matrices of top permutations.
* `TauCeti.WreathProduct.mem_doubleCoset_fiberSubgroup_iff_occCount_eq`: classification
  of double cosets for arbitrary colourings.
* `TauCeti.WreathProduct.fiberSubgroup_inf_map_conj`: the intersection with a conjugate for
  arbitrary colourings.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

open Finset

namespace TauCeti.WreathProduct

variable {D : Type*} [Group D] {ι : Type*}

variable (D) in
/-- The subgroup of elements of the wreath product whose top permutation preserves the colouring
`c`. It contains the whole base group. -/
def fiberSubgroup {κ : Type*} (c : ι → κ) : Subgroup (WreathProduct D ι) :=
  (TauCeti.fiberSubgroup c).comap SemidirectProduct.rightHom

variable (D) in
/-- The block subgroup of elements of the wreath product whose top permutation preserves the set
`A`. It contains the whole base group. -/
def blockSubgroup (A : Set ι) : Subgroup (WreathProduct D ι) :=
  fiberSubgroup D (fun x ↦ x ∈ A)

/-- The subgroup preserving a colouring is the preimage, under the projection to the top
permutation, of the subgroup of permutations preserving that colouring. -/
theorem fiberSubgroup_eq_comap {κ : Type*} (c : ι → κ) :
    fiberSubgroup D c = (TauCeti.fiberSubgroup c).comap SemidirectProduct.rightHom :=
  (rfl)

/-- A wreath-product element belongs to the fibre subgroup exactly when its top permutation
preserves the colouring at every point. -/
@[simp]
theorem mem_fiberSubgroup {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w ∈ fiberSubgroup D c ↔ ∀ x, c (w.right x) = c x := by
  rw [fiberSubgroup_eq_comap, Subgroup.mem_comap, TauCeti.mem_fiberSubgroup,
    SemidirectProduct.rightHom_eq_right]

/-- A block subgroup is the fibre subgroup for the propositional indicator of the block. -/
theorem blockSubgroup_eq_fiberSubgroup (A : Set ι) :
    blockSubgroup D A = fiberSubgroup D (fun x ↦ x ∈ A) :=
  (rfl)

/-- A wreath-product element belongs to the block subgroup exactly when its top permutation
preserves membership in the block at every point. -/
@[simp]
theorem mem_blockSubgroup {A : Set ι} {w : WreathProduct D ι} :
    w ∈ blockSubgroup D A ↔ ∀ x, w.right x ∈ A ↔ x ∈ A := by
  rw [blockSubgroup_eq_fiberSubgroup, mem_fiberSubgroup]
  exact forall_congr' fun _ ↦ ⟨iff_of_eq, propext⟩

open Bool in
/-- A block subgroup is the fibre subgroup for the Boolean membership indicator, which
allows the level-matrix classification to be applied with Boolean labels when membership is
decidable. -/
theorem blockSubgroup_eq_fiberSubgroup_decide (A : Set ι) [DecidablePred (· ∈ A)] :
    blockSubgroup D A = fiberSubgroup D (fun x ↦ decide (x ∈ A)) := by
  ext w
  rw [mem_blockSubgroup, mem_fiberSubgroup]
  exact forall_congr' fun _ ↦ ⟨decide_congr, fun h ↦ by
    simpa only [decide_eq_true_eq] using iff_of_eq (congrArg (· = true) h)⟩

/-- The top permutation preserves a colouring if and only if the element lies in the
corresponding fibre subgroup of the wreath product. -/
theorem right_mem_fiberSubgroup_iff {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w.right ∈ TauCeti.fiberSubgroup c ↔ w ∈ fiberSubgroup D c := by
  rw [TauCeti.mem_fiberSubgroup, mem_fiberSubgroup]

/-- Two elements of a wreath product on a finite index type lie in the same double coset of two
fibre subgroups if and only if every pair of colours occurs equally often for their top
permutations. -/
theorem mem_doubleCoset_fiberSubgroup_iff_occCount_eq [Finite ι] {κ κ' : Type*}
    (c : ι → κ) (c' : ι → κ') (g g' : WreathProduct D ι) :
    g' ∈ DoubleCoset.doubleCoset g (fiberSubgroup D c : Set (WreathProduct D ι))
        (fiberSubgroup D c' : Set (WreathProduct D ι)) ↔
      ∀ b : κ' × κ, Function.occCount (fun x ↦ (c' x, c (g.right x))) b =
        Function.occCount (fun x ↦ (c' x, c (g'.right x))) b := by
  rw [fiberSubgroup_eq_comap c, fiberSubgroup_eq_comap c',
    DoubleCoset.mem_doubleCoset_comap_iff_of_surjective SemidirectProduct.rightHom_surjective]
  exact TauCeti.mem_doubleCoset_fiberSubgroup_iff_occCount_eq c c' g.right g'.right

section LevelMatrix

variable {κ κ' : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq κ']

/-- On a finite index type with decidable equality on the label types, two wreath-product
elements lie in the same double coset of the subgroups preserving the labellings if and
only if their top permutations have the same level matrix. -/
theorem mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq (c : ι → κ) (c' : ι → κ')
    (g g' : WreathProduct D ι) :
    g' ∈ DoubleCoset.doubleCoset g (fiberSubgroup D c : Set (WreathProduct D ι))
        (fiberSubgroup D c') ↔ levelMatrix c' c g.right = levelMatrix c' c g'.right := by
  rw [fiberSubgroup_eq_comap c, fiberSubgroup_eq_comap c',
    DoubleCoset.mem_doubleCoset_comap_iff_of_surjective SemidirectProduct.rightHom_surjective]
  exact TauCeti.mem_doubleCoset_fiberSubgroup_iff_levelMatrix_eq c c' g.right g'.right

variable [Fintype κ] [Fintype κ']

/-- Level matrices of top permutations classify the double cosets of the subgroups preserving
the two labellings on a finite index type. The finite label types have decidable equality,
and the prescribed margins are the sizes of the corresponding level sets. -/
noncomputable def doubleCosetQuotientEquivLevelMatrices (c : ι → κ) (c' : ι → κ') :
    DoubleCoset.Quotient (fiberSubgroup D c : Set (WreathProduct D ι)) (fiberSubgroup D c') ≃
      {A : Matrix κ' κ ℕ // A.HasMarginals (fun i ↦ #{x | c' x = i}) (fun j ↦ #{x | c x = j})} :=
  (DoubleCoset.quotientEquivOfSurjective SemidirectProduct.rightHom_surjective
      (fiberSubgroup_eq_comap c).symm (by
        rw [fiberSubgroup_eq_comap c',
          Subgroup.map_comap_eq_self_of_surjective SemidirectProduct.rightHom_surjective])).trans
    (TauCeti.doubleCosetQuotientEquivLevelMatrices c c')

/-- A wreath-product representative on a finite index type maps to the level matrix of its
top permutation. The label types are finite and have decidable equality. -/
@[simp]
theorem doubleCosetQuotientEquivLevelMatrices_apply_mk (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    doubleCosetQuotientEquivLevelMatrices c c' (DoubleCoset.mk _ _ g) =
      ⟨levelMatrix c' c g.right, by simp⟩ := by
  rw [doubleCosetQuotientEquivLevelMatrices, Equiv.trans_apply,
    DoubleCoset.quotientEquivOfSurjective_apply_mk,
    TauCeti.doubleCosetQuotientEquivLevelMatrices_apply_mk, SemidirectProduct.rightHom_eq_right]

/-- The inverse sends a representative's level matrix back to its double coset for a finite
index type and finite label types with decidable equality. -/
@[simp]
theorem doubleCosetQuotientEquivLevelMatrices_symm_apply_levelMatrix (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    (doubleCosetQuotientEquivLevelMatrices c c').symm ⟨levelMatrix c' c g.right, by simp⟩ =
      DoubleCoset.mk _ _ g := by
  apply (Equiv.symm_apply_eq _).2
  exact (doubleCosetQuotientEquivLevelMatrices_apply_mk c c' g).symm

end LevelMatrix

section Fibers

variable {κ : Type*}

/-- The restriction of an element preserving a colouring to one fibre. -/
private def fiberMap (c : ι → κ) (w : fiberSubgroup D c) (k : κ) :
    WreathProduct D {x : ι // c x = k} :=
  ⟨fun x ↦ (w : WreathProduct D ι).left x,
    TauCeti.fiberSubgroupMulEquivPiPerm c
      ⟨(w : WreathProduct D ι).right, right_mem_fiberSubgroup_iff.mpr w.property⟩ k⟩

-- The base component is the restriction of the original base component by definition.
@[simp]
private theorem fiberMap_left (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    (fiberMap c w k).left x = (w : WreathProduct D ι).left x :=
  (rfl)

@[simp]
private theorem fiberMap_right_coe (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    ((fiberMap c w k).right x : ι) = (w : WreathProduct D ι).right x :=
  TauCeti.fiberSubgroupMulEquivPiPerm_apply_coe c _ k x

/-- The fibre-preserving subgroup of a wreath product is isomorphic to the product of the wreath
products on the fibres of the colouring. -/
def fiberSubgroupMulEquivPi (c : ι → κ) :
    fiberSubgroup D c ≃* ((k : κ) → WreathProduct D {x : ι // c x = k}) where
  toFun := fiberMap c
  invFun v :=
    ⟨⟨fun x ↦ (v (c x)).left ⟨x, rfl⟩,
        ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm fun k ↦ (v k).right : Equiv.Perm ι)⟩,
      right_mem_fiberSubgroup_iff.mp
        ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm fun k ↦ (v k).right).property⟩
  left_inv w := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext x
      exact fiberMap_left c w (c x) ⟨x, rfl⟩
    · ext x
      exact TauCeti.fiberSubgroupMulEquivPiPerm_symm_apply c _ x ▸
        fiberMap_right_coe c w (c x) ⟨x, rfl⟩
  right_inv v := by
    funext k
    apply SemidirectProduct.ext
    · funext x
      rcases x with ⟨x, rfl⟩
      exact fiberMap_left c _ _ _
    · ext x
      rw [fiberMap_right_coe]
      -- Compute the top component of the candidate inverse before establishing the equivalence.
      change ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm (fun k ↦ (v k).right) :
        Equiv.Perm ι) x = _
      rw [TauCeti.fiberSubgroupMulEquivPiPerm_symm_apply]
      rcases x with ⟨x, rfl⟩
      rfl
  map_mul' a b := by
    funext k
    apply SemidirectProduct.ext
    · funext x
      -- Restricting the inverse commutes with coercion from the fibre.
      have hinv : ((fiberMap c a k).right.symm x : ι) =
          (a : WreathProduct D ι).right.symm x := by
        apply (a : WreathProduct D ι).right.injective
        rw [Equiv.apply_symm_apply, ← fiberMap_right_coe c a k, Equiv.apply_symm_apply]
      simp only [Pi.mul_apply, PermutationWreathProduct.mul_left, fiberMap_left,
        Equiv.Perm.smul_def, Equiv.Perm.inv_def, Subgroup.coe_mul, hinv]
    · ext x
      simp only [Pi.mul_apply, SemidirectProduct.mul_right, fiberMap_right_coe,
        Subgroup.coe_mul, Equiv.Perm.mul_apply]

/-- The base function on a fibre is the restriction of the original base function. -/
@[simp]
theorem fiberSubgroupMulEquivPi_apply_left (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    (fiberSubgroupMulEquivPi c w k).left x = (w : WreathProduct D ι).left x :=
  fiberMap_left c w k x

/-- The top permutation on a fibre agrees with the original permutation after coercion. -/
@[simp]
theorem fiberSubgroupMulEquivPi_apply_right_coe (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    ((fiberSubgroupMulEquivPi c w k).right x : ι) = (w : WreathProduct D ι).right x :=
  fiberMap_right_coe c w k x

/-- The inverse assembles the base functions and the top permutations from the fibres. -/
@[simp]
theorem fiberSubgroupMulEquivPi_symm_apply (c : ι → κ)
    (v : (k : κ) → WreathProduct D {x : ι // c x = k}) :
    ((fiberSubgroupMulEquivPi c).symm v : WreathProduct D ι) =
      ⟨fun x ↦ (v (c x)).left ⟨x, rfl⟩,
        ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm fun k ↦ (v k).right : Equiv.Perm ι)⟩ :=
  -- The inverse is the element assembled from the given components by definition.
  (rfl)

variable (D) in
/-- The intersection of the subgroup of a wreath product preserving a colouring `c` with the
conjugate by `g` of the subgroup preserving `c'` is exactly the subgroup preserving
`(c x, c' (g.right.symm x))`. -/
theorem fiberSubgroup_inf_map_conj {κ' : Type*} (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    fiberSubgroup D c ⊓ (fiberSubgroup D c').map (MulAut.conj g).toMonoidHom =
      fiberSubgroup D (fun x ↦ (c x, c' (g.right.symm x))) := by
  ext w
  rw [← right_mem_fiberSubgroup_iff, ← TauCeti.fiberSubgroup_inf_map_conj c c' g.right]
  simp only [Subgroup.mem_inf, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
    ← right_mem_fiberSubgroup_iff, SemidirectProduct.mul_right, SemidirectProduct.inv_right]

end Fibers

end TauCeti.WreathProduct
