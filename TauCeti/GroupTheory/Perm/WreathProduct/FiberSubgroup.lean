/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Fibre subgroups of wreath products

For a group `D`, a fibre subgroup consists of the elements of `WreathProduct D ι` whose top
permutation preserves a colouring. The block subgroup uses the membership colouring of a
set. A fibre subgroup decomposes into the product of the wreath products on its fibres.

## Main definitions

* `TauCeti.WreathProduct.fiberSubgroup`: the subgroup preserving a colouring.
* `TauCeti.WreathProduct.blockSubgroup`: the subgroup preserving a set.
* `TauCeti.WreathProduct.fiberSubgroupMulEquivPi`: the decomposition over the fibres.

## Main results

* `TauCeti.WreathProduct.fiberSubgroup_inf_map_conj`: the intersection with a conjugate is
  the fibre subgroup of a paired colouring.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

namespace TauCeti.WreathProduct

variable {D : Type*} [Group D] {ι : Type*}

variable (D) in
/-- For a base group `D`, the fibre subgroup consists of wreath-product elements whose top
permutation preserves the colouring `c`. It contains the whole base group of the wreath product. -/
def fiberSubgroup {κ : Type*} (c : ι → κ) : Subgroup (WreathProduct D ι) :=
  (TauCeti.fiberSubgroup c).comap SemidirectProduct.rightHom

variable (D) in
/-- For a base group `D`, the block subgroup consists of wreath-product elements whose top
permutation preserves the set `A`. It contains the whole base group of the wreath product. -/
def blockSubgroup (A : Set ι) : Subgroup (WreathProduct D ι) :=
  fiberSubgroup D (fun x ↦ x ∈ A)

/-- For any base group, the fibre subgroup is the preimage, under projection to the top
permutation, of the subgroup of permutations preserving the colouring. -/
theorem fiberSubgroup_eq_comap {κ : Type*} (c : ι → κ) :
    fiberSubgroup D c = (TauCeti.fiberSubgroup c).comap SemidirectProduct.rightHom :=
  (rfl)

/-- For base group `D`, the top permutation of `w` preserves `c` if and only if `w` is in the
corresponding wreath-product fibre subgroup. -/
theorem right_mem_fiberSubgroup_iff {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w.right ∈ TauCeti.fiberSubgroup c ↔ w ∈ fiberSubgroup D c := by
  rw [fiberSubgroup_eq_comap, Subgroup.mem_comap, SemidirectProduct.rightHom_eq_right]

/-- For base group `D`, an element `w` belongs to the fibre subgroup for `c` exactly when its
top permutation preserves `c` at every point. -/
@[simp]
theorem mem_fiberSubgroup {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w ∈ fiberSubgroup D c ↔ ∀ x, c (w.right x) = c x := by
  rw [← right_mem_fiberSubgroup_iff, TauCeti.mem_fiberSubgroup]

/-- For any base group, a block subgroup is the fibre subgroup for the block's
propositional membership indicator. -/
theorem blockSubgroup_eq_fiberSubgroup (A : Set ι) :
    blockSubgroup D A = fiberSubgroup D (fun x ↦ x ∈ A) :=
  (rfl)

/-- For any base group, a wreath-product element belongs to the block subgroup exactly
when its top permutation preserves membership in the block at every point. -/
@[simp]
theorem mem_blockSubgroup {A : Set ι} {w : WreathProduct D ι} :
    w ∈ blockSubgroup D A ↔ ∀ x, w.right x ∈ A ↔ x ∈ A := by
  rw [blockSubgroup_eq_fiberSubgroup, mem_fiberSubgroup]
  exact forall_congr' fun _ ↦ ⟨iff_of_eq, propext⟩

/-- For any base group and a set with decidable membership, its block subgroup is the
fibre subgroup for the Boolean membership indicator. -/
theorem blockSubgroup_eq_fiberSubgroup_decide (A : Set ι) [DecidablePred (· ∈ A)] :
    blockSubgroup D A = fiberSubgroup D (fun x ↦ decide (x ∈ A)) := by
  ext w
  rw [mem_blockSubgroup, mem_fiberSubgroup]
  simp only [decide_eq_decide]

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

/-- For any base group, the fibre-preserving subgroup of a wreath product is isomorphic
to the product of the wreath products on the fibres of the colouring. -/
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
      -- The subtype coercion and the projection `right` select the top permutation
      -- of the candidate inverse. Its equivalence evaluation lemma is not yet available.
      change ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm (fun k ↦ (v k).right) :
        Equiv.Perm ι) x = _
      rw [TauCeti.fiberSubgroupMulEquivPiPerm_symm_apply]
      rcases x with ⟨x, rfl⟩
      rfl
  map_mul' a b := by
    funext k
    apply SemidirectProduct.ext
    · funext x
      have hcoe : Function.Semiconj (Subtype.val : {x : ι // c x = k} → ι)
          (fiberMap c a k).right (a : WreathProduct D ι).right :=
        fiberMap_right_coe c a k
      have hinv : ((fiberMap c a k).right.symm x : ι) =
          (a : WreathProduct D ι).right.symm x :=
        hcoe.inverses_right (fiberMap c a k).right.apply_symm_apply
          (a : WreathProduct D ι).right.symm_apply_apply x
      simp only [Pi.mul_apply, PermutationWreathProduct.mul_left, fiberMap_left,
        Equiv.Perm.smul_def, Equiv.Perm.inv_def, Subgroup.coe_mul, hinv]
    · ext x
      simp only [Pi.mul_apply, SemidirectProduct.mul_right, fiberMap_right_coe,
        Subgroup.coe_mul, Equiv.Perm.mul_apply]

/-- For base group `D`, the base function of the restriction to fibre `k` agrees at `x` with the
base function of the colour-preserving element `w`. -/
@[simp]
theorem fiberSubgroupMulEquivPi_apply_left (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    (fiberSubgroupMulEquivPi c w k).left x = (w : WreathProduct D ι).left x :=
  fiberMap_left c w k x

/-- For base group `D`, the top permutation of the restriction to fibre `k` agrees at `x` with
that of the colour-preserving element `w` after coercion. -/
@[simp]
theorem fiberSubgroupMulEquivPi_apply_right_coe (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    ((fiberSubgroupMulEquivPi c w k).right x : ι) = (w : WreathProduct D ι).right x :=
  fiberMap_right_coe c w k x

/-- For any base group, the inverse assembles the base functions and top permutations
from the fibres of the colouring. -/
@[simp]
theorem fiberSubgroupMulEquivPi_symm_apply (c : ι → κ)
    (v : (k : κ) → WreathProduct D {x : ι // c x = k}) :
    ((fiberSubgroupMulEquivPi c).symm v : WreathProduct D ι) =
      ⟨fun x ↦ (v (c x)).left ⟨x, rfl⟩,
        ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm fun k ↦ (v k).right : Equiv.Perm ι)⟩ :=
  -- The inverse is the element assembled from the given components by definition.
  (rfl)

variable (D) in
/-- For base group `D`, intersecting the wreath-product fibre subgroup for `c` with the
conjugate by `g` of the fibre subgroup for `c'` gives the subgroup preserving `(c x, c'
(g.right.symm x))`. -/
theorem fiberSubgroup_inf_map_conj {κ' : Type*} (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    fiberSubgroup D c ⊓ (fiberSubgroup D c').map (MulAut.conj g).toMonoidHom =
      fiberSubgroup D (fun x ↦ (c x, c' (g.right.symm x))) := by
  ext w
  have hconj : (TauCeti.fiberSubgroup c').map (MulAut.conj g.right).toMonoidHom =
      TauCeti.fiberSubgroup (fun x ↦ c' (g.right.symm x)) :=
    TauCeti.fiberSubgroup_map_conj (g := fun x ↦ c' (g.right.symm x)) g.right (by simp)
  rw [← right_mem_fiberSubgroup_iff, ← TauCeti.fiberSubgroup_inf, ← hconj]
  simp only [Subgroup.mem_inf, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
    ← right_mem_fiberSubgroup_iff, SemidirectProduct.mul_right, SemidirectProduct.inv_right]

end Fibers

end TauCeti.WreathProduct
