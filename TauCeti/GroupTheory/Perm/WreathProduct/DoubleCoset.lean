/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.DoubleCoset
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# Double cosets of block subgroups in wreath products

For a colouring `c : ι → κ`, the elements of the wreath product `WreathProduct D ι` whose top
permutation preserves the colour of every point form a subgroup. For a subset `A ⊆ ι`, the block
subgroup consists of those elements whose top permutation preserves `A` and its complement.

On a finite index type, the double cosets of two block subgroups are classified by `2 × 2`
contingency tables. Each element is classified by `TauCeti.contingencyTable` applied to its top
permutation. These results are derived from the corresponding statements for the symmetric
group in `TauCeti.GroupTheory.Perm.DoubleCoset`. The subgroup associated to a colouring is the
product of the wreath products on its fibres, which describes the intersections appearing in
Mackey's formula.

## Main definitions

* `TauCeti.WreathProduct.fiberSubgroup`: elements whose top permutation preserves a colouring.
* `TauCeti.WreathProduct.blockSubgroup`: elements whose top permutation preserves a subset.
* `TauCeti.WreathProduct.doubleCosetQuotientEquivContingencyTables`: the bijection induced by the
  contingency table.
* `TauCeti.WreathProduct.fiberSubgroupMulEquivPi`: decomposition over the fibres of a colouring.

## Main results

* `TauCeti.WreathProduct.mem_doubleCoset_iff_contingencyTable_eq`: two elements lie in the same
  double coset if and only if their top permutations have the same contingency table.
* `TauCeti.WreathProduct.mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq`: classification
  of double cosets for arbitrary colourings.
* `TauCeti.WreathProduct.fiberSubgroup_inf_map_conj`: the intersection with a conjugate for
  arbitrary colourings.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, 2014,
  Proposition 4.3.7 and §4.5.
-/

public section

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

@[simp]
theorem mem_fiberSubgroup {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w ∈ fiberSubgroup D c ↔ ∀ x, c (w.right x) = c x := by
  rw [fiberSubgroup_eq_comap, Subgroup.mem_comap, TauCeti.mem_fiberSubgroup,
    SemidirectProduct.rightHom_eq_right]

/-- A block subgroup is the fibre subgroup for the propositional indicator of the block. -/
theorem blockSubgroup_eq_fiberSubgroup (A : Set ι) :
    blockSubgroup D A = fiberSubgroup D (fun x ↦ x ∈ A) :=
  (rfl)

@[simp]
theorem mem_blockSubgroup_iff {A : Set ι} {w : WreathProduct D ι} :
    w ∈ blockSubgroup D A ↔ ∀ x, w.right x ∈ A ↔ x ∈ A := by
  rw [blockSubgroup_eq_fiberSubgroup, mem_fiberSubgroup]
  exact forall_congr' fun _ ↦ ⟨iff_of_eq, propext⟩

/-- An element of the base group, that is, an element with trivial top permutation, lies in
every fibre subgroup. -/
theorem mem_fiberSubgroup_of_right_eq_one {κ : Type*} {c : ι → κ} {w : WreathProduct D ι}
    (h : w.right = 1) : w ∈ fiberSubgroup D c := by
  simp [h]

/-- The base group is contained in every fibre subgroup. -/
theorem inl_mem_fiberSubgroup {κ : Type*} (c : ι → κ) (d : ι → D) :
    (SemidirectProduct.inl d : WreathProduct D ι) ∈ fiberSubgroup D c :=
  mem_fiberSubgroup_of_right_eq_one (SemidirectProduct.right_inl d)

/-- The top permutation preserves a colouring if and only if the element lies in the
corresponding fibre subgroup of the wreath product. -/
theorem right_mem_fiberSubgroup_iff {κ : Type*} {c : ι → κ} {w : WreathProduct D ι} :
    w.right ∈ TauCeti.fiberSubgroup c ↔ w ∈ fiberSubgroup D c := by
  rw [TauCeti.mem_fiberSubgroup, mem_fiberSubgroup]

/-- The contingency table is invariant under multiplication by the block subgroups on either
side. -/
theorem contingencyTable_mul_mul {A C : Set ι} {h k : WreathProduct D ι}
    (hh : h ∈ blockSubgroup D A) (hk : k ∈ blockSubgroup D C) (g : WreathProduct D ι) :
    TauCeti.contingencyTable A C (h * g * k).right =
      TauCeti.contingencyTable A C g.right := by
  simp only [SemidirectProduct.mul_right]
  exact TauCeti.contingencyTable_mul_mul (right_mem_fiberSubgroup_iff.mpr hh)
    (right_mem_fiberSubgroup_iff.mpr hk) g.right

/-- Two elements of a wreath product on a finite index type lie in the same double coset of two
fibre subgroups if and only if every pair of colours occurs equally often for their top
permutations. -/
theorem mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq [Finite ι] {κ κ' : Type*}
    (c : ι → κ) (c' : ι → κ') (g g' : WreathProduct D ι) :
    g' ∈ DoubleCoset.doubleCoset g (fiberSubgroup D c : Set (WreathProduct D ι))
        (fiberSubgroup D c' : Set (WreathProduct D ι)) ↔
      ∀ b : κ' × κ, Nat.card {x : ι // (c' x, c (g.right x)) = b} =
        Nat.card {x : ι // (c' x, c (g'.right x)) = b} := by
  have hsurj : Function.Surjective
      (SemidirectProduct.rightHom : WreathProduct D ι →* Equiv.Perm ι) :=
    SemidirectProduct.rightHom_surjective
  rw [fiberSubgroup_eq_comap c, fiberSubgroup_eq_comap c',
    ← DoubleCoset.map_mem_doubleCoset_map_iff (φ := SemidirectProduct.rightHom)
      (H := (TauCeti.fiberSubgroup c).comap SemidirectProduct.rightHom)
      (K := (TauCeti.fiberSubgroup c').comap SemidirectProduct.rightHom)
      (Subgroup.ker_le_comap _ _),
    Subgroup.map_comap_eq_self_of_surjective hsurj,
    Subgroup.map_comap_eq_self_of_surjective hsurj]
  exact TauCeti.mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq c c' g.right g'.right

/-- Two elements of a wreath product on a finite index type lie in the same double coset of two
block subgroups if and only if their top permutations have the same contingency table. -/
theorem mem_doubleCoset_iff_contingencyTable_eq [Finite ι] (A C : Set ι)
    (g g' : WreathProduct D ι) :
    g' ∈ DoubleCoset.doubleCoset g (blockSubgroup D A : Set (WreathProduct D ι))
        (blockSubgroup D C : Set (WreathProduct D ι)) ↔
      TauCeti.contingencyTable A C g.right = TauCeti.contingencyTable A C g'.right := by
  rw [blockSubgroup_eq_fiberSubgroup, blockSubgroup_eq_fiberSubgroup,
    mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq,
    ← TauCeti.mem_doubleCoset_iff_contingencyTable_eq,
    TauCeti.mem_doubleCoset_fiberSubgroup_iff_natCard_fiber_pair_eq]

/-- Every nonnegative integer table with the cardinalities of the blocks and their complements
as margins is the contingency table of some element of the wreath product. -/
theorem exists_contingencyTable_eq [Finite ι] {A C : Set ι}
    {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ TauCeti.ContingencyTables A C) :
    ∃ g : WreathProduct D ι, TauCeti.contingencyTable A C g.right = t := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_contingencyTable_eq ht
  refine ⟨SemidirectProduct.inr σ, ?_⟩
  rw [SemidirectProduct.right_inr]
  exact hσ

/-- On a finite index type, the double cosets of two block subgroups correspond bijectively, via
the contingency table, to the nonnegative integer tables with the cardinalities of the blocks and
their complements as margins. -/
noncomputable def doubleCosetQuotientEquivContingencyTables [Finite ι] (A C : Set ι) :
    DoubleCoset.Quotient (blockSubgroup D A : Set (WreathProduct D ι))
      (blockSubgroup D C : Set (WreathProduct D ι)) ≃ TauCeti.ContingencyTables A C :=
  (DoubleCoset.quotientEquivOfSurjective
      (SemidirectProduct.rightHom_surjective :
        Function.Surjective (SemidirectProduct.rightHom : WreathProduct D ι →* Equiv.Perm ι))
      (H := blockSubgroup D A) (K := blockSubgroup D C)
      (H' := TauCeti.fiberSubgroup (fun x ↦ x ∈ A))
      (K' := TauCeti.fiberSubgroup (fun x ↦ x ∈ C))
      ((blockSubgroup_eq_fiberSubgroup A).trans (fiberSubgroup_eq_comap _))
      ((blockSubgroup_eq_fiberSubgroup C).trans (fiberSubgroup_eq_comap _))).trans
    (TauCeti.doubleCosetQuotientEquivContingencyTables A C)

@[simp]
theorem doubleCosetQuotientEquivContingencyTables_mk [Finite ι] (A C : Set ι)
    (g : WreathProduct D ι) :
    (doubleCosetQuotientEquivContingencyTables A C (DoubleCoset.mk _ _ g) : ℕ × ℕ × ℕ × ℕ) =
      TauCeti.contingencyTable A C g.right := by
  -- The equivalence first sends the double coset of g to that of its top permutation.
  rw [doubleCosetQuotientEquivContingencyTables, Equiv.trans_apply,
    DoubleCoset.quotientEquivOfSurjective_apply_mk,
    TauCeti.doubleCosetQuotientEquivContingencyTables_mk,
    SemidirectProduct.rightHom_eq_right]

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
      -- The assembled element has this top permutation by the definition of the inverse.
      change ((TauCeti.fiberSubgroupMulEquivPiPerm c).symm (fun k ↦ (v k).right) :
        Equiv.Perm ι) x = _
      rw [TauCeti.fiberSubgroupMulEquivPiPerm_symm_apply]
      rcases x with ⟨x, rfl⟩
      rfl
  map_mul' a b := by
    funext k
    apply SemidirectProduct.ext
    · funext x
      simp only [Pi.mul_apply, PermutationWreathProduct.mul_left, fiberMap_left,
        Equiv.Perm.smul_def, Equiv.Perm.inv_def, Subgroup.coe_mul]
      congr 2
      -- The inverse of the restriction to a fibre is the restriction of the inverse.
      apply congrArg (b : WreathProduct D ι).left
      apply (a : WreathProduct D ι).right.injective
      rw [Equiv.apply_symm_apply, ← fiberMap_right_coe c a k, Equiv.apply_symm_apply]
    · ext x
      simp only [Pi.mul_apply, SemidirectProduct.mul_right, fiberMap_right_coe,
        Subgroup.coe_mul, Equiv.Perm.mul_apply]

@[simp]
theorem fiberSubgroupMulEquivPi_apply_left (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    (fiberSubgroupMulEquivPi c w k).left x = (w : WreathProduct D ι).left x :=
  fiberMap_left c w k x

@[simp]
theorem fiberSubgroupMulEquivPi_apply_right_coe (c : ι → κ) (w : fiberSubgroup D c) (k : κ)
    (x : {x : ι // c x = k}) :
    ((fiberSubgroupMulEquivPi c w k).right x : ι) = (w : WreathProduct D ι).right x :=
  fiberMap_right_coe c w k x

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
conjugate by `g` of the subgroup preserving `c'` is the subgroup preserving the paired
colouring. -/
theorem fiberSubgroup_inf_map_conj {κ' : Type*} (c : ι → κ) (c' : ι → κ')
    (g : WreathProduct D ι) :
    fiberSubgroup D c ⊓ (fiberSubgroup D c').map (MulAut.conj g).toMonoidHom =
      fiberSubgroup D (fun x ↦ (c x, c' (g.right.symm x))) := by
  ext w
  rw [Subgroup.mem_inf, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
    ← right_mem_fiberSubgroup_iff, ← right_mem_fiberSubgroup_iff,
    ← right_mem_fiberSubgroup_iff, ← TauCeti.fiberSubgroup_inf_map_conj c c' g.right,
    Subgroup.mem_inf, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]

end Fibers

end TauCeti.WreathProduct
