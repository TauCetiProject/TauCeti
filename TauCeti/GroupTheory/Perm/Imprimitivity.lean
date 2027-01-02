/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Blocks
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.GroupAction.Primitive.Socle
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.Solvable.Basic

/-!
# Imprimitivity gives a wreath product embedding

Let `G` act transitively on `α`, and let `B` be a nonempty block. The translates `g • B` form the
block system `MulAction.orbit G B`, a partition of `α` on which `G` acts. Choosing, for each
translate `C`, an element of `G` carrying `B` onto `C` identifies `α` with the grid
`orbit G B × B`: a point is sent to the translate containing it, together with its position
inside that translate transported back to `B`.

Under this identification every element of `G` permutes the rows `{C} × B` of the grid, so it acts
through the imprimitive action of the wreath product `Sym(B) ≀ Sym(orbit G B)`. This gives a group
homomorphism `G →* WreathProduct (Equiv.Perm B) (orbit G B)` whose top component is the action of
`G` on the block system. Its kernel is the kernel of the action on `α`, so it is injective exactly
when that action is faithful. The elements it sends into the base group
`orbit G B → Equiv.Perm B` are exactly those acting trivially on the block system. So when the
action on `α` is faithful, the kernel of the action on the block system embeds in the base group.

A faithful transitive group with a nonempty block `B` is therefore solvable as soon as the
symmetric groups on `B` and on its translates are. On at most nine points, a nontrivial block and
its set of translates have sizes at least two with product the degree, so both have at most four
elements and the symmetric groups on them are solvable: every imprimitive group of degree at most
nine is solvable. Degree ten is the first where this fails, `S₅ ≀ S₂` acting on two blocks of five.
In degree six, where the degree is not a prime power, a primitive group is not solvable by
Galois's theorem `MulAction.IsQuasiPreprimitive.isPrimePow_natCard`, so a transitive group of
degree six is solvable exactly when it is imprimitive.

The identification of `α` with the grid depends on the chosen elements of `G`. The lemmas below
describe it only through properties that hold for every such choice.

## Main definitions

* `MulAction.IsBlock.imprimitivityEquiv`: the identification `α ≃ orbit G B × B`.
* `MulAction.IsBlock.toWreathProduct`: the homomorphism
  `G →* WreathProduct (Equiv.Perm B) (orbit G B)`.

## Main results

* `MulAction.IsBlock.imprimitivityEquiv_smul`: the identification is equivariant, from the action
  on `α` to the imprimitive wreath-product action on `orbit G B × B`.
* `MulAction.IsBlock.toWreathProduct_right`: the top component is the action on the block system.
* `MulAction.IsBlock.toWreathProduct_eq_iff`: two elements have the same image exactly when
  they act identically on `α`.
* `MulAction.IsBlock.ker_toWreathProduct`: the kernel is the kernel of the action on `α`.
* `MulAction.IsBlock.toWreathProduct_injective_iff`: the homomorphism is injective exactly when
  the action on `α` is faithful.
* `MulAction.IsBlock.comap_toWreathProduct_range_inl`: the preimage of the base group is the
  kernel of the action on the block system.
* `MulAction.IsBlock.isSolvable`: a faithful transitive group with a nonempty block is solvable if
  the symmetric groups on the block and on its translates are.
* `MulAction.isSolvable_of_not_isPreprimitive_of_natCard_le_nine`: a faithful transitive
  imprimitive group of degree at most nine is solvable.
* `MulAction.isSolvable_iff_not_isPreprimitive_of_natCard_eq_six`: a faithful transitive group of
  degree six is solvable exactly when it is imprimitive.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Theorem 2.6A.
-/

public section

namespace TauCeti

open MulAction
open scoped Pointwise

section Transversal

variable {G α : Type*} [SMul G α] {B : Set α}

/-- An element of `G` carrying `B` onto the translate `C`. -/
private noncomputable def blockTransversal (C : orbit G B) : G :=
  (mem_orbit_iff.1 C.property).choose

private theorem blockTransversal_smul (C : orbit G B) : blockTransversal C • B = C :=
  (mem_orbit_iff.1 C.property).choose_spec

end Transversal

variable {G α : Type*} [Group G] [MulAction G α] {B : Set α} [IsPretransitive G α]

/-- The translate of the block `B` containing `x`. -/
private noncomputable def blockOf (hB : IsBlock G B) (hBne : B.Nonempty) (x : α) : orbit G B :=
  (hB.existsUnique_mem_orbit hBne x).exists.choose

private theorem mem_blockOf (hB : IsBlock G B) (hBne : B.Nonempty) (x : α) :
    x ∈ (blockOf hB hBne x : Set α) :=
  (hB.existsUnique_mem_orbit hBne x).exists.choose_spec

/-- For a transitive action and a nonempty block `B`, the identification of `α` with the grid
`orbit G B × B`. A point `x` is sent to the translate `C` of `B` containing it, together with the
point of `B` obtained by moving `x` back along a chosen element of `G` carrying `B` onto `C`. -/
noncomputable def _root_.MulAction.IsBlock.imprimitivityEquiv (hB : IsBlock G B)
    (hBne : B.Nonempty) : α ≃ orbit G B × B where
  toFun x :=
    (blockOf hB hBne x, ⟨(blockTransversal (blockOf hB hBne x))⁻¹ • x, by
      rw [← Set.mem_smul_set_iff_inv_smul_mem, blockTransversal_smul]
      exact mem_blockOf hB hBne x⟩)
  invFun y := blockTransversal y.1 • (y.2 : α)
  left_inv x := by simp
  right_inv y := by
    have hmem : blockTransversal y.1 • (y.2 : α) ∈ (y.1 : Set α) := by
      rw [← blockTransversal_smul y.1]
      exact Set.smul_mem_smul_set y.2.property
    have hblock : blockOf hB hBne (blockTransversal y.1 • (y.2 : α)) = y.1 :=
      (hB.existsUnique_mem_orbit hBne _).unique (mem_blockOf hB hBne _) hmem
    refine Prod.ext hblock (Subtype.ext ?_)
    simp only [hblock, inv_smul_smul]

section Grid

variable (hB : IsBlock G B) (hBne : B.Nonempty)

/-- The first coordinate of `hB.imprimitivityEquiv hBne x` is the translate of `B` containing
`x`. -/
@[simp]
theorem _root_.MulAction.IsBlock.imprimitivityEquiv_fst_eq_iff {x : α} {C : orbit G B} :
    (hB.imprimitivityEquiv hBne x).1 = C ↔ x ∈ (C : Set α) :=
  ⟨fun h ↦ h ▸ mem_blockOf hB hBne x,
    fun h ↦ (hB.existsUnique_mem_orbit hBne x).unique (mem_blockOf hB hBne x) h⟩

/-- A point corresponding to a grid position lies in a translate exactly when that translate
is its first coordinate. -/
@[simp]
theorem _root_.MulAction.IsBlock.imprimitivityEquiv_symm_apply_mem_iff (y : orbit G B × B)
    {C : orbit G B} : (hB.imprimitivityEquiv hBne).symm y ∈ (C : Set α) ↔ y.1 = C := by
  rw [← IsBlock.imprimitivityEquiv_fst_eq_iff hB hBne, Equiv.apply_symm_apply]

/-- Moving a point by `g` moves the translate containing it by `g`. -/
theorem _root_.MulAction.IsBlock.imprimitivityEquiv_smul_fst (g : G) (x : α) :
    (hB.imprimitivityEquiv hBne (g • x)).1 = g • (hB.imprimitivityEquiv hBne x).1 := by
  rw [IsBlock.imprimitivityEquiv_fst_eq_iff, orbit.coe_smul]
  exact Set.smul_mem_smul_set ((IsBlock.imprimitivityEquiv_fst_eq_iff hB hBne).1 rfl)

/-- Transported to the grid, the action of an element of `G` permutes the rows `{C} × B`, so it
lies in the image of the imprimitive wreath-product action. -/
private theorem _root_.MulAction.IsBlock.permCongrHom_toPerm_mem_range (g : G) :
    (hB.imprimitivityEquiv hBne).permCongrHom (MulAction.toPerm g) ∈
      (WreathProduct.imprimitiveToPerm (Equiv.Perm B) (orbit G B) B).range := by
  refine WreathProduct.mem_range_imprimitiveToPerm_iff.2 ⟨MulAction.toPerm g, fun y ↦ ?_⟩
  simp

/-- For a transitive action and a nonempty block `B`, the homomorphism from `G` to the wreath
product `Sym(B) ≀ Sym(orbit G B)` through which `G` acts on the grid
`hB.imprimitivityEquiv hBne : α ≃ orbit G B × B`. -/
noncomputable def _root_.MulAction.IsBlock.toWreathProduct :
    G →* WreathProduct (Equiv.Perm B) (orbit G B) :=
  have : Nonempty B := hBne.to_subtype
  (MonoidHom.ofInjective (WreathProduct.imprimitiveToPerm_injective (Equiv.Perm B)
    (orbit G B) B)).symm.toMonoidHom.comp
    (((hB.imprimitivityEquiv hBne).permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom G α)).codRestrict _ (IsBlock.permCongrHom_toPerm_mem_range hB hBne))

/-- The imprimitive permutation of the grid given by `hB.toWreathProduct hBne g` is the action of
`g` transported along `hB.imprimitivityEquiv hBne`. -/
@[simp]
theorem _root_.MulAction.IsBlock.imprimitiveToPerm_toWreathProduct (g : G) :
    WreathProduct.imprimitiveToPerm (Equiv.Perm B) (orbit G B) B (hB.toWreathProduct hBne g) =
      (hB.imprimitivityEquiv hBne).permCongrHom (MulAction.toPerm g) :=
  have : Nonempty B := hBne.to_subtype
  MonoidHom.apply_ofInjective_symm
    (WreathProduct.imprimitiveToPerm_injective (Equiv.Perm B) (orbit G B) B)
    ⟨_, IsBlock.permCongrHom_toPerm_mem_range hB hBne g⟩

/-- The identification `α ≃ orbit G B × B` is equivariant for the action of `G` on `α` and the
imprimitive wreath-product action through `hB.toWreathProduct hBne`. -/
@[simp]
theorem _root_.MulAction.IsBlock.imprimitivityEquiv_smul (g : G) (x : α) :
    hB.imprimitivityEquiv hBne (g • x) =
      hB.toWreathProduct hBne g • hB.imprimitivityEquiv hBne x := by
  simpa [-IsBlock.imprimitiveToPerm_toWreathProduct] using
    (DFunLike.congr_fun (IsBlock.imprimitiveToPerm_toWreathProduct hB hBne g)
      (hB.imprimitivityEquiv hBne x)).symm

/-- The top component of `hB.toWreathProduct hBne g` is the action of `g` on the block system. -/
@[simp]
theorem _root_.MulAction.IsBlock.toWreathProduct_right (g : G) :
    (hB.toWreathProduct hBne g).right = MulAction.toPerm g := by
  refine Equiv.ext fun C ↦ ?_
  obtain ⟨b⟩ := hBne.to_subtype
  have h := congrArg Prod.fst
    (IsBlock.imprimitivityEquiv_smul hB hBne g ((hB.imprimitivityEquiv hBne).symm (C, b)))
  rw [IsBlock.imprimitivityEquiv_smul_fst, Equiv.apply_symm_apply,
    PermutationWreathProduct.imprimitive_smul] at h
  exact h.symm

/-- The base component of `hB.toWreathProduct hBne g` at the translate `C` moves a grid position
`b` to the position of `g` applied to the point at `(g⁻¹ • C, b)`. -/
theorem _root_.MulAction.IsBlock.toWreathProduct_left_apply (g : G) (C : orbit G B) (b : B) :
    (hB.toWreathProduct hBne g).left C b =
      (hB.imprimitivityEquiv hBne (g • (hB.imprimitivityEquiv hBne).symm (g⁻¹ • C, b))).2 := by
  rw [IsBlock.imprimitivityEquiv_smul, Equiv.apply_symm_apply,
    PermutationWreathProduct.imprimitive_smul, IsBlock.toWreathProduct_right]
  simp

/-- Two elements have the same wreath-product image exactly when they act identically on `α`.
This holds without a faithfulness assumption. -/
@[simp]
theorem _root_.MulAction.IsBlock.toWreathProduct_eq_iff {g₁ g₂ : G} :
    hB.toWreathProduct hBne g₁ = hB.toWreathProduct hBne g₂ ↔
      ∀ x : α, g₁ • x = g₂ • x := by
  have : Nonempty B := hBne.to_subtype
  rw [← (WreathProduct.imprimitiveToPerm_injective (Equiv.Perm B) (orbit G B) B).eq_iff,
    IsBlock.imprimitiveToPerm_toWreathProduct, IsBlock.imprimitiveToPerm_toWreathProduct,
    (hB.imprimitivityEquiv hBne).permCongrHom.injective.eq_iff, Equiv.ext_iff]
  rfl

/-- The wreath-product homomorphism has exactly the kernel of the action on `α`. -/
@[simp]
theorem _root_.MulAction.IsBlock.ker_toWreathProduct :
    (hB.toWreathProduct hBne).ker = (MulAction.toPermHom G α).ker := by
  ext g
  rw [MonoidHom.mem_ker, ← map_one (hB.toWreathProduct hBne), IsBlock.toWreathProduct_eq_iff]
  simp [MonoidHom.mem_ker, Equiv.ext_iff]

/-- The homomorphism `hB.toWreathProduct hBne` is injective exactly when `G` acts faithfully on
`α`. In that case it embeds `G` in `Sym(B) ≀ Sym(orbit G B)`. -/
theorem _root_.MulAction.IsBlock.toWreathProduct_injective_iff :
    Function.Injective (hB.toWreathProduct hBne) ↔ FaithfulSMul G α := by
  exact ⟨fun h ↦ ⟨fun hg ↦ h ((IsBlock.toWreathProduct_eq_iff hB hBne).2 hg)⟩,
    fun _ _ _ hg ↦ eq_of_smul_eq_smul ((IsBlock.toWreathProduct_eq_iff hB hBne).1 hg)⟩

/-- The elements of `G` that `hB.toWreathProduct hBne` sends into the base group
`orbit G B → Equiv.Perm B` are exactly those acting trivially on the block system. -/
theorem _root_.MulAction.IsBlock.comap_toWreathProduct_range_inl :
    (SemidirectProduct.inl.range).comap (hB.toWreathProduct hBne) =
      (MulAction.toPermHom G (orbit G B)).ker := by
  ext g
  simp [SemidirectProduct.range_inl_eq_ker_rightHom]

end Grid

section Solvable

variable [FaithfulSMul G α]

/-- A group acting faithfully and transitively with a nonempty block `B` is solvable when the
symmetric groups on `B` and on its set of translates are: it embeds in the wreath product
`Sym(B) ≀ Sym(orbit G B)`, whose base group is a power of `Sym(B)` and whose top group is
`Sym(orbit G B)`. -/
theorem _root_.MulAction.IsBlock.isSolvable (hB : IsBlock G B) (hBne : B.Nonempty)
    (hB₁ : Group.IsSolvable (Equiv.Perm B)) (hB₂ : Group.IsSolvable (Equiv.Perm (orbit G B))) :
    Group.IsSolvable G := by
  -- The base group of the wreath product is solvable as a finite power of `Sym(B)`.
  have : Finite (orbit G B) := by
    by_contra h
    have := not_finite_iff_infinite.1 h
    exact Equiv.Perm.not_isSolvable _ (Cardinal.ofNat_le_aleph0.trans (Cardinal.aleph0_le_mk _)) hB₂
  exact Group.isSolvable_of_isSolvable_injective ((hB.toWreathProduct_injective_iff hBne).mpr ‹_›)

/-- **Imprimitive groups of degree at most nine are solvable.** A group acting faithfully,
transitively and imprimitively on at most nine points is solvable: the sizes of a nontrivial
block and of its set of translates are at least two with product the degree, so both are at most
four. The bound is sharp: `S₅ ≀ S₂` acts imprimitively on ten points. -/
theorem _root_.MulAction.isSolvable_of_not_isPreprimitive_of_natCard_le_nine [Finite α]
    (hα : Nat.card α ≤ 9) (h : ¬ IsPreprimitive G α) : Group.IsSolvable G := by
  obtain ⟨B, hB, hBt⟩ : ∃ B : Set α, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! hcon
    exact h ⟨fun hB ↦ hcon _ hB⟩
  rw [IsTrivialBlock, not_or, Set.not_subsingleton_iff] at hBt
  obtain ⟨hBnt, hBuniv⟩ := hBt
  have hmul := hB.ncard_block_mul_ncard_orbit_eq hBnt.nonempty
  have h₁ : 1 < B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hBnt
  have h₂ : B.ncard < Nat.card α := by
    rw [← Set.ncard_univ]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hBuniv)
  have h₃ : 1 < (orbit G B).ncard := by
    by_contra! h₃
    nlinarith
  exact hB.isSolvable hBnt.nonempty
    (Equiv.Perm.isSolvable (by rw [Nat.card_coe_set_eq]; nlinarith))
    (Equiv.Perm.isSolvable (by rw [Nat.card_coe_set_eq]; nlinarith))

/-- **Transitive groups of degree six.** A group acting faithfully and transitively on six points is
solvable exactly when it acts imprimitively: an imprimitive group of degree at most nine is
solvable, and a solvable primitive group has prime-power degree, which six is not. -/
theorem _root_.MulAction.isSolvable_iff_not_isPreprimitive_of_natCard_eq_six
    (hα : Nat.card α = 6) : Group.IsSolvable G ↔ ¬ IsPreprimitive G α := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun _ _ ↦ ?_, isSolvable_of_not_isPreprimitive_of_natCard_le_nine (by omega)⟩
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have h := IsQuasiPreprimitive.isPrimePow_natCard (G := G) (Ω := α)
  rw [hα] at h
  exact absurd h (by decide)

end Solvable

end TauCeti
