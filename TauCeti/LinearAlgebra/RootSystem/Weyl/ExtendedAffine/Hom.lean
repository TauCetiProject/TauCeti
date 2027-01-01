/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.FiniteWeyl

/-!
# The map of Iwahori–Weyl groups induced by a morphism of root data

Let `f : P.Hom Q` be a morphism of root data. It consists of a bijection of the roots, a map
`M → M₂` of characters and a map `N₂ → N` of cocharacters in the opposite direction. For example, a
central extension `G' → G` of split reductive groups, or the projection of a group to its adjoint
group, gives a morphism from the root datum of the target to that of the source. This file shows
that `f` induces a homomorphism `N₂ ⋊ W(Q) → N ⋊ W(P)` of Iwahori–Weyl groups
(`RootPairing.Hom.extendedAffineWeylGroupMap`). The image of `w` is the only element `g` of
`N ⋊ W(P)` with `g (f y) = f (w y)` for all cocharacters `y` of `Q`.

The map of cocharacters need be neither injective nor surjective. Since the two Weyl groups are the
same, an element `g` of `N ⋊ W(P)` lifts to `N₂ ⋊ W(Q)` exactly when its translation part `g 0`
lifts to a cocharacter of `Q`, and the lift is determined by that of the translation part.

## Main definitions

* `RootPairing.Hom.extendedAffineWeylGroupMap`: the homomorphism of Iwahori–Weyl groups.

## Main results

* `RootPairing.Hom.extendedAffineWeylGroupMap_eq_iff`: the characterization of the image of an
  element.
* `RootPairing.Hom.extendedAffineWeylGroupMap_id` and
  `RootPairing.Hom.extendedAffineWeylGroupMap_comp`: functoriality.
* `RootPairing.Hom.extendedAffineWeylGroupMap_conjExtendedAffineWeylGroup`: equivariance for
  automorphisms of `P` and `Q` which are compatible with `f`.
* `RootPairing.Hom.indexEquiv_weylGroupToPerm_extendedAffineWeylGroupMap`: an element and its image
  act on the roots in the same way.
* `RootPairing.Hom.existsUnique_extendedAffineWeylGroupMap_eq`: **lifting**. The lifts of `g`
  correspond to the cocharacters of `Q` which map to `g 0`.
* `RootPairing.Hom.extendedAffineWeylGroupMap_eq_one_iff`: the kernel consists of the translations
  by the kernel of the map of cocharacters.

## References

* T. Haines and M. Rapoport, *On parahoric subgroups*, appendix to G. Pappas and M. Rapoport,
  *Twisted loop groups and their affine flag varieties*, Adv. Math. 219 (2008), 118–198 (the
  Iwahori–Weyl group).
-/

public section

open Function Set

namespace RootPairing.Hom

variable {ι ι₂ ι₃ M N M₂ N₂ M₃ N₃ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] [AddCommGroup M₃] [AddCommGroup N₃] {P : RootPairing ι ℤ M N}
  {Q : RootPairing ι₂ ℤ M₂ N₂} {S : RootPairing ι₃ ℤ M₃ N₃} [Finite ι] (f : P.Hom Q)

/-! ### Comparison of the Weyl groups -/

omit [Finite ι] in
/-- For every element `w` of the Weyl group of `Q`, acting on cocharacters, there is an element `v`
of the Weyl group of `P` such that the coweight map intertwines `w` and `v`. -/
theorem exists_mem_closure_range_coreflection_apply_coweightMap {w : N₂ ≃ₗ[ℤ] N₂}
    (hw : w ∈ Subgroup.closure (range Q.coreflection)) :
    ∃ v ∈ Subgroup.closure (range P.coreflection),
      ∀ y, v (f.coweightMap y) = f.coweightMap (w y) := by
  induction hw using Subgroup.closure_induction'' with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    refine ⟨P.coreflection (f.indexEquiv.symm i), Subgroup.subset_closure ⟨_, rfl⟩, fun y ↦ ?_⟩
    simpa [coreflection_eq_flip_reflection] using (f.flip.weightMap_reflection i y).symm
  | inv_mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    refine ⟨P.coreflection (f.indexEquiv.symm i), Subgroup.subset_closure ⟨_, rfl⟩, fun y ↦ ?_⟩
    simpa [coreflection_eq_flip_reflection] using (f.flip.weightMap_reflection i y).symm
  | one => exact ⟨1, one_mem _, fun y ↦ rfl⟩
  | mul w₁ w₂ _ _ h₁ h₂ =>
    obtain ⟨v₁, hv₁, h₁⟩ := h₁
    obtain ⟨v₂, hv₂, h₂⟩ := h₂
    exact ⟨v₁ * v₂, mul_mem hv₁ hv₂, fun y ↦ by simp [h₁, h₂]⟩

omit [Finite ι] in
/-- For every element `v` of the Weyl group of `P`, acting on cocharacters, there is an element `w`
of the Weyl group of `Q` such that the coweight map intertwines `w` and `v`. -/
theorem exists_mem_closure_range_coreflection_coweightMap_apply {v : N ≃ₗ[ℤ] N}
    (hv : v ∈ Subgroup.closure (range P.coreflection)) :
    ∃ w ∈ Subgroup.closure (range Q.coreflection),
      ∀ y, v (f.coweightMap y) = f.coweightMap (w y) := by
  induction hv using Subgroup.closure_induction'' with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    refine ⟨Q.coreflection (f.indexEquiv i), Subgroup.subset_closure ⟨_, rfl⟩, fun y ↦ ?_⟩
    simpa [coreflection_eq_flip_reflection] using
      (f.flip.weightMap_reflection (f.indexEquiv i) y).symm
  | inv_mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    refine ⟨Q.coreflection (f.indexEquiv i), Subgroup.subset_closure ⟨_, rfl⟩, fun y ↦ ?_⟩
    simpa [coreflection_eq_flip_reflection] using
      (f.flip.weightMap_reflection (f.indexEquiv i) y).symm
  | one => exact ⟨1, one_mem _, fun y ↦ rfl⟩
  | mul v₁ v₂ _ _ h₁ h₂ =>
    obtain ⟨w₁, hw₁, h₁⟩ := h₁
    obtain ⟨w₂, hw₂, h₂⟩ := h₂
    exact ⟨w₁ * w₂, mul_mem hw₁ hw₂, fun y ↦ by simp [h₁, h₂]⟩

/-! ### The map of Iwahori–Weyl groups -/

/-- An element of `N ⋊ W(P)` is determined by its values on the cocharacters which come from `Q`,
since these include the coroots. -/
theorem eq_of_forall_apply_coweightMap_eq {g h : P.extendedAffineWeylGroup}
    (hgh : ∀ y, g.val (f.coweightMap y) = h.val (f.coweightMap y)) : g = h := by
  cases nonempty_fintype ι
  have hu (y : N₂) : (h⁻¹ * g).val (f.coweightMap y) = f.coweightMap y := by
    simp [AffineEquiv.mul_def, hgh, AffineEquiv.inv_def]
  have h0 : (h⁻¹ * g).val 0 = 0 := by simpa using hu 0
  obtain ⟨w, hw⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp (h⁻¹ * g).property).1
  have hw1 : w = 1 := weylGroup.eq_one_of_forall_smul_root_eq fun i ↦ by
    have hi := hu (Q.coroot (f.indexEquiv i))
    rw [AffineEquiv.apply_eq_linear_add, h0, add_zero, coroot_coweightMap_apply,
      Equiv.symm_apply_apply, ← hw] at hi
    exact hi
  refine (inv_mul_eq_one.mp (Subtype.ext <| AffineEquiv.ext fun x ↦ ?_)).symm
  rw [AffineEquiv.apply_eq_linear_add, h0, add_zero, ← hw, hw1]
  simp

omit [Finite ι] in
/-- For every element `w` of `N₂ ⋊ W(Q)` there is an element of `N ⋊ W(P)` such that the coweight
map intertwines both. -/
theorem exists_extendedAffineWeylGroup_forall_apply_coweightMap (w : Q.extendedAffineWeylGroup) :
    ∃ g : P.extendedAffineWeylGroup, ∀ y, g.val (f.coweightMap y) = f.coweightMap (w.val y) := by
  obtain ⟨v, hv, h⟩ := f.exists_mem_closure_range_coreflection_apply_coweightMap
    (Q.mem_extendedAffineWeylGroup_iff.mp w.property).1
  refine ⟨P.cocharacterTranslation (.ofAdd (f.coweightMap (w.val 0))) *
    ⟨v.toAffineEquiv, P.toAffineEquiv_mem_extendedAffineWeylGroup hv⟩, fun y ↦ ?_⟩
  simp [h, w.val.apply_eq_linear_add y, add_comm]

/-- **The homomorphism `N₂ ⋊ W(Q) → N ⋊ W(P)` of Iwahori–Weyl groups** induced by a morphism
`f : P.Hom Q` of root data. The image of `w` is the element `g` with `g (f y) = f (w y)` for all
cocharacters `y` of `Q` (`RootPairing.Hom.extendedAffineWeylGroupMap_eq_iff`). -/
noncomputable def extendedAffineWeylGroupMap :
    Q.extendedAffineWeylGroup →* P.extendedAffineWeylGroup :=
  MonoidHom.mk' (fun w ↦ (f.exists_extendedAffineWeylGroup_forall_apply_coweightMap w).choose)
    fun v w ↦ f.eq_of_forall_apply_coweightMap_eq fun y ↦ by
      have h (w) := (f.exists_extendedAffineWeylGroup_forall_apply_coweightMap w).choose_spec
      rw [h, Subgroup.coe_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, AffineEquiv.coe_mul,
        comp_apply, comp_apply, h, h]

/-- The map of cocharacters is equivariant for the map of Iwahori–Weyl groups. -/
@[simp]
theorem extendedAffineWeylGroupMap_apply_coweightMap (w : Q.extendedAffineWeylGroup) (y : N₂) :
    (f.extendedAffineWeylGroupMap w).val (f.coweightMap y) = f.coweightMap (w.val y) :=
  (f.exists_extendedAffineWeylGroup_forall_apply_coweightMap w).choose_spec y

/-- **Characterization of the image of `w`** by its values on the cocharacters which come from
`Q`. -/
theorem extendedAffineWeylGroupMap_eq_iff {w : Q.extendedAffineWeylGroup}
    {g : P.extendedAffineWeylGroup} : f.extendedAffineWeylGroupMap w = g ↔
      ∀ y, g.val (f.coweightMap y) = f.coweightMap (w.val y) :=
  ⟨by rintro rfl; simp, fun h ↦ f.eq_of_forall_apply_coweightMap_eq fun y ↦ by simp [h]⟩

/-- The translation part of the image of `w` is the image of the translation part of `w`. -/
@[simp]
theorem extendedAffineWeylGroupMap_apply_zero (w : Q.extendedAffineWeylGroup) :
    (f.extendedAffineWeylGroupMap w).val 0 = f.coweightMap (w.val 0) := by
  simpa using f.extendedAffineWeylGroupMap_apply_coweightMap w 0

/-- The map of cocharacters is equivariant for the linear parts of `w` and its image. -/
@[simp]
theorem linear_extendedAffineWeylGroupMap_apply_coweightMap (w : Q.extendedAffineWeylGroup)
    (y : N₂) : (f.extendedAffineWeylGroupMap w).val.linear (f.coweightMap y) =
      f.coweightMap (w.val.linear y) := by
  have h := f.extendedAffineWeylGroupMap_apply_coweightMap w y
  rwa [AffineEquiv.apply_eq_linear_add, w.val.apply_eq_linear_add, map_add,
    extendedAffineWeylGroupMap_apply_zero, add_left_inj] at h

/-- The translation by `y` goes to the translation by the image of `y`. -/
@[simp]
theorem extendedAffineWeylGroupMap_cocharacterTranslation (y : Multiplicative N₂) :
    f.extendedAffineWeylGroupMap (Q.cocharacterTranslation y) =
      P.cocharacterTranslation (.ofAdd (f.coweightMap y.toAdd)) :=
  f.extendedAffineWeylGroupMap_eq_iff.mpr fun z ↦ by simp

variable (P) in
/-- The identity of a root datum induces the identity of its Iwahori–Weyl group. -/
@[simp]
theorem extendedAffineWeylGroupMap_id :
    (Hom.id P).extendedAffineWeylGroupMap = MonoidHom.id _ :=
  MonoidHom.ext fun w ↦ (Hom.id P).extendedAffineWeylGroupMap_eq_iff.mpr fun y ↦ by simp

/-- **Functoriality**: a composite of morphisms induces the composite of the maps of Iwahori–Weyl
groups, in the opposite order. -/
theorem extendedAffineWeylGroupMap_comp [Finite ι₂] (g : Q.Hom S) :
    (g.comp f).extendedAffineWeylGroupMap =
      f.extendedAffineWeylGroupMap.comp g.extendedAffineWeylGroupMap :=
  MonoidHom.ext fun w ↦ (g.comp f).extendedAffineWeylGroupMap_eq_iff.mpr fun y ↦ by simp

/-- **Equivariance**: if the map of cocharacters intertwines the automorphisms `g'` of `Q` and `g`
of `P`, then the map of Iwahori–Weyl groups intertwines the conjugation actions of `g'` and `g`. -/
theorem extendedAffineWeylGroupMap_conjExtendedAffineWeylGroup {g : P.Aut} {g' : Q.Aut}
    (hg : ∀ y, f.coweightMap (g'.coweightEquiv.symm y) = g.coweightEquiv.symm (f.coweightMap y))
    (w : Q.extendedAffineWeylGroup) :
    f.extendedAffineWeylGroupMap (Q.conjExtendedAffineWeylGroup g' w) =
      P.conjExtendedAffineWeylGroup g (f.extendedAffineWeylGroupMap w) :=
  f.extendedAffineWeylGroupMap_eq_iff.mpr fun y ↦ by
    obtain ⟨y, rfl⟩ := g'.coweightEquiv.symm.surjective y
    rw [conjExtendedAffineWeylGroup_apply_coweightEquiv_symm, hg, hg,
      conjExtendedAffineWeylGroup_apply_coweightEquiv_symm,
      extendedAffineWeylGroupMap_apply_coweightMap]

/-- **An element and its image permute the roots in the same way**, under the bijection of roots
given by `f`. -/
theorem indexEquiv_weylGroupToPerm_extendedAffineWeylGroupMap (w : Q.extendedAffineWeylGroup)
    (i : ι) :
    f.indexEquiv (P.weylGroupToPerm
        (P.extendedAffineWeylGroupToWeylGroup (f.extendedAffineWeylGroupMap w)) i) =
      Q.weylGroupToPerm (Q.extendedAffineWeylGroupToWeylGroup w) (f.indexEquiv i) := by
  obtain ⟨j, rfl⟩ := (P.weylGroupToPerm
    (P.extendedAffineWeylGroupToWeylGroup (f.extendedAffineWeylGroupMap w))).symm.surjective i
  rw [Equiv.apply_symm_apply, ← Equiv.symm_apply_eq]
  refine Q.root.injective (Q.toPerfPair.injective <| LinearMap.ext fun y ↦ ?_)
  -- Compare the values of `α_j` at `w y` and at its image.
  have hf (i : ι) (y : N₂) : P.root' i (f.coweightMap y) = Q.root' (f.indexEquiv i) y := by
    simpa using f.flip.coroot'_weightMap (f.indexEquiv i) y
  have h := Q.root'_linear_extendedAffineWeylGroup w (f.indexEquiv j) y
  rw [← hf, ← f.linear_extendedAffineWeylGroupMap_apply_coweightMap,
    root'_linear_extendedAffineWeylGroup, hf] at h
  exact h.symm

/-! ### Kernel and lifting -/

/-- **The kernel** of the map of Iwahori–Weyl groups consists of the translations by the kernel of
the map of cocharacters. -/
theorem extendedAffineWeylGroupMap_eq_one_iff {w : Q.extendedAffineWeylGroup} :
    f.extendedAffineWeylGroupMap w = 1 ↔
      ∃ y, f.coweightMap y = 0 ∧ Q.cocharacterTranslation (.ofAdd y) = w := by
  refine ⟨fun h ↦ ⟨w.val 0, by rw [← extendedAffineWeylGroupMap_apply_zero, h]; simp, ?_⟩, ?_⟩
  · have := Fintype.ofFinite ι
    have := Fintype.ofEquiv ι f.indexEquiv
    have hw : Q.extendedAffineWeylGroupToWeylGroup w = 1 :=
      weylGroup.eq_one_of_forall_smul_root_eq fun i ↦ by
        obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
        have hi := f.indexEquiv_weylGroupToPerm_extendedAffineWeylGroupMap w i
        rw [h, map_one, map_one] at hi
        rw [Subgroup.smul_def, ← Equiv.root_indexEquiv_eq_smul]
        exact congrArg _ hi.symm
    refine Subtype.ext <| AffineEquiv.ext fun y ↦ ?_
    simp [w.val.apply_eq_linear_add y, Q.extendedAffineWeylGroupToWeylGroup_eq_one_iff.mp hw,
      add_comm]
  · rintro ⟨y, hy, rfl⟩
    simp [hy]

/-- **Lifting elements of the Iwahori–Weyl group.** For each cocharacter `y` of `Q` which maps to
the translation part of `g`, there is exactly one lift of `g` with translation part `y`. -/
theorem existsUnique_extendedAffineWeylGroupMap_eq {g : P.extendedAffineWeylGroup} {y : N₂}
    (hy : f.coweightMap y = g.val 0) :
    ∃! w, f.extendedAffineWeylGroupMap w = g ∧ w.val 0 = y := by
  obtain ⟨w, hw, h⟩ := f.exists_mem_closure_range_coreflection_coweightMap_apply
    (P.mem_extendedAffineWeylGroup_iff.mp g.property).1
  refine existsUnique_of_exists_of_unique ⟨Q.cocharacterTranslation (.ofAdd y) *
    ⟨w.toAffineEquiv, Q.toAffineEquiv_mem_extendedAffineWeylGroup hw⟩,
    f.extendedAffineWeylGroupMap_eq_iff.mpr fun z ↦ ?_, by simp⟩ fun u v hu hv ↦ ?_
  · rw [g.val.apply_eq_linear_add, ← hy, h]
    simp [add_comm]
  · obtain ⟨z, -, hz⟩ := f.extendedAffineWeylGroupMap_eq_one_iff (w := u * v⁻¹) |>.mp <| by
      rw [map_mul, map_inv, hu.1, hv.1, mul_inv_cancel]
    rw [eq_mul_inv_iff_mul_eq] at hz
    have h0 := congr(($hz).val 0)
    rw [hu.2, Subgroup.coe_mul, AffineEquiv.coe_mul, comp_apply, hv.2] at h0
    obtain rfl : z = 0 := by simpa using h0
    rw [← hz, ofAdd_zero, map_one, one_mul]

/-- An element lifts to `N₂ ⋊ W(Q)` exactly when its translation part lifts to a cocharacter of
`Q`. -/
theorem mem_range_extendedAffineWeylGroupMap_iff {g : P.extendedAffineWeylGroup} :
    g ∈ f.extendedAffineWeylGroupMap.range ↔ g.val 0 ∈ range f.coweightMap := by
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.val 0, by simp⟩
  · obtain ⟨w, hw, -⟩ := (f.existsUnique_extendedAffineWeylGroupMap_eq hy).exists
    exact ⟨w, hw⟩

/-- The map of Iwahori–Weyl groups is injective exactly when the map of cocharacters is. -/
theorem extendedAffineWeylGroupMap_injective_iff :
    Injective f.extendedAffineWeylGroupMap ↔ Injective f.coweightMap := by
  rw [injective_iff_map_eq_one, injective_iff_map_eq_zero]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · have h1 := h _ (f.extendedAffineWeylGroupMap_eq_one_iff.mpr ⟨y, hy, rfl⟩)
    simpa using congr(($h1).val 0)
  · obtain ⟨y, hy, rfl⟩ := f.extendedAffineWeylGroupMap_eq_one_iff.mp hw
    rw [h y hy, ofAdd_zero, map_one]

/-- The map of Iwahori–Weyl groups is surjective exactly when the map of cocharacters is, for
example for a z-extension. -/
theorem extendedAffineWeylGroupMap_surjective_iff :
    Surjective f.extendedAffineWeylGroupMap ↔ Surjective f.coweightMap := by
  refine ⟨fun h x ↦ ?_, fun h g ↦ f.mem_range_extendedAffineWeylGroupMap_iff.mpr (h _)⟩
  obtain ⟨w, hw⟩ := h (P.cocharacterTranslation (.ofAdd x))
  simpa [hw] using f.mem_range_extendedAffineWeylGroupMap_iff.mp ⟨w, rfl⟩

end RootPairing.Hom
