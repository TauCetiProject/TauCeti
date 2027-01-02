/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Index

import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic.Group

/-!
# Basic operations on group extensions

This file provides operations on an existing group extension.

## Main definitions and results

* `MonoidHom.toGroupExtension_conjAct_inr`: conjugation by the canonical lift gives
  the specified action on the kernel.

* `GroupExtension.card_fiber_rightHom`: every fiber of the projection has the cardinality of the
  kernel term.
* `GroupExtension.rightHom_eq_one_iff`: an element of the total group projects to `1` exactly
  when it comes from the kernel term.
* `GroupExtension.index_range_inl`: the image of the kernel term has index the cardinality of the
  quotient term, and `GroupExtension.finiteIndex_range_inl`: it has finite index if the quotient
  term is finite.
* `GroupExtension.exists_eq_inl_mul_of_rightHom_eq`: elements with the same image in the quotient
  term differ by an element of the kernel term.
* `GroupExtension.exists_inl_mul_eq`: for a function into the extension that is surjective on the
  quotient term, each element is a product of a kernel element and a value of the function.
* `GroupExtension.mul_inv_eq_of_rightHom_eq`: the quotient of two homomorphisms agreeing on the
  kernel is constant on each fibre of the projection.
* `GroupExtension.apply_smul_eq_of_rightHom_eq`: a function invariant under the kernel takes
  the same value after actions of elements with the same image in the quotient.
* `GroupExtension.Section.mk_section_bijective`: the values of a section represent the cosets of
  the image of the kernel term.
* `GroupExtension.inl_surjective`: if the quotient term is trivial, the inclusion of the kernel
  term is surjective.
* `GroupExtension.inlEquivOfSubsingleton`: a trivial quotient makes the inclusion an isomorphism.
* `GroupExtension.relabelKer`: relabels the kernel term of a group extension.
* `GroupExtension.relabelQuotient`: relabels the quotient term of a group extension.
* `GroupExtension.relabel`: relabels both the kernel and quotient terms of a group extension.
* `GroupExtension.relabelEquivOfMulEquiv`: packages compatible multiplicative equivalences on all
  three terms of two extensions into a `GroupExtension.Equiv` after relabelling.
* `GroupExtension.Section.monoidHomComp`: transports a section along a homomorphism of extensions
  over the identity of the quotient group.
* `GroupExtension.range_eq_comap_range_of_comp_inl_eq`: the image of a homomorphism of extensions
  that is surjective on the kernel terms is the inverse image of its image in the quotient group.
* `GroupExtension.surjective_of_comp_inl_eq`: a homomorphism of extensions over the identity of
  the quotient group is surjective as soon as it is surjective on the kernel terms.
* `GroupExtension.injective_of_comp_inl_eq`: a homomorphism of extensions is injective as soon as it
  is injective on the kernel terms and on the quotient groups.
* `GroupExtension.InducesAction`: the extension conjugates its kernel by a given action of the
  quotient group.
* `GroupExtension.inducesAction_iff_smul_eq_self`: a central extension induces exactly the trivial
  action, and `GroupExtension.InducesAction.range_inl_le_center_iff`: an extension inducing an
  action is central exactly when that action is trivial.
* `MonoidHom.existsUnique_eq_mul_of_comp_eq`: two homomorphisms that agree modulo a central kernel
  differ by a unique homomorphism to the kernel.

The relabelling and homomorphism constructions are mirrored for additive groups by `to_additive`.
Central extensions with commutative kernel also admit character twists, a homomorphism
`GroupExtension.characterTwist : (G →* M) →* MulAut E` preserved by equivalences of extensions.
-/

public section

universe u v w

namespace GroupExtension

variable {N : Type u} {E : Type v} {G : Type w} [Group N] [Group E] [Group G]

/-- An element of the total group projects to `1` exactly when it comes from the kernel. -/
@[to_additive /-- An element of the total group projects to `0` exactly when it comes from the
kernel. -/]
theorem rightHom_eq_one_iff (S : GroupExtension N E G) {e : E} :
    S.rightHom e = 1 ↔ ∃ n, S.inl n = e := by
  rw [← MonoidHom.mem_ker, ← S.range_inl_eq_ker_rightHom, MonoidHom.mem_range]

/-- Elements of two extensions with the same image in the quotient belong to their respective
kernel images simultaneously. -/
theorem mem_range_inl_iff_of_rightHom_eq {M E' : Type*} [Group M] [Group E']
    (S : GroupExtension N E G) (S' : GroupExtension M E' G) {x : E} {y : E'}
    (h : S.rightHom x = S'.rightHom y) :
    x ∈ S.inl.range ↔ y ∈ S'.inl.range := by
  rw [S.range_inl_eq_ker_rightHom, S'.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    MonoidHom.mem_ker, h]

/-- Evaluating the underlying section of a splitting agrees with evaluating the splitting. -/
@[simp]
theorem Splitting.toSection_apply {S : GroupExtension N E G} (s : S.Splitting) (g : G) :
    s.toSection g = s g := (rfl)

/-- Inclusion of the kernel intertwines the specified action with conjugation by `s`. -/
theorem Splitting.inl_smul {S : GroupExtension N E G} [SMul G N] (s : S.Splitting)
    (hact : ∀ g n, g • n = S.conjAct (s g) n) (g : G) (n : N) :
    S.inl (g • n) = s g * S.inl n * (s g)⁻¹ := by
  rw [hact, GroupExtension.inl_conjAct_comm]

/-- Every fiber of the projection in a group extension has the cardinality of its kernel term. -/
@[to_additive
  /-- Every fiber of the projection in an additive group extension has the cardinality of its
  kernel term. -/]
theorem card_fiber_rightHom (S : GroupExtension N E G) (g : G) :
    Nat.card (S.rightHom ⁻¹' {g}) = Nat.card N := by
  calc
    Nat.card (S.rightHom ⁻¹' {g}) = Nat.card S.rightHom.ker :=
      Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective S.rightHom_surjective g)
    _ = Nat.card S.inl.range := by rw [S.range_inl_eq_ker_rightHom]
    _ = Nat.card N :=
      (Nat.card_congr (Equiv.ofInjective S.inl S.inl_injective)).symm

/-- The image of the kernel term of a group extension has index the cardinality of the quotient
term. -/
@[to_additive
  /-- The image of the kernel term of an additive group extension has index the cardinality of the
  quotient term. -/]
theorem index_range_inl (S : GroupExtension N E G) : S.inl.range.index = Nat.card G := by
  rw [S.range_inl_eq_ker_rightHom, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ S.rightHom_surjective, Subgroup.card_top]

/-- If the quotient term of a group extension is finite, the image of the kernel term has finite
index. -/
@[to_additive
  /-- If the quotient term of an additive group extension is finite, the image of the kernel term
  has finite index. -/]
theorem finiteIndex_range_inl (S : GroupExtension N E G) [Finite G] : S.inl.range.FiniteIndex :=
  ⟨by rw [S.index_range_inl]; exact Nat.card_pos.ne'⟩

/-- Two elements of a group extension with the same image in the quotient term differ by an element
of the kernel term on the left. -/
@[to_additive
  /-- Two elements of an additive group extension with the same image in the quotient term differ
  by an element of the kernel term on the left. -/]
theorem exists_eq_inl_mul_of_rightHom_eq (S : GroupExtension N E G) {e e' : E}
    (h : S.rightHom e = S.rightHom e') : ∃ n, e = S.inl n * e' := by
  obtain ⟨n, hn⟩ : e * e'⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩

/-- If a function into a group extension is surjective on the quotient term, then every element of
the extension is a product of an element of the kernel term and a value of the function. -/
@[to_additive
  /-- If a function into an additive group extension is surjective on the quotient term, then every
  element of the extension is a sum of an element of the kernel term and a value of the
  function. -/]
theorem exists_inl_mul_eq (S : GroupExtension N E G) {X : Type*} (f : X → E)
    (h : Function.Surjective (S.rightHom ∘ f)) (e : E) : ∃ (n : N) (x : X), S.inl n * f x = e := by
  obtain ⟨x, hx⟩ := h (S.rightHom e)
  obtain ⟨n, hn⟩ := S.exists_eq_inl_mul_of_rightHom_eq (e := e) (e' := f x) hx.symm
  exact ⟨n, x, hn.symm⟩

/-- If two homomorphisms agree on the kernel of an extension, their pointwise quotient
is constant on each fibre of the projection. -/
theorem mul_inv_eq_of_rightHom_eq {E' : Type*} [Group E'] (S : GroupExtension N E G)
    {e e' : E →* E'} (he : ∀ m, e (S.inl m) = e' (S.inl m))
    {x y : E} (h : S.rightHom x = S.rightHom y) :
    e' x * (e x)⁻¹ = e' y * (e y)⁻¹ := by
  obtain ⟨n, hn⟩ := S.exists_eq_inl_mul_of_rightHom_eq
    (e := x⁻¹) (e' := y⁻¹) (by rw [map_inv, map_inv, h])
  obtain rfl : x = y * S.inl n⁻¹ := by rw [← inv_inv x, hn, mul_inv_rev, inv_inv, map_inv]
  rw [map_mul, map_mul, he]
  group

/-- If `f` is invariant under the kernel action, then `f (x • a)` depends only on the image of
`x` in the quotient. -/
theorem apply_smul_eq_of_rightHom_eq {A B : Type*} [MulAction E A]
    (S : GroupExtension N E G) (f : A → B) (hf : ∀ (n : N) (a : A), f (S.inl n • a) = f a)
    {x y : E} (h : S.rightHom x = S.rightHom y) (a : A) :
    f (x • a) = f (y • a) := by
  obtain ⟨n, rfl⟩ := S.exists_eq_inl_mul_of_rightHom_eq h
  rw [mul_smul, hf]

/-- The values of a section represent the cosets of the image of the kernel term. -/
@[to_additive
  /-- The values of a section represent the cosets of the image of the kernel term. -/]
theorem Section.mk_section_bijective {S : GroupExtension N E G} (σ : S.Section) :
    Function.Bijective fun g ↦ ((σ g : E) : E ⧸ S.inl.range) := by
  refine (Function.Bijective.of_comp_iff' S.quotientRangeInlEquivRight.bijective _).1 ?_
  convert Function.bijective_id
  ext g
  simp [quotientRangeInlEquivRight]

/-- If the quotient term of a group extension is trivial, the inclusion of the kernel term is
surjective. -/
@[to_additive
  /-- If the quotient term of an additive group extension is trivial, the inclusion of the kernel
  term is surjective. -/]
theorem inl_surjective (S : GroupExtension N E G) [Subsingleton G] : Function.Surjective S.inl :=
  fun w ↦ by
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _

section SubsingletonQuotient

variable (S : GroupExtension N E G) [Subsingleton G]

/-- With trivial quotient the inclusion identifies the kernel with the total group. -/
@[to_additive
  /-- For a trivial quotient the inclusion identifies the kernel with the total additive group. -/]
noncomputable def inlEquivOfSubsingleton : N ≃* E :=
  MulEquiv.ofBijective S.inl ⟨S.inl_injective, S.inl_surjective⟩

/-- The forward map is the original inclusion. -/
@[to_additive (attr := simp)
  /-- The forward map is the inclusion of the additive kernel. -/]
lemma inlEquivOfSubsingleton_apply (n : N) : S.inlEquivOfSubsingleton n = S.inl n := (rfl)

/-- The inclusion takes the inverse image of an element back to that element. -/
@[to_additive (attr := simp)
  /-- The additive inclusion takes the inverse image back to the original element. -/]
lemma inl_inlEquivOfSubsingleton_symm (e : E) :
    S.inl (S.inlEquivOfSubsingleton.symm e) = e := by
  rw [← inlEquivOfSubsingleton_apply, MulEquiv.apply_symm_apply]

/-- The inverse equivalence recovers an element of the kernel from its inclusion. -/
@[to_additive (attr := simp)
  /-- The inverse additive equivalence recovers a kernel element from its inclusion. -/]
lemma inlEquivOfSubsingleton_symm_inl (n : N) :
    S.inlEquivOfSubsingleton.symm (S.inl n) = n := by
  rw [← inlEquivOfSubsingleton_apply, MulEquiv.symm_apply_apply]

end SubsingletonQuotient

/-- Relabel the kernel term of a group extension along a multiplicative equivalence. -/
@[to_additive /-- Relabel the kernel term of an additive group extension along an additive
equivalence. -/]
def relabelKer (S : GroupExtension N E G) {N' : Type*} [Group N'] (e : N' ≃* N) :
    GroupExtension N' E G where
  inl := S.inl.comp e.toMonoidHom
  rightHom := S.rightHom
  inl_injective := S.inl_injective.comp e.injective
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.range_comp, MulEquiv.toMonoidHom_eq_coe, e.range_eq_top,
      ← MonoidHom.range_eq_map, S.range_inl_eq_ker_rightHom]
  rightHom_surjective := S.rightHom_surjective

/-- The inclusion of `S.relabelKer e` is the original inclusion after `e`. -/
@[to_additive (attr := simp)
  /-- The inclusion of `S.relabelKer e` is the original inclusion after `e`. -/]
theorem relabelKer_inl (S : GroupExtension N E G) {N' : Type*} [Group N'] (e : N' ≃* N) :
    (S.relabelKer e).inl = S.inl.comp e.toMonoidHom :=
  (rfl)

/-- Relabelling the kernel does not change the projection. -/
@[to_additive (attr := simp) /-- Relabelling the kernel does not change the projection. -/]
theorem relabelKer_rightHom (S : GroupExtension N E G) {N' : Type*} [Group N'] (e : N' ≃* N) :
    (S.relabelKer e).rightHom = S.rightHom :=
  (rfl)

/-- Relabel the quotient term of a group extension along a multiplicative equivalence. -/
@[to_additive /-- Relabel the quotient term of an additive group extension along an additive
equivalence. -/]
def relabelQuotient (S : GroupExtension N E G) {G' : Type*} [Group G'] (e : G ≃* G') :
    GroupExtension N E G' where
  inl := S.inl
  rightHom := e.toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by
    rw [S.range_inl_eq_ker_rightHom,
      MonoidHom.ker_comp_of_injective S.rightHom e.toMonoidHom e.injective]
  rightHom_surjective := e.surjective.comp S.rightHom_surjective

/-- Relabelling the quotient preserves the inclusion of the kernel. -/
@[to_additive (attr := simp) /-- Relabelling the quotient preserves the inclusion of the
kernel. -/]
theorem relabelQuotient_inl (S : GroupExtension N E G) {G' : Type*} [Group G'] (e : G ≃* G') :
    (S.relabelQuotient e).inl = S.inl :=
  (rfl)

/-- The projection of a relabelled extension is its original projection followed by the
quotient equivalence. -/
@[to_additive (attr := simp) /-- The projection of a relabelled extension is its original
projection followed by the quotient equivalence. -/]
theorem relabelQuotient_rightHom (S : GroupExtension N E G) {G' : Type*} [Group G']
    (e : G ≃* G') :
    (S.relabelQuotient e).rightHom = e.toMonoidHom.comp S.rightHom :=
  (rfl)

/-- Relabel both the kernel and quotient terms of a group extension along multiplicative
equivalences. The middle group is unchanged. -/
@[to_additive
  /-- Relabel both the kernel and quotient terms of an additive group extension along additive
  equivalences. The middle group is unchanged. -/]
def relabel (S : GroupExtension N E G) {N' G' : Type*} [Group N'] [Group G']
    (eN : N' ≃* N) (eG : G ≃* G') : GroupExtension N' E G' :=
  (S.relabelKer eN).relabelQuotient eG

/-- The inclusion of a relabelled extension is the original inclusion after the kernel
equivalence. -/
@[to_additive (attr := simp) /-- The inclusion of a relabelled additive extension is the original
inclusion after the kernel equivalence. -/]
theorem relabel_inl (S : GroupExtension N E G) {N' G' : Type*} [Group N'] [Group G']
    (eN : N' ≃* N) (eG : G ≃* G') :
    (S.relabel eN eG).inl = S.inl.comp eN.toMonoidHom :=
  (rfl)

/-- The projection of a relabelled extension is the quotient equivalence after the original
projection. -/
@[to_additive (attr := simp) /-- The projection of a relabelled additive extension is the quotient
equivalence after the original projection. -/]
theorem relabel_rightHom (S : GroupExtension N E G) {N' G' : Type*} [Group N'] [Group G']
    (eN : N' ≃* N) (eG : G ≃* G') :
    (S.relabel eN eG).rightHom = eG.toMonoidHom.comp S.rightHom :=
  (rfl)

/-- Relabelling the quotient does not change conjugation on the kernel. -/
@[simp]
theorem _root_.TauCeti.GroupExtension.relabelQuotient_conjAct {S : GroupExtension N E G}
    {H : Type*} [Group H] (e : G ≃* H) :
    (S.relabelQuotient e).conjAct = S.conjAct := by
  ext x m
  apply S.inl_injective
  rw [← GroupExtension.relabelQuotient_inl S e, GroupExtension.inl_conjAct_comm,
    GroupExtension.relabelQuotient_inl, GroupExtension.inl_conjAct_comm]

/-- Compatible multiplicative equivalences `(eN, eE, eG)` between all three terms of two group
extensions define an equivalence `(S.relabel eN.symm eG).Equiv S'` with fixed kernel `N'` and
quotient `G'`. -/
@[to_additive
  /-- Compatible additive equivalences `(eN, eE, eG)` between all three terms of two additive group
  extensions define an equivalence `(S.relabel eN.symm eG).Equiv S'` with fixed kernel `N'` and
  quotient `G'`. -/]
def relabelEquivOfMulEquiv (S : GroupExtension N E G) {N' E' G' : Type*} [Group N'] [Group E']
    [Group G'] (S' : GroupExtension N' E' G') (eN : N ≃* N') (eE : E ≃* E') (eG : G ≃* G')
    (hinl : eE.toMonoidHom.comp S.inl = S'.inl.comp eN.toMonoidHom)
    (hright : S'.rightHom.comp eE.toMonoidHom = eG.toMonoidHom.comp S.rightHom) :
    (S.relabel eN.symm eG).Equiv S' where
  toMulEquiv := eE
  inl_comm := by
    ext n'
    have h := DFunLike.congr_fun hinl (eN.symm n')
    simpa only [relabel_inl, Function.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, eN.apply_symm_apply] using h
  rightHom_comm := by
    ext x
    simpa only [relabel_rightHom, Function.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom] using DFunLike.congr_fun hright x

@[to_additive (attr := simp)]
theorem relabelEquivOfMulEquiv_apply (S : GroupExtension N E G) {N' E' G' : Type*} [Group N']
    [Group E'] [Group G'] (S' : GroupExtension N' E' G') (eN : N ≃* N') (eE : E ≃* E')
    (eG : G ≃* G') (hinl : eE.toMonoidHom.comp S.inl = S'.inl.comp eN.toMonoidHom)
    (hright : S'.rightHom.comp eE.toMonoidHom = eG.toMonoidHom.comp S.rightHom) (x : E) :
    S.relabelEquivOfMulEquiv S' eN eE eG hinl hright x = eE x :=
  (rfl)

@[to_additive (attr := simp)]
theorem relabelEquivOfMulEquiv_symm_apply (S : GroupExtension N E G) {N' E' G' : Type*} [Group N']
    [Group E'] [Group G'] (S' : GroupExtension N' E' G') (eN : N ≃* N') (eE : E ≃* E')
    (eG : G ≃* G') (hinl : eE.toMonoidHom.comp S.inl = S'.inl.comp eN.toMonoidHom)
    (hright : S'.rightHom.comp eE.toMonoidHom = eG.toMonoidHom.comp S.rightHom) (y : E') :
    (S.relabelEquivOfMulEquiv S' eN eE eG hinl hright).symm y = eE.symm y :=
  (rfl)

section Hom

variable {N' : Type*} {E' : Type*} [Group N'] [Group E'] {S : GroupExtension N E G}
  {S' : GroupExtension N' E' G}

/-- Transport a section of an extension along a homomorphism `φ` of extensions over the identity
of the quotient group: `φ ∘ σ` is a section of the target extension. The kernel terms of the two
extensions may differ; for an equivalence of extensions with the same kernel this is
`GroupExtension.Section.equivComp`. -/
@[to_additive
  /-- Transport a section of an additive extension along a homomorphism `φ` of extensions over the
  identity of the quotient group: `φ ∘ σ` is a section of the target extension. The kernel terms of
  the two extensions may differ; for an equivalence of extensions with the same kernel this is
  `AddGroupExtension.Section.equivComp`. -/]
def Section.monoidHomComp (σ : S.Section) (φ : E →* E')
    (hright : S'.rightHom.comp φ = S.rightHom) : S'.Section where
  toFun g := φ (σ g)
  rightInverse_rightHom g := by
    rw [← MonoidHom.comp_apply, hright, Section.rightHom_section]

@[to_additive (attr := simp)]
theorem Section.monoidHomComp_apply (σ : S.Section) (φ : E →* E')
    (hright : S'.rightHom.comp φ = S.rightHom) (g : G) :
    σ.monoidHomComp φ hright g = φ (σ g) :=
  (rfl)

/-- A homomorphism `φ` of extensions inducing `β` on the quotient groups sends the value of a
section at `g` to an element lying over `β g`. -/
@[to_additive
  /-- A homomorphism `φ` of additive extensions inducing `β` on the quotient groups sends the value
  of a section at `g` to an element lying over `β g`. -/]
theorem Section.rightHom_map_section {G' : Type*} [Group G'] {S' : GroupExtension N' E' G'}
    (σ : S.Section) (φ : E →* E') (β : G →* G') (hright : S'.rightHom.comp φ = β.comp S.rightHom)
    (g : G) : S'.rightHom (φ (σ g)) = β g := by
  rw [← MonoidHom.comp_apply, hright, MonoidHom.comp_apply, Section.rightHom_section]

/-- **The image of a homomorphism of extensions** that is surjective on the kernel terms is the
inverse image of the image of the homomorphism `β` of the quotient groups. -/
@[to_additive
  /-- **The image of a homomorphism of additive extensions** that is surjective on the kernel terms
  is the inverse image of the image of the homomorphism `β` of the quotient groups. -/]
theorem range_eq_comap_range_of_comp_inl_eq {G' : Type*} [Group G'] {S' : GroupExtension N' E' G'}
    (f : N →* N') (hf : Function.Surjective f) (φ : E →* E') (β : G →* G')
    (hinl : φ.comp S.inl = S'.inl.comp f) (hright : S'.rightHom.comp φ = β.comp S.rightHom) :
    φ.range = β.range.comap S'.rightHom := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨S.rightHom x, (DFunLike.congr_fun hright x).symm⟩
  · rintro ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := S.rightHom_surjective g
    have hker : (φ x)⁻¹ * y ∈ S'.inl.range := by
      rw [S'.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply,
        hright, MonoidHom.comp_apply, hg, inv_mul_cancel]
    obtain ⟨n, hn⟩ := hker
    obtain ⟨m, rfl⟩ := hf n
    refine ⟨x * S.inl m, ?_⟩
    rw [map_mul, ← MonoidHom.comp_apply φ S.inl, hinl, MonoidHom.comp_apply, hn,
      mul_inv_cancel_left]

/-- **A homomorphism of extensions over the identity of the quotient group is surjective as soon
as its restriction `f` to the kernel terms is.** -/
@[to_additive
  /-- **A homomorphism of additive extensions over the identity of the quotient group is surjective
  as soon as its restriction `f` to the kernel terms is.** -/]
theorem surjective_of_comp_inl_eq (f : N →* N') (hf : Function.Surjective f) (φ : E →* E')
    (hinl : φ.comp S.inl = S'.inl.comp f) (hright : S'.rightHom.comp φ = S.rightHom) :
    Function.Surjective φ := by
  rw [← MonoidHom.range_eq_top, range_eq_comap_range_of_comp_inl_eq f hf φ (MonoidHom.id G) hinl
    (hright.trans (MonoidHom.id_comp _).symm), MonoidHom.range_eq_top.2 Function.surjective_id,
    Subgroup.comap_top]

/-- A homomorphism of extensions is injective as soon as the homomorphisms `f` of the kernel terms
and `β` of the quotient groups are. -/
@[to_additive
  /-- A homomorphism of additive extensions is injective as soon as the homomorphisms `f` of the
  kernel terms and `β` of the quotient groups are. -/]
theorem injective_of_comp_inl_eq {G' : Type*} [Group G'] {S' : GroupExtension N' E' G'}
    (f : N →* N') (hf : Function.Injective f) (φ : E →* E') (β : G →* G')
    (hβ : Function.Injective β) (hinl : φ.comp S.inl = S'.inl.comp f)
    (hright : S'.rightHom.comp φ = β.comp S.rightHom) : Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun x hx ↦ ?_
  have h := DFunLike.congr_fun hright x
  rw [MonoidHom.comp_apply, hx, map_one, MonoidHom.comp_apply, eq_comm, map_eq_one_iff β hβ] at h
  obtain ⟨n, rfl⟩ := S.rightHom_eq_one_iff.1 h
  have hn := DFunLike.congr_fun hinl n
  rw [MonoidHom.comp_apply, hx, MonoidHom.comp_apply, eq_comm, map_eq_one_iff _ S'.inl_injective,
    map_eq_one_iff f hf] at hn
  rw [hn, map_one]

end Hom

section Central

variable {M : Type*} [CommGroup M] (S : GroupExtension M E G)
  (hcentral : S.inl.range ≤ Subgroup.center E)

/-- Twisting by a character: `χ` acts on `E` by multiplying each element by its character
value. -/
def characterTwist : (G →* M) →* MulAut E where
  toFun χ :=
    { toFun e := S.inl (χ (S.rightHom e)) * e
      invFun e := S.inl (χ (S.rightHom e))⁻¹ * e
      left_inv e := by simp
      right_inv e := by simp
      map_mul' e f := by
        simp only [map_mul]
        -- the kernel element `S.inl (χ (S.rightHom f))` is central, so it commutes past `e`
        exact ((hcentral ⟨χ (S.rightHom f), rfl⟩).comm e).mul_mul_mul_comm _ _ }
  map_one' := by ext e; simp
  map_mul' χ ψ := by ext e; simp [mul_assoc]

@[simp]
theorem characterTwist_apply (χ : G →* M) (e : E) :
    characterTwist S hcentral χ e = S.inl (χ (S.rightHom e)) * e :=
  (rfl)

@[simp]
theorem characterTwist_symm_apply (χ : G →* M) (e : E) :
    (characterTwist S hcentral χ).symm e = S.inl (χ (S.rightHom e))⁻¹ * e :=
  (rfl)

theorem characterTwist_inl (χ : G →* M) (n : M) :
    characterTwist S hcentral χ (S.inl n) = S.inl n := by
  simp

theorem rightHom_characterTwist (χ : G →* M) (e : E) :
    S.rightHom (characterTwist S hcentral χ e) = S.rightHom e := by
  simp

end Central

namespace Equiv

variable {E' : Type*} [Group E'] {S : GroupExtension N E G} {S' : GroupExtension N E' G}

/-- An equivalence of extensions preserves centrality of the included kernel. -/
@[to_additive
  /-- An equivalence of additive extensions preserves centrality of the included kernel. -/]
theorem inl_range_le_center (F : S.Equiv S') (hcentral : S.inl.range ≤ Subgroup.center E) :
    S'.inl.range ≤ Subgroup.center E' := by
  rintro _ ⟨n, rfl⟩
  rw [← F.map_inl]
  exact MulEquivClass.apply_mem_center F (hcentral ⟨n, rfl⟩)

@[to_additive (attr := simp)]
theorem symm_apply_apply (F : S.Equiv S') (e : E) : F.symm (F e) = e :=
  F.toMulEquiv.symm_apply_apply e

@[to_additive (attr := simp)]
theorem apply_symm_apply (F : S.Equiv S') (e : E') : F (F.symm e) = e :=
  F.toMulEquiv.apply_symm_apply e

@[to_additive (attr := simp)]
theorem symm_symm (F : S.Equiv S') : F.symm.symm = F :=
  rfl

/-- Transport through an extension equivalence preserves each character twist. -/
theorem mulAutCongr_characterTwist {M : Type*} [CommGroup M] {S : GroupExtension M E G}
    {S' : GroupExtension M E' G} (F : S.Equiv S') (hcentral : S.inl.range ≤ Subgroup.center E)
    (χ : G →* M) :
    MulAut.congr F.toMulEquiv (characterTwist S hcentral χ) =
      characterTwist S' (F.inl_range_le_center hcentral) χ := by
  ext e
  simp [MulAut.congr_apply, MulEquiv.trans_apply]

end Equiv

section InducesAction

variable {M : Type*} [Group M] {S : GroupExtension M E G}

/-- **A central extension acts trivially on its kernel**: conjugation by any element of `E` is the
identity automorphism of `M`. -/
theorem conjAct_eq_one_of_le_center (h : S.inl.range ≤ Subgroup.center E) (e : E) :
    S.conjAct e = 1 := by
  ext m
  refine S.inl_injective ?_
  rw [GroupExtension.inl_conjAct_comm, Subgroup.mem_center_iff.1 (h ⟨m, rfl⟩) e,
    mul_inv_cancel_right]
  simp

/-- In a central extension, conjugation fixes the image of every element of the kernel. -/
theorem conj_inl_of_le_center (h : S.inl.range ≤ Subgroup.center E) (m : M) (e : E) :
    e * S.inl m * e⁻¹ = S.inl m :=
  mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.mp (h ⟨m, rfl⟩) e)

variable (S) in
/-- **An extension whose kernel has no nontrivial automorphism is central**: conjugation by an
element of `E` is an automorphism of the kernel, hence the identity. This applies in particular to
every extension with a kernel of order two. -/
theorem range_inl_le_center_of_subsingleton_mulAut [Subsingleton (MulAut M)] :
    S.inl.range ≤ Subgroup.center E := by
  rintro _ ⟨m, rfl⟩
  refine Subgroup.mem_center_iff.2 fun e => ?_
  rw [← mul_inv_eq_iff_eq_mul, ← GroupExtension.inl_conjAct_comm,
    Subsingleton.elim (S.conjAct e) 1, MulAut.one_apply]

variable (S) in
/-- **An automorphism stabilising a kernel without nontrivial automorphisms fixes it pointwise**:
if the kernel of an extension has no nontrivial automorphism, then an automorphism of `E` that maps
the kernel onto itself restricts to the identity on it. This applies in particular to every
extension with a kernel of order two. -/
theorem apply_inl_of_subsingleton_mulAut [Subsingleton (MulAut M)] {α : MulAut E}
    (hα : S.inl.range.map (α : E →* E) = S.inl.range) (m : M) : α (S.inl m) = S.inl m := by
  -- The restriction of `α` to the kernel, as an automorphism `β` of `M`.
  have hf : Function.Injective ((α : E →* E).comp S.inl) := α.injective.comp S.inl_injective
  have hr : ((α : E →* E).comp S.inl).range = S.inl.range := by rw [← MonoidHom.map_range, hα]
  let β : MulAut M := (MonoidHom.ofInjective hf).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective S.inl_injective).symm)
  have h : S.inl (β m) = α (S.inl m) := by
    simp [β, MonoidHom.apply_ofInjective_symm, MonoidHom.ofInjective_apply]
  rw [← h, Subsingleton.elim β 1, MulAut.one_apply]

variable (S) in
/-- The extension `S` conjugates its kernel by the ambient action of `G` on `M`. When the kernel
is abelian, this compatibility lets `TauCeti.GroupExtension.factorSet` bundle the factor set of a
normalized section of `S` as a `TauCeti.FactorSet` for that action. For a central extension it says
the ambient action is trivial. -/
def InducesAction [MulDistribMulAction G M] : Prop :=
  ∀ (e : E) (m : M), S.conjAct e m = S.rightHom e • m

/-- Unfolds `GroupExtension.InducesAction S`: conjugation by each `e : E` acts on the kernel as the
image `S.rightHom e` does. -/
@[simp]
theorem inducesAction_iff [MulDistribMulAction G M] :
    InducesAction S ↔ ∀ (e : E) (m : M), S.conjAct e m = S.rightHom e • m :=
  Iff.rfl

/-- Relabelling both the kernel and the quotient transports the induced action along the two
equivalences, provided they identify the ambient actions. -/
theorem InducesAction.relabel [MulDistribMulAction G M] (hact : InducesAction S)
    {M' G' : Type*} [Group M'] [Group G'] [MulDistribMulAction G' M'] (eM : M' ≃* M)
    (eG : G ≃* G') (hsmul : ∀ (g : G) (m : M'), eM (eG g • m) = g • eM m) :
    InducesAction (S.relabel eM eG) := by
  intro x m
  apply (S.relabel eM eG).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  simp only [GroupExtension.relabel_inl, GroupExtension.relabel_rightHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hsmul]
  rw [← hact x (eM m), GroupExtension.inl_conjAct_comm]

/-- Relabelling the quotient along `e : G ≃* H` preserves `GroupExtension.InducesAction`, provided
the action of `H` on `M`, pulled back along `e`, is the action of `G`. This is
`GroupExtension.InducesAction.relabel` with the identity of the kernel. -/
theorem InducesAction.relabelQuotient [MulDistribMulAction G M]
    (hact : InducesAction S) {H : Type*} [Group H] [MulDistribMulAction H M]
    (e : G ≃* H) (hsmul : ∀ (g : G) (m : M), e g • m = g • m) :
    InducesAction (S.relabelQuotient e) :=
  hact.relabel (MulEquiv.refl M) e hsmul

/-- **A central extension induces exactly the trivial action.** This is the constructor for
`GroupExtension.InducesAction` in the central case: the hypothesis holds if and only if the
ambient action of `G` on `M` is trivial. -/
theorem inducesAction_iff_smul_eq_self [MulDistribMulAction G M]
    (h : S.inl.range ≤ Subgroup.center E) :
    InducesAction S ↔ ∀ (g : G) (m : M), g • m = m := by
  constructor
  · intro hact g m
    obtain ⟨e, rfl⟩ := S.rightHom_surjective g
    rw [← hact e, conjAct_eq_one_of_le_center h e, MulAut.one_apply]
  · intro htriv e m
    rw [conjAct_eq_one_of_le_center h e, MulAut.one_apply, htriv]

/-- **An extension inducing the ambient action is central exactly when that action is trivial.**
Where `GroupExtension.inducesAction_iff_smul_eq_self` assumes centrality and characterizes
`GroupExtension.InducesAction`, this assumes `GroupExtension.InducesAction` and characterizes
centrality. -/
theorem InducesAction.range_inl_le_center_iff [MulDistribMulAction G M] (hact : InducesAction S) :
    S.inl.range ≤ Subgroup.center E ↔ ∀ (g : G) (m : M), g • m = m := by
  refine ⟨fun h => (inducesAction_iff_smul_eq_self h).1 hact, fun h => ?_⟩
  rintro _ ⟨m, rfl⟩
  refine Subgroup.mem_center_iff.2 fun e => ?_
  rw [← mul_inv_eq_iff_eq_mul, ← GroupExtension.inl_conjAct_comm, hact e m, h]

/-- If `S` induces the action, the action of the image of `e` on the kernel is conjugation by
`e` after applying the inclusion. -/
theorem InducesAction.inl_smul [MulDistribMulAction G M] (hact : InducesAction S)
    (e : E) (m : M) : S.inl (S.rightHom e • m) = e * S.inl m * e⁻¹ := by
  rw [← inducesAction_iff.1 hact, inl_conjAct_comm]

/-- An extension that is equivalent to an extension inducing the ambient action induces this action
too. -/
theorem InducesAction.of_equiv [MulDistribMulAction G M] (hact : InducesAction S) {E' : Type*}
    [Group E'] {S' : GroupExtension M E' G} (e : S.Equiv S') : InducesAction S' := by
  rw [inducesAction_iff]
  intro x m
  obtain ⟨y, rfl⟩ := EquivLike.surjective e x
  apply S'.inl_injective
  rw [inl_conjAct_comm, e.rightHom_map, ← e.map_inl (S.rightHom y • m), hact.inl_smul, map_mul,
    map_mul, map_inv, e.map_inl]

/-- When `S` induces the ambient action, conjugating `S.inl m` by the value of a section `σ` at `g`
gives `S.inl (g • m)`. -/
theorem Section.inl_smul [MulDistribMulAction G M] (σ : S.Section) (hact : InducesAction S)
    (g : G) (m : M) : S.inl (g • m) = σ g * S.inl m * (σ g)⁻¹ := by
  simpa only [Section.rightHom_section] using hact.inl_smul (σ g) m

end InducesAction

end GroupExtension

namespace SemidirectProduct

variable {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

/-- Evaluating the canonical splitting `SemidirectProduct.inr_splitting` applies
`SemidirectProduct.inr`. -/
@[simp]
theorem inr_splitting_apply (g : G) : inr_splitting φ g = inr g :=
  (rfl)

/-- The underlying monoid homomorphism of `SemidirectProduct.inr_splitting` is
`SemidirectProduct.inr`. -/
@[simp]
theorem toMonoidHom_inr_splitting : (inr_splitting φ).toMonoidHom = inr :=
  (rfl)

/-- Conjugation by the canonical lift of a group element acts on the kernel through the
given action. -/
@[simp]
theorem _root_.MonoidHom.toGroupExtension_conjAct_inr (g : G) :
    (toGroupExtension φ).conjAct (inr g) = φ g := by
  apply MulEquiv.ext
  intro n
  apply (toGroupExtension φ).inl_injective
  rw [GroupExtension.inl_conjAct_comm, toGroupExtension_inl, inl_aut, map_inv]

end SemidirectProduct

namespace MonoidHom

variable {M E Q G : Type*} [Group M] [Group E] [Group Q] [Group G]

/-- **Two homomorphisms with the same image modulo a central kernel differ by a unique
homomorphism to the kernel.** Let `i : M →* E` be injective with central range, and let
`π : E →* Q` have kernel the range of `i`. If `π ∘ ℓ₁ = π ∘ ℓ₂` for `ℓ₁ ℓ₂ : G →* E`, there is
exactly one homomorphism `χ : G →* M` with `ℓ₂ g = i (χ g) * ℓ₁ g` for all `g`. -/
theorem existsUnique_eq_mul_of_comp_eq {i : M →* E} (hi : Function.Injective i)
    (hc : i.range ≤ Subgroup.center E) {π : E →* Q} (hker : π.ker = i.range)
    {ℓ₁ ℓ₂ : G →* E} (h : π.comp ℓ₁ = π.comp ℓ₂) :
    ∃! χ : G →* M, ∀ g, ℓ₂ g = i (χ g) * ℓ₁ g := by
  have hmem (g : G) : ℓ₂ g * (ℓ₁ g)⁻¹ ∈ i.range := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact (DFunLike.congr_fun h g).symm
  choose χ hχ using hmem
  have hχ' (g : G) : ℓ₂ g = i (χ g) * ℓ₁ g := by rw [hχ, inv_mul_cancel_right]
  have hcomm (m : M) (e : E) : i m * e = e * i m :=
    (Subgroup.mem_center_iff.1 (hc ⟨m, rfl⟩) e).symm
  have hmul (g h : G) : χ (g * h) = χ g * χ h := by
    apply hi
    refine mul_right_cancel (b := ℓ₁ (g * h)) ?_
    -- The one real step: the central `i (χ h)` commutes past `ℓ₁ g`.
    calc i (χ (g * h)) * ℓ₁ (g * h) = ℓ₂ g * ℓ₂ h := by rw [← hχ', map_mul]
      _ = i (χ g) * (ℓ₁ g * i (χ h)) * ℓ₁ h := by rw [hχ' g, hχ' h]; group
      _ = i (χ g) * (i (χ h) * ℓ₁ g) * ℓ₁ h := by rw [hcomm (χ h) (ℓ₁ g)]
      _ = i (χ g * χ h) * ℓ₁ (g * h) := by rw [map_mul i, map_mul ℓ₁]; group
  refine ⟨MonoidHom.mk' χ hmul, hχ', ?_⟩
  · intro χ' hχ''
    ext g
    apply hi
    exact mul_right_cancel ((hχ'' g).symm.trans (hχ' g))

end MonoidHom
