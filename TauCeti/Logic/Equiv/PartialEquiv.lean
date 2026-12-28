/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Equiv.PartialEquiv

import Mathlib.Data.Set.Lattice.Disjoint
import TauCeti.Logic.Equiv.Set

/-!
# Image transport, intertwining and plaques for partial equivalences

This file supplements `PartialEquiv.image_source_inter_eq'` and `PartialEquiv.image_trans_source` in
`Mathlib.Logic.Equiv.PartialEquiv` with equational formulas for source-restricted images under
compositions `e.trans e'`, source restrictions `e.restr u`, and coordinate transitions
`e.symm.trans e'` (with or without restriction to a subset `u` of the intermediate space). It also
shows that if `e` intertwines a self-map of its source with a map `A`, then `e.symm` intertwines
them in the other direction, and that two partial equivalences which agree on a subset of both
sources differ there by their comparison `e₂⁻¹ ∘ e₁`, which fixes that subset pointwise. Finally,
it defines the plaques of a partial equivalence into a product: the slices of its source on which
the second coordinate is constant.

## Main declarations

* `PartialEquiv.image_trans_source_inter`: `(e.trans e') '' ((e.trans e').source ∩ s) =
  e' '' (e'.source ∩ e '' (e.source ∩ s))`.
* `PartialEquiv.image_restr_source_inter`: `(e.restr u) '' ((e.restr u).source ∩ s) =
  (e.restr u).target ∩ e '' (e.source ∩ s)`.
* `PartialEquiv.image_symm_trans_source_inter` and
  `PartialEquiv.image_restr_symm_trans_source_inter`: transport of `e '' (e.source ∩ s)` onto
  `e' '' (e'.source ∩ s)` intersected with the transition target.
* `PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source`: a point of the source of a
  transition `e.symm.trans e'` lies in the target of `e`, and `e.symm` sends it into the source of
  `e'`; a converse of `PartialEquiv.mem_symm_trans_source`.
* `PartialEquiv.preimage_eq_iUnion_symm_image`: if every point of `f ⁻¹' P` lies in the source of
  one of a family of partial equivalences `e x`, the preimage is the union of the images under
  `(e x).symm` of the sets of coordinates which `f ∘ (e x).symm` carries into `P`.
* `PartialEquiv.preimage_singleton_inter_symm_image_eq_singleton`: the fibre of `f` over `f x`
  inside `e.symm '' s` is `{x}` when `e x` is the only point of `s` that `f ∘ e.symm` carries to
  `f x`.
* `PartialEquiv.symm_map_of_intertwines`: if `e` intertwines a self-map `f` of its source with a
  map `A`, then `A` preserves the target and `e.symm` intertwines `A` with `f`.
* `PartialEquiv.eqOn_symm_invFunOn`: on the target, `e.symm` is `Function.invFunOn e e.source`.
* `PartialEquiv.subset_trans_symm_source`, `PartialEquiv.trans_symm_apply_eq_self` and
  `PartialEquiv.apply_trans_symm_apply`: if `e₁` and `e₂` agree on a subset `S` of both sources,
  the comparison `θ = e₂⁻¹ ∘ e₁` is defined on `S`, fixes its points, and satisfies `e₂ ∘ θ = e₁`
  on its whole source.
* `PartialEquiv.plaque`: the plaque of `φ : PartialEquiv α (β × γ)` at `v`, the points of the
  source of `φ` whose second coordinate is `v`, with `PartialEquiv.mem_plaque`,
  `PartialEquiv.pairwise_disjoint_plaque`, `PartialEquiv.iUnion_plaque` (plaques partition the
  source), `PartialEquiv.plaque_eq_of_target_eq_prod` (slices of a product target) and
  `PartialEquiv.image_plaque`.
* `PartialEquiv.exists_equiv_of_eq_compl_iUnion`: an equivalence assembled from a complement
  equivalence and partial equivalences on pairwise disjoint pieces.
-/

public section

namespace PartialEquiv

variable {α β γ : Type*}

open Function Set in
/-- A partial equivalence between the complements of two disjoint unions extends to an
equivalence if partial equivalences carry the corresponding pieces onto one another. -/
theorem exists_equiv_of_eq_compl_iUnion {ι : Type*}
    {K : ι → Set α} {L : ι → Set β} (e : PartialEquiv α β) (p : ι → PartialEquiv α β)
    (hdisK : Pairwise (Disjoint on K)) (hdisL : Pairwise (Disjoint on L))
    (hsource : e.source = (⋃ i, K i)ᶜ) (htarget : e.target = (⋃ i, L i)ᶜ)
    (hsub : ∀ i, K i ⊆ (p i).source) (himage : ∀ i, p i '' K i = L i) :
    ∃ f : α ≃ β, EqOn f e e.source ∧ ∀ i, EqOn f (p i) (K i) := by
  classical
  let q (i : ι) : K i ≃ L i :=
    (((p i).injOn.mono (hsub i)).bijOn_image.equiv (p i)).trans (equivOfEq (himage i))
  let qUnion : (⋃ i, K i) ≃ (⋃ i, L i) :=
    (unionEqSigmaOfDisjoint hdisK).trans
      ((Equiv.sigmaCongrRight q).trans (unionEqSigmaOfDisjoint hdisL).symm)
  let qCompl : ↥((⋃ i, K i)ᶜ) ≃ ↥((⋃ i, L i)ᶜ) :=
    (equivOfEq hsource.symm).trans (e.toEquiv.trans (equivOfEq htarget))
  have hq (i : ι) (x : K i) : (q i x : β) = p i x := by
    simp only [q, Equiv.trans_apply, equivOfEq_apply, BijOn.equiv_apply]
  have hqCompl (x : ↥((⋃ i, K i)ᶜ)) : (qCompl x : β) = e x := by
    simp only [qCompl, Equiv.trans_apply, equivOfEq_apply, toEquiv_eq_codRestrict_restrict,
      Set.val_codRestrict_apply, Set.domRestrict_apply]
  obtain ⟨f, hf⟩ := (Equiv.Set.compl qUnion).surjective qCompl
  refine ⟨f.val, ?_, fun i ↦ ?_⟩
  · intro x hx
    have hx' : x ∈ (⋃ i, K i)ᶜ := hsource ▸ hx
    have h := congrArg Subtype.val (Equiv.congr_fun hf ⟨x, hx'⟩)
    simpa only [Equiv.Set.compl, Equiv.coe_fn_mk, Equiv.subtypeEquiv_apply] using
      h.trans (hqCompl ⟨x, hx'⟩)
  · intro x hx
    have hx' : x ∈ ⋃ j, K j := mem_iUnion.2 ⟨i, hx⟩
    have hlookup : unionEqSigmaOfDisjoint hdisK ⟨x, hx'⟩ = ⟨i, ⟨x, hx⟩⟩ := by
      apply (unionEqSigmaOfDisjoint hdisK).eq_symm_apply.mp
      apply Subtype.ext
      rw [coe_unionEqSigmaOfDisjoint_symm_apply]
    refine (f.property ⟨x, hx'⟩).trans ?_
    simpa only [qUnion, Equiv.trans_apply, hlookup, Equiv.sigmaCongrRight_apply,
      coe_unionEqSigmaOfDisjoint_symm_apply] using hq i ⟨x, hx⟩

/-- Pushing a set forward along a composition `e.trans e'` of partial equivalences pushes its
`e`-source trace through `e` and then its `e'`-source trace through `e'`. -/
theorem image_trans_source_inter (e : PartialEquiv α β) (e' : PartialEquiv β γ) (s : Set α) :
    (e.trans e') '' ((e.trans e').source ∩ s) = e' '' (e'.source ∩ e '' (e.source ∩ s)) := by
  rw [(e.trans e').image_source_inter_eq', e'.image_source_inter_eq', e.image_source_inter_eq',
    trans_target, coe_trans_symm, Set.preimage_comp, Set.preimage_inter, Set.inter_assoc]

/-- Restricting a partial equivalence to `u` intersects source-restricted images with the
restricted target. -/
theorem image_restr_source_inter (e : PartialEquiv α β) (u s : Set α) :
    (e.restr u) '' ((e.restr u).source ∩ s) = (e.restr u).target ∩ e '' (e.source ∩ s) := by
  rw [(e.restr u).image_source_inter_eq', e.image_source_inter_eq', restr_target, restr_coe_symm,
    ← Set.inter_inter_distrib_left, Set.inter_assoc]

/-- A transition partial equivalence `e.symm.trans e'` transports the `e`-image of `s` onto the part
of the `e'`-image of `s` lying in `(e.symm.trans e').target`. -/
theorem image_symm_trans_source_inter (e : PartialEquiv α β) (e' : PartialEquiv α γ) (s : Set α) :
    (e.symm.trans e') '' ((e.symm.trans e').source ∩ e '' (e.source ∩ s)) =
      (e.symm.trans e').target ∩ e' '' (e'.source ∩ s) := by
  have hsub : e '' (e.source ∩ s) ⊆ e.target :=
    e.image_source_inter_eq' s ▸ Set.inter_subset_left
  rw [e.symm.image_trans_source_inter e', symm_source, Set.inter_eq_self_of_subset_right hsub,
    e.symm_image_image_of_subset_source Set.inter_subset_left, e'.image_source_inter_eq',
    e'.image_source_inter_eq', trans_target, symm_target, Set.preimage_inter,
    Set.inter_inter_distrib_left]

/-- Restricting a transition partial equivalence `e.symm.trans e'` to `u ⊆ β` transports the
`e`-image of `s` onto the part of the `e'`-image of `s` lying in
`((e.symm.trans e').restr u).target`. -/
theorem image_restr_symm_trans_source_inter (e : PartialEquiv α β) (e' : PartialEquiv α γ)
    (u : Set β) (s : Set α) :
    ((e.symm.trans e').restr u) ''
        (((e.symm.trans e').restr u).source ∩ e '' (e.source ∩ s)) =
      ((e.symm.trans e').restr u).target ∩ e' '' (e'.source ∩ s) := by
  have hsub : ((e.symm.trans e').restr u).target ⊆ (e.symm.trans e').target :=
    Set.inter_subset_left
  rw [(e.symm.trans e').image_restr_source_inter u, e.image_symm_trans_source_inter e',
    ← Set.inter_assoc, Set.inter_eq_self_of_subset_left hsub]

/-- A point of the source of a transition `e.symm.trans e'` lies in the target of `e`, and
`e.symm` sends it into the source of `e'`. This is a converse of `mem_symm_trans_source`. -/
theorem mem_target_and_mem_source_of_mem_symm_trans_source {e : PartialEquiv α β}
    {e' : PartialEquiv α γ} {y : β} (hy : y ∈ (e.symm.trans e').source) :
    y ∈ e.target ∧ e.symm y ∈ e'.source := by
  rwa [trans_source, symm_source, Set.mem_inter_iff, Set.mem_preimage] at hy

/-- **A preimage as a union of chart images.** Let `e x` be partial equivalences with
`T x ⊆ (e x).target` such that a coordinate `w ∈ (e x).target` lies in `T x` exactly when its
image under `f ∘ (e x).symm` lies in `P`. If every point of `f ⁻¹' P` lies in some source
`(e x).source`, then `f ⁻¹' P` is the union of the sets `(e x).symm '' T x`. -/
theorem preimage_eq_iUnion_symm_image {ι δ : Type*} {f : α → δ}
    {e : ι → PartialEquiv α β} {P : Set δ} {T : ι → Set β} (hT : ∀ x, T x ⊆ (e x).target)
    (hiff : ∀ x, ∀ w ∈ (e x).target, w ∈ T x ↔ f ((e x).symm w) ∈ P)
    (hfull : ∀ z, f z ∈ P → z ∈ ⋃ x, (e x).source) :
    f ⁻¹' P = ⋃ x, (e x).symm '' T x := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hfull z hz)
    refine Set.mem_iUnion.mpr
      ⟨x, e x z, (hiff x _ ((e x).map_source hx)).2 ?_, (e x).left_inv hx⟩
    rwa [(e x).left_inv hx]
  · intro hz
    obtain ⟨x, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    exact (hiff x w (hT x hw)).1 hw

/-- If `e x` lies in a set `s` of coordinates and is the only point of `s` that `f ∘ e.symm`
carries to `f x`, then the fibre of `f` over `f x` inside `e.symm '' s` is `{x}`. -/
theorem preimage_singleton_inter_symm_image_eq_singleton {δ : Type*} {f : α → δ} {x : α}
    (e : PartialEquiv α β) (hx : x ∈ e.source) {s : Set β} (hxs : e x ∈ s)
    (hisol : ∀ z ∈ s, z ≠ e x → f (e.symm z) ≠ f x) :
    f ⁻¹' {f x} ∩ e.symm '' s = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, e x, hxs, e.left_inv hx⟩, ?_⟩
  rintro _ ⟨hz, z, hzs, rfl⟩
  rw [not_imp_not.1 (hisol z hzs) hz, e.left_inv hx]

/-- If a partial equivalence `e` intertwines a map `f` of its source into itself with a map `A`,
then `A` maps the target of `e` into itself and `e.symm` intertwines `A` with `f` there. -/
theorem symm_map_of_intertwines (e : PartialEquiv α β) {f : α → α} {A : β → β}
    (hA : ∀ x ∈ e.source, f x ∈ e.source ∧ e (f x) = A (e x)) {z : β} (hz : z ∈ e.target) :
    A z ∈ e.target ∧ e.symm (A z) = f (e.symm z) := by
  obtain ⟨hfs, hfe⟩ := hA (e.symm z) (e.map_target hz)
  rw [e.right_inv hz] at hfe
  rw [← hfe]
  exact ⟨e.map_source hfs, e.left_inv hfs⟩

/-- On its target, the inverse of a partial equivalence is the inverse `Function.invFunOn` of the
map on its source. -/
theorem eqOn_symm_invFunOn [Nonempty α] (e : PartialEquiv α β) :
    Set.EqOn e.symm (Function.invFunOn e e.source) e.target := fun _ hy ↦
  e.injOn (e.map_target hy) (Function.invFunOn_mem ⟨_, e.map_target hy, e.right_inv hy⟩)
    ((e.right_inv hy).trans (Function.invFunOn_eq ⟨_, e.map_target hy, e.right_inv hy⟩).symm)

/-! ### Comparing two partial equivalences which agree at a point -/

section Comparison

variable {e₁ e₂ : PartialEquiv α β} {x : α}

/-- If `e₁` and `e₂` agree at a point `x` of both sources, then `x` lies in the source of the
comparison `e₂⁻¹ ∘ e₁`. -/
theorem mem_trans_symm_source (h₁ : x ∈ e₁.source) (h₂ : x ∈ e₂.source) (h : e₁ x = e₂ x) :
    x ∈ (e₁.trans e₂.symm).source :=
  ⟨h₁, by rw [Set.mem_preimage, symm_source, symm_symm, h]; exact e₂.map_source h₂⟩

/-- If `e₁` and `e₂` agree on a subset `S` of both sources, then `S` lies in the source of the
comparison `e₂⁻¹ ∘ e₁`. -/
theorem subset_trans_symm_source {S : Set α} (h₁ : S ⊆ e₁.source) (h₂ : S ⊆ e₂.source)
    (h : Set.EqOn e₁ e₂ S) : S ⊆ (e₁.trans e₂.symm).source :=
  fun _ hx ↦ mem_trans_symm_source (h₁ hx) (h₂ hx) (h hx)

/-- If `e₁` and `e₂` agree at a point `x` of the source of `e₂`, the comparison `e₂⁻¹ ∘ e₁`
fixes `x`. -/
theorem trans_symm_apply_eq_self (h₂ : x ∈ e₂.source) (h : e₁ x = e₂ x) :
    e₁.trans e₂.symm x = x := by
  rw [coe_trans, Function.comp_apply, h]
  exact e₂.left_inv h₂

/-- On its source, the comparison `θ = e₂⁻¹ ∘ e₁` satisfies `e₂ ∘ θ = e₁`. -/
theorem apply_trans_symm_apply (hx : x ∈ (e₁.trans e₂.symm).source) :
    e₂ (e₁.trans e₂.symm x) = e₁ x :=
  e₂.right_inv hx.2

end Comparison

/-! ### Plaques of a partial equivalence into a product -/

section Plaque

open Set

/-- The plaque of `φ : α → β × γ` at the transverse coordinate `v`: the points of the source of
`φ` whose second coordinate is `v`. When the target of `φ` is a product `A ×ˢ B`, these are the
slices `φ⁻¹(A × {v})`, see `plaque_eq_of_target_eq_prod`. -/
def plaque (φ : PartialEquiv α (β × γ)) (v : γ) : Set α :=
  {y | y ∈ φ.source ∧ (φ y).2 = v}

/-- A point lies in the plaque of `φ` at `v` when it lies in the source of `φ` and its second
coordinate is `v`. -/
@[simp]
theorem mem_plaque {φ : PartialEquiv α (β × γ)} {v : γ} {y : α} :
    y ∈ φ.plaque v ↔ y ∈ φ.source ∧ (φ y).2 = v :=
  Iff.rfl

variable {φ : PartialEquiv α (β × γ)}

/-- Plaques lie in the source of the chart. -/
theorem plaque_subset_source (v : γ) : φ.plaque v ⊆ φ.source := fun _ hy ↦ hy.1

/-- A point of the source of `φ` lies in the plaque at its own second coordinate. -/
theorem mem_plaque_snd {y : α} (hy : y ∈ φ.source) : y ∈ φ.plaque (φ y).2 := ⟨hy, rfl⟩

open Function in
/-- Plaques at different transverse coordinates are disjoint. -/
theorem pairwise_disjoint_plaque : Pairwise (Disjoint on φ.plaque) := fun _ _ hvw ↦
  disjoint_left.2 fun _ hy hy' ↦ hvw (hy.2.symm.trans hy'.2)

/-- The plaques of `φ` cover its source. -/
theorem iUnion_plaque : ⋃ v, φ.plaque v = φ.source :=
  Subset.antisymm (iUnion_subset plaque_subset_source) fun _ hy ↦
    mem_iUnion.2 ⟨_, mem_plaque_snd hy⟩

/-- When the target of `φ` is a product `A ×ˢ B`, the plaque at `v` is the slice `φ⁻¹(A × {v})`. -/
theorem plaque_eq_of_target_eq_prod {A : Set β} {B : Set γ} (h : φ.target = A ×ˢ B) (v : γ) :
    φ.plaque v = φ.source ∩ φ ⁻¹' (A ×ˢ {v}) := by
  ext y
  refine ⟨fun hy ↦ ⟨hy.1, (h ▸ φ.map_source hy.1 : φ y ∈ A ×ˢ B).1, hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.2⟩⟩

/-- The image of the plaque of `φ` at `v` is the part of the target with second coordinate `v`. -/
theorem image_plaque (v : γ) : φ '' φ.plaque v = φ.target ∩ Prod.snd ⁻¹' {v} := by
  rw [← φ.image_source_eq_target]
  -- `φ.plaque v` is `φ.source ∩ φ ⁻¹' (Prod.snd ⁻¹' {v})` by definition.
  exact image_inter_preimage φ φ.source (Prod.snd ⁻¹' {v})

end Plaque

end PartialEquiv
