/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set

/-!
# Equivalences and sets

An equivalence `e : α ≃ β` carries `s` onto `t`, in the sense that `e x ∈ t ↔ x ∈ s` for every
`x`, exactly when `e` maps `s` into `t` and `e.symm` maps `t` into `s`.

The preimage of `{y}` under `e` is `{e.symm y}` (`Equiv.preimage_singleton`). Together with
`Set.preimage_comp`, this identifies fibres after relabelling the base by an equivalence.

If an equivalence `e` maps `s` onto `t`, its inverse maps `t` into `s`
(`Equiv.symm_apply_mem_of_image_eq`), and if `e x ∈ t ↔ x ∈ s` for every `x`, then
`e.symm y ∈ s ↔ y ∈ t` for every `y` (`Equiv.symm_apply_mem_iff_of_forall_apply_mem_iff`). If
`f '' s` and `g '' t` are disjoint for an equivalence `g`, then `g.symm` sends no point of `f '' s`
into `t` (`Equiv.symm_apply_notMem_of_disjoint_image`).

If two equivalences form a commuting square with functions `f` and `g`, then they carry the range
of `f` onto the range of `g` (`Equiv.apply_mem_range_iff_of_comm`).

An image equality on a patch restricts to a preimage equality on any smaller patch
(`Equiv.preimage_inter_of_image_inter`).

A map `g : α → β` that agrees on `s` with an equivalence `s ≃ t` is a bijection from `s` onto `t`
(`Equiv.bijOn_of_coe_eq`). This is a converse to `Set.BijOn.equiv`, which turns a bijection
between sets into an equivalence of the subtypes, and `Set.BijOn.equiv_apply` says that this
equivalence acts as the map.

An injective map `f : α → β` identifies `β` with the sum of `α` and the complement of the range
of `f` (`Equiv.ofInjectiveSumCompl`).

On the fibre of `f` over `c`, the bijection `Equiv.ofPreimageEquiv e` glued from equivalences
`e c : f ⁻¹' {c} ≃ g ⁻¹' {c}` between fibres is `e c` (`Equiv.ofPreimageEquiv_apply_of_eq`).
-/

public section

namespace Equiv

open _root_.Set in
/-- An image equality on a patch gives a preimage equality on every smaller patch. -/
theorem preimage_inter_of_image_inter {α β : Type*} (e : α ≃ β)
    {S U : Set β} {T U' B : Set α} (hB : B ⊆ U') (he : MapsTo e U' U)
    (himage : e '' (T ∩ U') = S ∩ U) : e ⁻¹' (S ∩ e.symm ⁻¹' B) = T ∩ B := by
  ext x
  simp only [mem_preimage, mem_inter_iff, e.symm_apply_apply]
  constructor
  · rintro ⟨hxS, hxB⟩
    have hx : e x ∈ S ∩ U := ⟨hxS, he (hB hxB)⟩
    obtain ⟨y, hy, hyx⟩ := himage.symm ▸ hx
    exact ⟨e.injective hyx ▸ hy.1, hxB⟩
  · rintro ⟨hxT, hxB⟩
    have hxS : e x ∈ S ∩ U := himage ▸ mem_image_of_mem e ⟨hxT, hB hxB⟩
    exact ⟨hxS.1, hxB⟩

/-- If `f '' s` and `g '' t` are disjoint for an equivalence `g`, then `g.symm` sends no point of
`f '' s` into `t`. -/
theorem symm_apply_notMem_of_disjoint_image {α β γ : Type*} {f : α → β} (g : γ ≃ β)
    {s : Set α} {t : Set γ} (h : Disjoint (f '' s) (g '' t)) {u : α} (hu : u ∈ s) :
    g.symm (f u) ∉ t := fun hmem ↦
  Set.disjoint_left.mp h ⟨u, hu, rfl⟩ ⟨_, hmem, g.apply_symm_apply _⟩

/-- If an equivalence `e` maps `s` onto `t`, then its inverse maps every point of `t` into `s`. -/
theorem symm_apply_mem_of_image_eq {α β : Type*} {e : α ≃ β} {s : Set α} {t : Set β}
    (he : e '' s = t) {y : β} (hy : y ∈ t) : e.symm y ∈ s := by
  rw [← he] at hy
  exact Set.mem_image_equiv.1 hy

/-- If `e x ∈ t ↔ x ∈ s` for every `x`, then the inverse of the equivalence `e` satisfies
`e.symm y ∈ s ↔ y ∈ t` for every `y`. For `s = t`, a set invariant under `e` is invariant under
`e.symm`. -/
theorem symm_apply_mem_iff_of_forall_apply_mem_iff {α β : Type*} {e : α ≃ β} {s : Set α}
    {t : Set β} (h : ∀ x, e x ∈ t ↔ x ∈ s) (y : β) : e.symm y ∈ s ↔ y ∈ t := by
  rw [← h, e.apply_symm_apply]

/-- If the equivalences `e` and `e'` satisfy `e ∘ f = g ∘ e'`, then `e x` lies in the range of `g`
if and only if `x` lies in the range of `f`. -/
theorem apply_mem_range_iff_of_comm {α β γ δ : Type*} (e : α ≃ β) (e' : γ ≃ δ) {f : γ → α}
    {g : δ → β} (h : ∀ c, e (f c) = g (e' c)) (x : α) :
    e x ∈ Set.range g ↔ x ∈ Set.range f := by
  simp only [Set.mem_range, ← e'.exists_congr_right, ← h, e.apply_eq_iff_eq]

/-- The preimage of a singleton under an equivalence is the singleton of its inverse image. -/
@[simp]
theorem preimage_singleton {α β : Type*} (e : α ≃ β) (y : β) :
    e ⁻¹' {y} = {e.symm y} := by
  rw [← e.image_symm_eq_preimage, Set.image_singleton]

/-- An equivalence carries `s` onto `t` exactly when it maps `s` into `t` and its inverse maps `t`
into `s`. -/
theorem forall_apply_mem_iff_iff_mapsTo {α β : Type*} (e : α ≃ β) (s : Set α) (t : Set β) :
    (∀ x, e x ∈ t ↔ x ∈ s) ↔ Set.MapsTo e s t ∧ Set.MapsTo e.symm t s :=
  ⟨fun h ↦ ⟨fun x hx ↦ (h x).mpr hx, fun y hy ↦ (h _).mp (by rwa [apply_symm_apply])⟩,
    fun ⟨h, hsymm⟩ x ↦ ⟨fun hx ↦ by simpa using hsymm hx, fun hx ↦ h hx⟩⟩

/-- A map that agrees on `s` with an equivalence `s ≃ t` is a bijection from `s` onto `t`. -/
theorem bijOn_of_coe_eq {α β : Type*} {s : Set α} {t : Set β} {g : α → β}
    (e : s ≃ t) (he : ∀ z : s, (e z : β) = g z) : Set.BijOn g s t := by
  refine ⟨fun z hz => he ⟨z, hz⟩ ▸ (e ⟨z, hz⟩).property, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · have := e.injective (Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm)))
    exact congrArg Subtype.val this
  · exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, by rw [← he, e.apply_symm_apply]⟩

open Classical in
/-- An injective map `f : α → β` identifies `β` with the sum of `α`, sent to `β` by `f`, and the
complement of the range of `f`. -/
noncomputable def ofInjectiveSumCompl {α β : Type*} (f : α → β) (hf : f.Injective) :
    α ⊕ ↥(Set.range f)ᶜ ≃ β :=
  ((ofInjective f hf).sumCongr (.refl _)).trans (Set.sumCompl (Set.range f))

variable {α β : Type*} {f : α → β} (hf : f.Injective)

@[simp]
theorem ofInjectiveSumCompl_apply_inl (a : α) : ofInjectiveSumCompl f hf (.inl a) = f a := by
  simp [ofInjectiveSumCompl]

@[simp]
theorem ofInjectiveSumCompl_apply_inr (b : ↥(Set.range f)ᶜ) :
    ofInjectiveSumCompl f hf (.inr b) = b := by
  simp [ofInjectiveSumCompl]

@[simp]
theorem ofInjectiveSumCompl_symm_apply (a : α) : (ofInjectiveSumCompl f hf).symm (f a) = .inl a :=
  (ofInjectiveSumCompl f hf).symm_apply_eq.2 (ofInjectiveSumCompl_apply_inl hf a).symm

@[simp]
theorem ofInjectiveSumCompl_symm_apply_compl (b : ↥(Set.range f)ᶜ) :
    (ofInjectiveSumCompl f hf).symm b = .inr b :=
  (ofInjectiveSumCompl f hf).symm_apply_eq.2 (ofInjectiveSumCompl_apply_inr hf b).symm

/-- On the fibre of `f` over `c`, the bijection glued from equivalences between the fibres of `f`
and `g` is `e c`. -/
theorem ofPreimageEquiv_apply_of_eq {α β γ : Type*} {f : α → γ} {g : β → γ}
    (e : ∀ c, f ⁻¹' {c} ≃ g ⁻¹' {c}) {a : α} {c : γ} (h : f a = c) :
    ofPreimageEquiv e a = e c ⟨a, h⟩ := by
  subst h
  rw [ofPreimageEquiv_apply]
  -- `(Equiv.sigmaFiberEquiv f).symm a` is `⟨f a, a, rfl⟩` by definition, so
  -- `Equiv.sigmaCongrRight` then applies `e (f a)` to `⟨a, rfl⟩`.
  rfl

end Equiv

namespace Set.BijOn

variable {α β : Type*} {s : Set α} {t : Set β} {f : α → β}

/-- The equivalence `h.equiv f : s ≃ t` given by a bijection `f` from `s` onto `t` acts as `f`. -/
@[simp]
theorem equiv_apply (h : BijOn f s t) (x : s) : (h.equiv f x : β) = f x := by
  simp only [BijOn.equiv, Equiv.ofBijective_apply, MapsTo.val_restrict_apply]

end Set.BijOn
