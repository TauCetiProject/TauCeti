/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable embeddings and equivalences

A map out of a countable type into a type with measurable singletons is a measurable embedding if
and only if it is measurable and injective (`TauCeti.measurableEmbedding_iff_measurable_injective`):
every subset of the domain is countable, hence so is its image, hence measurable. When the domain
also has measurable singletons, measurability is automatic, so measurable embeddings are exactly the
injective maps (`TauCeti.measurableEmbedding_iff_injective`).

The two inclusions into a disjoint union are measurable embeddings, so pushing a measure forward
along them preserves the measure of every set, measurable or not. A measurable embedding restricts
to a measurable embedding between subtypes whose domain is a measurable set
(`MeasurableEmbedding.subtype_map`). A map whose restriction to a set `s` is a measurable embedding
sends measurable subsets of `s` to measurable sets
(`MeasurableEmbedding.measurableSet_image_of_domRestrict`). A product of measurable
embeddings, all but countably many of which are surjective, is likewise a measurable embedding
(`MeasurableEmbedding.piMap`), because coordinatewise pullbacks generate the product σ-algebra
and the product of the factor ranges then constrains only countably many coordinates.

On measurable equivalences, function-coercion simp lemmas identify `MeasurableEquiv.refl`,
`MeasurableEquiv.prodCongr`, and `MeasurableEquiv.prodComm` with `id`, `Prod.map`, and `Prod.swap`,
`MeasurableEquiv.piCongrRight e` and its inverse with applying `e i` and `(e i).symm` in each
coordinate `i`, and the coordinate relabelling
`MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl β)` with precomposition by `σ`.
`MeasurableEquiv.boolArrowEquivProd` lifts `Equiv.boolArrowEquivProd` to `(Bool → α) ≃ᵐ α × α`.
Application lemmas unfold Mathlib's `MeasurableEquiv.arrowProdEquivProdArrow` and its inverse.
Integer powers of a measurable automorphism are measurable, and its natural powers are its iterates.

## Main declarations

* `TauCeti.measurableEmbedding_iff_measurable_injective` and
  `TauCeti.measurableEmbedding_iff_injective`
* `MeasurableEmbedding.inl` and `MeasurableEmbedding.inr`
* `MeasurableEmbedding.subtype_map`
* `MeasurableEmbedding.measurableSet_image_of_domRestrict`
* `MeasurableSpace.comap_piMap` and `MeasurableEmbedding.piMap`
* `MeasurableEquiv.coe_refl`, `MeasurableEquiv.coe_prodCongr`, and `MeasurableEquiv.coe_prodComm`
* `MeasurableEquiv.coe_piCongrRight` and `MeasurableEquiv.coe_piCongrRight_symm`
* `MeasurableEquiv.coe_arrowCongr'_symm_refl`
* `MeasurableEquiv.boolArrowEquivProd`
* `MeasurableEquiv.arrowProdEquivProdArrow_apply` and
  `MeasurableEquiv.arrowProdEquivProdArrow_symm_apply`
* `MeasurableEquiv.measurable_toEquiv_zpow` and `MeasurableEquiv.toEquiv_zpow_natCast_apply`
* `MeasurableEquiv.subtypePerm`: the restriction of a measurable automorphism to an invariant set
-/

public section

open MeasureTheory

/-- Pulling back the product σ-algebra along `Pi.map f` gives the product of the coordinatewise
pullback σ-algebras. -/
theorem MeasurableSpace.comap_piMap {ι : Type*} {α β : ι → Type*}
    [mβ : ∀ i, MeasurableSpace (β i)] (f : ∀ i, α i → β i) :
    MeasurableSpace.pi.comap (Pi.map f) =
      @MeasurableSpace.pi ι α fun i => (mβ i).comap (f i) := by
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- A product of measurable embeddings is a measurable embedding as soon as all but countably
many of the factors are surjective; in particular, any countable product of measurable embeddings
is one. The countability condition means that the product of the factor ranges constrains only
countably many coordinates, so it is measurable in the product σ-algebra. -/
protected theorem MeasurableEmbedding.piMap {ι : Type*} {α β : ι → Type*}
    [mα : ∀ i, MeasurableSpace (α i)] [mβ : ∀ i, MeasurableSpace (β i)]
    {f : ∀ i, α i → β i} (hf : ∀ i, MeasurableEmbedding (f i))
    (hs : {i | ¬(f i).Surjective}.Countable) :
    MeasurableEmbedding (Pi.map f) := by
  rw [MeasurableEmbedding.iff_comap_eq]
  refine ⟨.piMap fun i => (hf i).injective, ?_, ?_⟩
  · rw [MeasurableSpace.comap_piMap]
    congr 1
    funext i
    exact (hf i).comap_eq
  · -- Off the countable set of non-surjective factors, the factor ranges are all of `β i`.
    rw [Set.range_piMap, ← Set.pi_inter_compl {i | ¬(f i).Surjective}]
    refine (MeasurableSet.pi hs fun i _ => (hf i).measurableSet_range).inter ?_
    rw [Set.pi_congr rfl fun i hi => (not_not.1 hi).range_eq, Set.pi_univ]
    exact MeasurableSet.univ

namespace TauCeti

-- Not `@[simp]`: `simp` would stop at `Measurable f ∧ Function.Injective f`, because
-- `measurable_of_countable` is not `@[simp]`.
/-- A map out of a countable type into a type with measurable singletons is a measurable embedding
if and only if it is measurable and injective. -/
theorem measurableEmbedding_iff_measurable_injective {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass β] {f : α → β} :
    MeasurableEmbedding f ↔ Measurable f ∧ Function.Injective f :=
  ⟨fun hf => ⟨hf.measurable, hf.injective⟩, fun ⟨hf, hinj⟩ =>
    { injective := hinj
      measurable := hf
      measurableSet_image' := fun s _ => ((Set.to_countable s).image f).measurableSet }⟩

-- Not `@[simp]`: as a discharger for conditional simp lemmas such as
-- `MeasurableEmbedding.comap_eq`, it makes `simp` search for `MeasurableSingletonClass` instances
-- on arbitrary codomains, which times out (e.g. on `TauCeti.condExp_comap_count`).
/-- A map out of a countable type with measurable singletons into a type with measurable
singletons is a measurable embedding if and only if it is injective. -/
theorem measurableEmbedding_iff_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSingletonClass β] {f : α → β} :
    MeasurableEmbedding f ↔ Function.Injective f :=
  measurableEmbedding_iff_measurable_injective.trans (and_iff_right (measurable_of_countable f))

end TauCeti

/-- The left inclusion into a disjoint union is a measurable embedding. -/
theorem MeasurableEmbedding.inl {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inl : α → α ⊕ β) where
  injective := Sum.inl_injective
  measurable := measurable_inl
  measurableSet_image' _ hs := hs.inl_image

/-- The right inclusion into a disjoint union is a measurable embedding. -/
theorem MeasurableEmbedding.inr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) where
  injective := Sum.inr_injective
  measurable := measurable_inr
  measurableSet_image' _ hs := hs.inr_image

/-- The restriction of a measurable embedding to subtypes, the domain being a measurable set, is
a measurable embedding: the image of a measurable set of the domain subtype is the trace on the
codomain subtype of its image under `f`. -/
theorem MeasurableEmbedding.subtype_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) {p : α → Prop} {q : β → Prop}
    (hp : MeasurableSet {x | p x}) (hpq : ∀ x, p x → q (f x)) :
    MeasurableEmbedding (Subtype.map f hpq) where
  injective := Subtype.map_injective _ hf.injective
  measurable := hf.measurable.subtype_map _
  measurableSet_image' s hs := by
    convert measurable_subtypeVal (hf.measurableSet_image.2 (hp.subtype_image hs)) using 1
    ext ⟨y, hy⟩
    simp [Subtype.map, Subtype.ext_iff]

/-- If the restriction of `f` to `s` is a measurable embedding, then `f` maps measurable subsets of
`s` to measurable sets. The set `s` need not be measurable. -/
theorem MeasurableEmbedding.measurableSet_image_of_domRestrict {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} {s t : Set α} (hf : MeasurableEmbedding (s.domRestrict f))
    (ht : MeasurableSet t) (hts : t ⊆ s) : MeasurableSet (f '' t) := by
  rw [← Set.inter_eq_left.2 hts, ← Set.image_domRestrict]
  exact hf.measurableSet_image' (ht.preimage measurable_subtypeVal)

namespace MeasurableEquiv

/-- The coercion of `MeasurableEquiv.refl` to a function is `id`. -/
@[simp]
theorem coe_refl (α : Type*) [MeasurableSpace α] : ⇑(refl α) = id :=
  (rfl)

/-- The coercion of `MeasurableEquiv.prodCongr` to a function is `Prod.map`. -/
@[simp]
theorem coe_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (e₁ : α ≃ᵐ β) (e₂ : γ ≃ᵐ δ) :
    ⇑(e₁.prodCongr e₂) = Prod.map e₁ e₂ :=
  (rfl)

/-- The coercion of `MeasurableEquiv.prodComm` to a function is `Prod.swap`. -/
@[simp]
theorem coe_prodComm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ⇑(prodComm : α × β ≃ᵐ β × α) = Prod.swap :=
  (rfl)

/-- The coercion of `MeasurableEquiv.piCongrRight e` to a function applies `e i` in each
coordinate `i`. -/
@[simp]
theorem coe_piCongrRight {ι : Type*} {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (e : ∀ i, α i ≃ᵐ β i) :
    ⇑(piCongrRight e) = fun x i ↦ e i (x i) :=
  (rfl)

/-- The coercion of the inverse of `MeasurableEquiv.piCongrRight e` to a function applies
`(e i).symm` in each coordinate `i`. -/
@[simp]
theorem coe_piCongrRight_symm {ι : Type*} {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (e : ∀ i, α i ≃ᵐ β i) :
    ⇑(piCongrRight e).symm = fun x i ↦ (e i).symm (x i) :=
  (rfl)

/-- Relabelling the coordinates along `σ`: the coercion of `MeasurableEquiv.arrowCongr' σ.symm`
with the identity on values is precomposition `x ↦ x ∘ σ`. -/
@[simp]
theorem coe_arrowCongr'_symm_refl {α₁ α₂ β : Type*} [MeasurableSpace β] (σ : α₁ ≃ α₂) :
    ⇑(arrowCongr' σ.symm (refl β)) = fun x ↦ x ∘ σ := by
  ext x i
  rw [← coe_toEquiv]
  exact Equiv.arrowCongr'_apply σ.symm (Equiv.refl β) x i

/-- The function type `Bool → α` is measurably equivalent to `α × α`, sending `f` to
`(f false, f true)`. Measurable version of `Equiv.boolArrowEquivProd`. -/
def boolArrowEquivProd (α : Type*) [MeasurableSpace α] : (Bool → α) ≃ᵐ α × α where
  toEquiv := Equiv.boolArrowEquivProd α
  measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  measurable_invFun := measurable_pi_iff.2 <| Bool.forall_bool.2 ⟨measurable_fst, measurable_snd⟩

/-- Applying `MeasurableEquiv.boolArrowEquivProd` evaluates at `false` and `true`. -/
@[simp]
theorem boolArrowEquivProd_apply (α : Type*) [MeasurableSpace α] (f : Bool → α) :
    boolArrowEquivProd α f = (f false, f true) :=
  (rfl)

/-- Applying `(MeasurableEquiv.boolArrowEquivProd α).symm` selects the second coordinate on `true`
and the first coordinate on `false`. -/
@[simp]
theorem boolArrowEquivProd_symm_apply (α : Type*) [MeasurableSpace α] (p : α × α) (b : Bool) :
    (boolArrowEquivProd α).symm p b = if b then p.2 else p.1 :=
  (rfl)

/-- Applying `MeasurableEquiv.arrowProdEquivProdArrow` splits a function into a product into its
two component functions. -/
@[simp]
theorem arrowProdEquivProdArrow_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : γ → α × β) :
    arrowProdEquivProdArrow α β γ f = (fun c ↦ (f c).1, fun c ↦ (f c).2) :=
  (rfl)

/-- Applying `(MeasurableEquiv.arrowProdEquivProdArrow α β γ).symm` pairs two functions
pointwise. -/
@[simp]
theorem arrowProdEquivProdArrow_symm_apply {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (p : (γ → α) × (γ → β)) (c : γ) :
    (arrowProdEquivProdArrow α β γ).symm p c = (p.1 c, p.2 c) :=
  (rfl)

end MeasurableEquiv

/-- Integer powers of a measurable automorphism, as a permutation, are measurable. -/
@[fun_prop]
theorem MeasurableEquiv.measurable_toEquiv_zpow {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α)
    (n : ℤ) : Measurable ⇑(e.toEquiv ^ n) := by
  refine zpow_induction_right (P := fun σ : Equiv.Perm α ↦ Measurable ⇑σ) ?_ (fun σ hσ ↦ ?_)
    (fun σ hσ ↦ ?_) n
  · rw [Equiv.Perm.coe_one]
    exact measurable_id
  · rw [Equiv.Perm.coe_mul, MeasurableEquiv.coe_toEquiv]
    exact hσ.comp e.measurable
  · rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, MeasurableEquiv.coe_toEquiv_symm]
    exact hσ.comp e.symm.measurable

/-- Natural powers of a measurable automorphism, as a permutation, are its iterates. -/
theorem MeasurableEquiv.toEquiv_zpow_natCast_apply {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α)
    (n : ℕ) (x : α) : (e.toEquiv ^ (n : ℤ)) x = e^[n] x := by
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, MeasurableEquiv.coe_toEquiv]

/-- The restriction of a measurable automorphism to an invariant set, which need not be measurable.
This is `Equiv.Perm.subtypePerm` for measurable equivalences. -/
def MeasurableEquiv.subtypePerm {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α) {s : Set α}
    (hs : ∀ x, e x ∈ s ↔ x ∈ s) : s ≃ᵐ s where
  toEquiv := Equiv.Perm.subtypePerm (p := (· ∈ s)) e.toEquiv hs
  measurable_toFun := (e.measurable.comp measurable_subtypeVal).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtypeVal).subtype_mk

@[simp]
theorem MeasurableEquiv.coe_subtypePerm_apply {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α)
    {s : Set α} (hs : ∀ x, e x ∈ s ↔ x ∈ s) (x : s) : (e.subtypePerm hs x : α) = e x :=
  (rfl)

@[simp]
theorem MeasurableEquiv.coe_subtypePerm_symm_apply {α : Type*} [MeasurableSpace α] (e : α ≃ᵐ α)
    {s : Set α} (hs : ∀ x, e x ∈ s ↔ x ∈ s) (x : s) :
    ((e.subtypePerm hs).symm x : α) = e.symm x :=
  (rfl)
