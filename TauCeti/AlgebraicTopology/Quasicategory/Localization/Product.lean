/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Composition
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Products of localizations of simplicial sets

This file shows that localizations of simplicial sets are stable under products: first with a
fixed simplicial set (`K ◁ f` and `f ▷ K`), then for a product `f ⊗ₘ g` of two localizations, and
for a finite product `Pi.map f` of localizations.

Let `f : C ⟶ D` be a localization of a simplicial set `C` at a set `W` of edges, and let `K` be a
simplicial set. Then `K ◁ f : K ⊗ C ⟶ K ⊗ D` is a localization of `K ⊗ C` at the edges
`(σ₀ k, w)` with `k` a vertex of `K` and `w ∈ W`, and symmetrically for `f ▷ K`. The edges
`(σ₀ k, w)` are the edges of `W` in the copies `{k} ⊗ C` of `C`: localizing `K ⊗ C` at them
universally inverts `W` in each such copy, without imposing additional independent inversion
conditions.

The proof curries: the functor quasicategory `Fun(K ⊗ D, E)` is isomorphic to
`Fun(D, Fun(K, E))` (`CategoryTheory.MonoidalClosed.ihomCurryIso`), compatibly with precomposition
(`CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`), and it acts on
vertices by currying (`SSet.ihomObj₀Equiv_ihomCurry_app`). Under this isomorphism, a map
`K ⊗ C ⟶ E` sends the edges `(σ₀ k, w)` to equivalences exactly when its curried form
`C ⟶ Fun(K, E)` sends `W` to equivalences, since equivalences of `Fun(K, E)` are tested
pointwise (`SSet.Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt`). So precomposition with
`K ◁ f` is identified with precomposition with `f` for the quasicategory `Fun(K, E)`, which is a
categorical equivalence onto the functors inverting `W` because `f` is a localization.

A product `f ⊗ₘ g` of two localizations is the composite of `f ▷ C'` and `D ◁ g`, so it is a
localization at the edges of `W` and of `W'` in the copies of `C` and of `C'`
(`SSet.IsLocalization.comp`). The second stage needs that a map `h : D ⊗ C' ⟶ E` inverting the
edges of `W'` in the copies `{d} ⊗ C'`, for vertices `d` in the image of `f`, inverts them in the
copies `{d} ⊗ C'` for every vertex `d` of `D`: curried, this says that precomposition with `f`
reflects equivalences of functor quasicategories, which holds as it is fully faithful on homotopy
categories.

The localization `f ⊗ₘ g` also inverts every edge `(a, b)` with `a` marked or degenerate and `b`
marked or degenerate, since `(a, b)` is the composite of `(a, σ₀ b₀)` and `(σ₀ a₁, b)` in the
homotopy category; so it is a localization at these edges too
(`SSet.IsLocalization.of_subset`). In this form the statement passes to finite products by
induction on the index type: a product indexed by `Option α` is the product of its factor at
`none` with the product of the others. Finite products of localizations describe the fibres of
the localization of the operator category of a symmetric monoidal category at the tuples of weak
equivalences, and the products of fibres in its Segal condition.

## Main results

* `SSet.IsLocalization.whiskerLeft`: `K ◁ f` is a localization at `Set.range (K.σ 0) ×ˢ W`.
* `SSet.IsLocalization.whiskerRight`: `f ▷ K` is a localization at `W ×ˢ Set.range (K.σ 0)`.
* `SSet.IsLocalization.tensorHom`: `f ⊗ₘ g` is a localization at
  `W ×ˢ Set.range (C'.σ 0) ∪ Set.range (C.σ 0) ×ˢ W'`.
* `SSet.IsLocalization.tensorHom_prod`: `f ⊗ₘ g` is a localization at
  `(W ∪ Set.range (C.σ 0)) ×ˢ (W' ∪ Set.range (C'.σ 0))`.
* `SSet.IsLocalization.piMap`: for a finite family of localizations `f i` at `W i`, `Pi.map f` is a
  localization at the edges whose every component `i` is in `W i` or degenerate.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 7.1.13.
* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
* Mathlib's `CategoryTheory.Functor.IsLocalization.pi` (Joël Riou), the same statement for
  localizations of categories, whose induction on the finite index type `piMap` follows.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {C D : SSet.{u}}

/-- Currying identifies maps inverting the edges `(σ₀ k, w)` with maps sending `W` to
pointwise equivalences in the functor quasicategory. -/
lemma forall_isEquivalence_map_prod_range_σ_zero_iff {K E : SSet.{u}} [Quasicategory E]
    (W : Set (C _⦋1⦌)) (g : K ⊗ C ⟶ E) :
    (∀ e ∈ Set.range (K.σ 0) ×ˢ W, ((Edge.mk' e).map g).IsEquivalence) ↔
      ∀ w ∈ W, ((Edge.mk' w).map (curry g)).IsEquivalence := by
  have key (k : K _⦋0⦌) (w : C _⦋1⦌) :
      (((Edge.mk' w).map (curry g)).map (evalAt k E)).edge =
        ((Edge.mk' ((K.σ 0 k, w) : (K ⊗ C) _⦋1⦌)).map g).edge := by
    simp only [Edge.map_edge, Edge.mk'_edge, evalAt_app_curry_app, const_app_one, Edge.id_edge]
  constructor
  · intro h w hw
    rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    exact fun k ↦ (Edge.isEquivalence_iff_of_edge_eq (key k w)).2 (h _ ⟨⟨k, rfl⟩, hw⟩)
  · rintro h ⟨_, w⟩ ⟨⟨k, rfl⟩, hw⟩
    exact (Edge.isEquivalence_iff_of_edge_eq (key k w)).1
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 (h w hw) k)

namespace IsLocalization

variable {W : Set (C _⦋1⦌)}

/-- **Localization commutes with products by a simplicial set, on the left.** If `f : C ⟶ D` is a
localization at `W`, then `K ◁ f : K ⊗ C ⟶ K ⊗ D` is a localization at the edges `(σ₀ k, w)` of
`K ⊗ C` with `k` a vertex of `K` and `w ∈ W`. -/
theorem whiskerLeft {f : C ⟶ D} (hf : IsLocalization f W) (K : SSet.{u}) :
    IsLocalization (K ◁ f) (Set.range (K.σ 0) ×ˢ W) := by
  refine hf.of_functorCategoryIso (fun E ↦ (ihom K).obj E) (fun _ _ ↦ inferInstance) ?_
    (fun E ↦ ihomCurryIso K D E) (fun E ↦ ihomCurryIso K C E)
    (fun E ↦ pre_whiskerLeft_app_comp_ihomCurryIso_hom E f) fun E _ v ↦ ?_
  · rintro ⟨_, w⟩ ⟨⟨k, rfl⟩, hw⟩
    -- The edge `(σ₀ k, f w)` is the image of `f w` under the inclusion of `{k} ⊗ D`.
    have h := isIso_homotopyCategoryHomMk_map_comp W
      hf.isIso_homotopyCategoryHomMk_map (lift (const k) (𝟙 D)) w hw
    refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq ?_).1 h
    simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply,
      lift_const_id_app_one, Edge.id_edge]
    exact (SSet.whiskerLeft_app_apply K f (K.σ 0 k, w)).symm
  · rw [ihomCurryIso_hom, ihomObj₀Equiv_ihomCurry_app]
    exact forall_isEquivalence_map_prod_range_σ_zero_iff W _

/-- **Localization commutes with products by a simplicial set, on the right.** If `f : C ⟶ D` is a
localization at `W`, then `f ▷ K : C ⊗ K ⟶ D ⊗ K` is a localization at the edges `(w, σ₀ k)` of
`C ⊗ K` with `w ∈ W` and `k` a vertex of `K`. -/
theorem whiskerRight {f : C ⟶ D} (hf : IsLocalization f W) (K : SSet.{u}) :
    IsLocalization (f ▷ K) (W ×ˢ Set.range (K.σ 0)) := by
  have h := (hf.whiskerLeft K).of_iso (β_ K C) (β_ K D)
  have hmap : (β_ K C).inv ≫ (K ◁ f) ≫ (β_ K D).hom = f ▷ K := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  have hW : (β_ K C).hom.app _ '' (Set.range (K.σ 0) ×ˢ W) =
      W ×ˢ Set.range (K.σ 0) :=
    (Set.image_congr fun p _ ↦ Functor.Monoidal.braiding_hom_app_apply p).trans
      (Set.image_swap_prod _ _)
  rwa [hmap, hW] at h

/-- **Products of localizations.** If `f : C ⟶ D` is a localization at `W` and `g : C' ⟶ D'` is a
localization at `W'`, then `f ⊗ₘ g : C ⊗ C' ⟶ D ⊗ D'` is a localization of `C ⊗ C'` at the edges
`(w, σ₀ c')` and `(σ₀ c, w')` with `w ∈ W`, `w' ∈ W'`, and `c` and `c'` vertices of `C` and `C'`. -/
theorem tensorHom {C' D' : SSet.{u}} {W' : Set (C' _⦋1⦌)} {f : C ⟶ D} {g : C' ⟶ D'}
    (hf : IsLocalization f W) (hg : IsLocalization g W') :
    IsLocalization (f ⊗ₘ g) (W ×ˢ Set.range (C'.σ 0) ∪ Set.range (C.σ 0) ×ˢ W') := by
  -- Localize in two stages: `f ⊗ₘ g = f ▷ C' ≫ D ◁ g`.
  rw [tensorHom_def]
  refine (hf.whiskerRight C').comp (hg.whiskerLeft D) ?_ fun E _ h hh ↦ ?_
  · rintro ⟨_, w⟩ ⟨⟨c, rfl⟩, hw⟩
    exact ⟨⟨f.app _ c, (NatTrans.naturality_apply f _ c).symm⟩, hw⟩
  · -- Curried, `h` sends `W'` to edges of `Fun(D, E)` whose images in `Fun(C, E)` are
    -- equivalences. Precomposition with the localization `f` reflects equivalences.
    refine (forall_isEquivalence_map_prod_range_σ_zero_iff W' h).2 fun w hw ↦ ?_
    have h' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
      ((forall_isEquivalence_map_prod_range_σ_zero_iff W' (f ▷ C' ≫ h)).1 hh w hw)
    rw [← curry_pre_app, Edge.map_comp, ← mapHomotopyCategory_map_homMk] at h'
    -- `h'` is stated for the internal hom of `curry`, which agrees with that of `pre` only up to
    -- unfolding the instances, so instance search does not find it and it is passed explicitly.
    exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
      (@Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _
        (hf.fullyFaithfulMapHomotopyCategoryPreApp E) _ _ _ h')

/-- **Products of localizations, at the pairs of marked or degenerate edges.** If `f : C ⟶ D` is a
localization at `W` and `g : C' ⟶ D'` is a localization at `W'`, then `f ⊗ₘ g` is a localization
of `C ⊗ C'` at the edges `(a, b)` with `a` in `W` or degenerate and `b` in `W'` or degenerate.

This enlarges the marked edges of `SSet.IsLocalization.tensorHom`: an edge `(a, b)` is the composite
of `(a, σ₀ b₀)` and `(σ₀ a₁, b)` in the homotopy category, so `f ⊗ₘ g` inverts it. -/
theorem tensorHom_prod {C' D' : SSet.{u}} {W' : Set (C' _⦋1⦌)} {f : C ⟶ D} {g : C' ⟶ D'}
    (hf : IsLocalization f W) (hg : IsLocalization g W') :
    IsLocalization (f ⊗ₘ g) ((W ∪ Set.range (C.σ 0)) ×ˢ (W' ∪ Set.range (C'.σ 0))) := by
  have h := hf.tensorHom hg
  -- `f ⊗ₘ g` inverts the marked edges of `h` and the degenerate edges.
  have key (w : (C ⊗ C') _⦋1⦌)
      (hw : w ∈ W ×ˢ Set.range (C'.σ 0) ∪ Set.range (C.σ 0) ×ˢ W' ∪
        Set.range ((C ⊗ C').σ 0)) :
      IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (f ⊗ₘ g))) := by
    rcases hw with hw | ⟨x, rfl⟩
    · exact h.isIso_homotopyCategoryHomMk_map w hw
    · exact Edge.isIso_homotopyCategoryHomMk_map_mk'_σ_zero _ x
  refine h.of_subset ?_ fun ⟨a, b⟩ ⟨ha, hb⟩ ↦
    Edge.isIso_homotopyCategoryHomMk_map_mk'_tensor _ a b (key _ ?_) (key _ ?_)
  · rintro ⟨a, b⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
    exacts [⟨Or.inl ha, Or.inr hb⟩, ⟨Or.inr ha, Or.inl hb⟩]
  · rcases ha with ha | ⟨c, rfl⟩
    · exact Or.inl (Or.inl ⟨ha, _, rfl⟩)
    · exact Or.inr ⟨(c, C'.δ 1 b), rfl⟩
  · rcases hb with hb | ⟨c', rfl⟩
    · exact Or.inl (Or.inr ⟨⟨_, rfl⟩, hb⟩)
    · exact Or.inr ⟨(C.δ 0 a, c'), rfl⟩

/-! ### Finite products of localizations -/

/-- In a product `∏ᶜ C`, the degenerate edges are among the edges whose every component is marked
or degenerate, since the components of a degenerate edge are degenerate. -/
private lemma pi_union_range_σ_zero {ι : Type*} {C : ι → SSet.{u}} [HasProduct C]
    (W : ∀ i, Set ((C i) _⦋1⦌)) :
    {x : (∏ᶜ C) _⦋1⦌ | ∀ i, (Pi.π C i).app _ x ∈ W i ∪ Set.range ((C i).σ 0)} ∪
        Set.range ((∏ᶜ C).σ 0) =
      {x : (∏ᶜ C) _⦋1⦌ | ∀ i, (Pi.π C i).app _ x ∈ W i ∪ Set.range ((C i).σ 0)} := by
  refine Set.union_eq_left.2 ?_
  rintro _ ⟨x, rfl⟩ i
  exact Or.inr ⟨_, (σ_naturality_apply (Pi.π C i) 0 x).symm⟩

/-- `SSet.IsLocalization.piMap` for an empty family: `∏ᶜ C` is terminal, so all its edges are
degenerate, and `Pi.map f` is an isomorphism. -/
private lemma piMap_pempty {C D : PEmpty.{w + 1} → SSet.{u}} (W : ∀ i, Set ((C i) _⦋1⦌))
    (f : ∀ i, C i ⟶ D i) :
    IsLocalization (Limits.Pi.map f)
      {x | ∀ i, (Pi.π C i).app _ x ∈ W i ∪ Set.range ((C i).σ 0)} := by
  have hW (w : (∏ᶜ C) _⦋1⦌) (_ : w ∈ {x : (∏ᶜ C) _⦋1⦌ | ∀ i,
      (Pi.π C i).app _ x ∈ W i ∪ Set.range ((C i).σ 0)}) :
      IsIso (HomotopyCategory.homMk (Edge.mk' w)) := by
    have hw : w = (∏ᶜ C).σ 0 ((∏ᶜ C).δ 1 w) :=
      yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i ↦ i.elim)
    rw [Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (e := Edge.mk' w)
      (e' := Edge.id ((∏ᶜ C).δ 1 w)) (by rw [Edge.mk'_edge, Edge.id_edge]; exact hw),
      HomotopyCategory.homMk_id]
    infer_instance
  have : ∀ i, IsIso (f i) := fun i ↦ i.elim
  simpa using (isLocalization_id _ hW).of_iso (Iso.refl _) (asIso (Limits.Pi.map f))

/-- The step of `SSet.IsLocalization.piMap` along an equivalence `e : α ≃ β` of index types:
products indexed by `β` are reindexed by `Pi.reindex e`. -/
private lemma piMap_of_equiv {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    {C D : β → SSet.{u}} {W : ∀ b, Set ((C b) _⦋1⦌)} {f : ∀ b, C b ⟶ D b}
    (h : IsLocalization (Limits.Pi.map (f := C ∘ e) (g := D ∘ e) fun a ↦ f (e a))
      {x | ∀ a, (Pi.π (C ∘ e) a).app _ x ∈ W (e a) ∪ Set.range ((C (e a)).σ 0)}) :
    IsLocalization (Limits.Pi.map f)
      {x | ∀ b, (Pi.π C b).app _ x ∈ W b ∪ Set.range ((C b).σ 0)} := by
  have h' := h.of_iso (Pi.reindex e C) (Pi.reindex e D)
  have hmap : (Pi.reindex e C).inv ≫
      Limits.Pi.map (f := C ∘ e) (g := D ∘ e) (fun a ↦ f (e a)) ≫ (Pi.reindex e D).hom =
      Limits.Pi.map f := Pi.hom_ext _ _ fun b ↦ by
    obtain ⟨a, rfl⟩ := e.surjective b
    simp
  rw [hmap, Set.image_eq_preimage_of_inverse (Iso.hom_inv_id_app_apply (Pi.reindex e C) _)
    (Iso.inv_hom_id_app_apply (Pi.reindex e C) _)] at h'
  convert h' using 1
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← NatTrans.comp_app_apply, Pi.reindex_inv_π]
  exact e.forall_congr_right.symm

/-- The step of `SSet.IsLocalization.piMap` from `α` to `Option α`: the product indexed by
`Option α` is the product of the factor at `none` with the product of the others. -/
private lemma piMap_option {α : Type*} [Finite α]
    {C D : Option α → SSet.{u}} {W : ∀ o, Set ((C o) _⦋1⦌)} {f : ∀ o, C o ⟶ D o}
    (hnone : IsLocalization (f none) (W none))
    (hsome : IsLocalization (Limits.Pi.map fun a ↦ f (some a))
      {x | ∀ a, (Pi.π (fun a ↦ C (some a)) a).app _ x ∈ W (some a) ∪
        Set.range ((C (some a)).σ 0)}) :
    IsLocalization (Limits.Pi.map f)
      {x | ∀ o, (Pi.π C o).app _ x ∈ W o ∪ Set.range ((C o).σ 0)} := by
  let I (X : Option α → SSet.{u}) : X none ⊗ ∏ᶜ (fun a ↦ X (some a)) ≅ ∏ᶜ X :=
    { hom := Pi.lift fun o ↦ match o with
        | none => fst _ _
        | some a => snd _ _ ≫ Pi.π _ a
      inv := lift (Pi.π X none) (Pi.lift fun a ↦ Pi.π X (some a))
      hom_inv_id := by ext1 <;> [simp; exact Pi.hom_ext _ _ fun a ↦ by simp]
      inv_hom_id := Pi.hom_ext _ _ fun o ↦ by cases o <;> simp }
  have h' := (hnone.tensorHom_prod hsome).of_iso (I C) (I D)
  have hmap : (I C).inv ≫ (f none ⊗ₘ Limits.Pi.map fun a ↦ f (some a)) ≫ (I D).hom =
      Limits.Pi.map f :=
    Pi.hom_ext _ _ fun o ↦ by cases o <;> simp [I]
  rw [hmap, pi_union_range_σ_zero, Set.image_eq_preimage_of_inverse
    (Iso.hom_inv_id_app_apply (I C) _) (Iso.inv_hom_id_app_apply (I C) _)] at h'
  convert h' using 1
  refine Set.ext fun x ↦ ?_
  -- The components of `(I C).inv x` are the component of `x` at `none` and the family of its
  -- components at the `some a`.
  have h₁ : ((I C).inv.app _ x).1 = (Pi.π C none).app _ x := by
    rw [← Functor.Monoidal.fst_app_apply, ← NatTrans.comp_app_apply]
    simp [I]
  have h₂ (a : α) :
      (Pi.π (fun a ↦ C (some a)) a).app _ ((I C).inv.app _ x).2 = (Pi.π C (some a)).app _ x := by
    rw [← Functor.Monoidal.snd_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    simp [I]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Option.forall]
  exact and_congr (by rw [h₁]) (forall_congr' fun a ↦ by rw [h₂ a])

/-- **Finite products of localizations.** If `f i : C i ⟶ D i` is a localization at `W i` for
every `i` of a finite type, then `Pi.map f : ∏ᶜ C ⟶ ∏ᶜ D` is a localization of `∏ᶜ C` at the
edges whose every component is in `W i` or degenerate.

For instance, a product of `n` copies of a localization of the nerve of a category at a class of
maps containing the identities is a localization at the families of `n` maps of the class. -/
theorem piMap {ι : Type w} [Finite ι] {C D : ι → SSet.{u}} {W : ∀ i, Set ((C i) _⦋1⦌)}
    {f : ∀ i, C i ⟶ D i} (hf : ∀ i, IsLocalization (f i) (W i)) :
    IsLocalization (Limits.Pi.map f)
      {x | ∀ i, (Pi.π C i).app _ x ∈ W i ∪ Set.range ((C i).σ 0)} := by
  -- Induction on the finite index type, as for `CategoryTheory.Functor.IsLocalization.pi`.
  refine Finite.induction_empty_option (P := fun κ : Type w ↦ ∀ [Finite κ] (C D : κ → SSet.{u})
      (W : ∀ k, Set ((C k) _⦋1⦌)) (f : ∀ k, C k ⟶ D k), (∀ k, IsLocalization (f k) (W k)) →
        IsLocalization (Limits.Pi.map f)
          {x | ∀ k, (Pi.π C k).app _ x ∈ W k ∪ Set.range ((C k).σ 0)})
    ?_ ?_ ?_ ι C D W f hf
  · intro α β e h _ C D W f hf
    have : Finite α := .of_equiv β e.symm
    exact piMap_of_equiv e (h _ _ _ _ fun a ↦ hf (e a))
  · intro _ C D W f _
    exact piMap_pempty W f
  · intro α _ h _ C D W f hf
    exact piMap_option (hf none) (h _ _ _ _ fun a ↦ hf (some a))

end IsLocalization

end SSet
