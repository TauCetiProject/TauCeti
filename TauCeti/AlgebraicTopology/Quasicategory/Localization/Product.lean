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
fixed simplicial set (`K ◁ f` and `f ▷ K`), then for a product `f ⊗ₘ g` of two localizations.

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
categories. Products of localizations describe the
fibres of the localization of the operator category of a symmetric monoidal category at the
tuples of weak equivalences.

## Main results

* `SSet.IsLocalization.whiskerLeft`: `K ◁ f` is a localization at `Set.range (K.σ 0) ×ˢ W`.
* `SSet.IsLocalization.whiskerRight`: `f ▷ K` is a localization at `W ×ˢ Set.range (K.σ 0)`.
* `SSet.IsLocalization.tensorHom`: `f ⊗ₘ g` is a localization at
  `W ×ˢ Set.range (C'.σ 0) ∪ Set.range (C.σ 0) ×ˢ W'`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 7.1.13.
* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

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

end IsLocalization

end SSet
