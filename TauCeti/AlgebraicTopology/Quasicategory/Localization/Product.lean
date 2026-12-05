/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Localizations and products with a simplicial set

Let `f : C ⟶ D` be a localization of a simplicial set `C` at a set `W` of edges, and let `K` be a
simplicial set. Then `K ◁ f : K ⊗ C ⟶ K ⊗ D` is a localization of `K ⊗ C` at the edges
`(σ₀ k, w)` with `k` a vertex of `K` and `w ∈ W`, and symmetrically for `f ▷ K`. The edges
`(σ₀ k, w)` are the edges of `W` in the copies `{k} ⊗ C` of `C`: localizing `K ⊗ C` at them inverts
`W` in each such copy, and nothing more.

The proof curries: the functor quasicategory `Fun(K ⊗ D, E)` is isomorphic to
`Fun(D, Fun(K, E))` (`CategoryTheory.MonoidalClosed.ihomCurryIso`), compatibly with precomposition
(`CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`), and it acts on
vertices by currying (`SSet.ihomObj₀Equiv_ihomCurry_app`). Under this isomorphism, a map
`K ⊗ C ⟶ E` sends the edges `(σ₀ k, w)` to equivalences exactly when its curried form
`C ⟶ Fun(K, E)` sends `W` to equivalences, since equivalences of `Fun(K, E)` are tested
pointwise (`SSet.Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt`). So precomposition with
`K ◁ f` is identified with precomposition with `f` for the quasicategory `Fun(K, E)`, which is a
categorical equivalence onto the functors inverting `W` because `f` is a localization.

This is the input for products of localizations, which describe the fibres of the localization of
the operator category of a symmetric monoidal category at the tuples of weak equivalences.

## Main results

* `SSet.IsLocalization.whiskerLeft`: `K ◁ f` is a localization at `Set.range (K.σ 0) ×ˢ W`.
* `SSet.IsLocalization.whiskerRight`: `f ▷ K` is a localization at `W ×ˢ Set.range (K.σ 0)`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 7.1.13.
* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

variable {C D : SSet.{u}}

section

variable {X : SSet.{u}} {W : Set (C _⦋1⦌)} {W' : Set (X _⦋1⦌)} {E E' : SSet.{u}}

/-- An isomorphism `Fun(X, E) ≅ Fun(C, E')` matching the maps `X ⟶ E` inverting `W'` with the maps
`C ⟶ E'` inverting `W` restricts to an isomorphism of the full subcomplexes they span. -/
private noncomputable def functorsInvertingIsoOfIso (Ψ : (ihom X).obj E ≅ (ihom C).obj E')
    (hΨ : ∀ v : ((ihom X).obj E) _⦋0⦌,
      (∀ w ∈ W', ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence) ↔
        ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ (Ψ.hom.app _ v))).IsEquivalence) :
    (functorsInverting W' E : SSet) ≅ (functorsInverting W E' : SSet) where
  hom := Subcomplex.lift ((functorsInverting W' E).ι ≫ Ψ.hom)
    ((range_le_functorsInverting_iff _ _).2 fun v ↦
      (hΨ _).1 ((mem_functorsInverting_obj_zero_iff _ _).1 v.property))
  inv := Subcomplex.lift ((functorsInverting W E').ι ≫ Ψ.inv)
    ((range_le_functorsInverting_iff _ _).2 fun v ↦ (hΨ _).2 (by
      have key (y) : Ψ.hom.app (Opposite.op ⦋0⦌) (Ψ.inv.app _ y) = y := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id]
        rfl
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, key]
      exact (mem_functorsInverting_obj_zero_iff _ _).1 v.property))
  hom_inv_id := by
    rw [← cancel_mono (functorsInverting W' E).ι]
    simp
  inv_hom_id := by
    rw [← cancel_mono (functorsInverting W E').ι]
    simp

/-- The restricted isomorphism is the restriction of `Ψ`. -/
private lemma functorsInvertingIsoOfIso_hom_ι (Ψ : (ihom X).obj E ≅ (ihom C).obj E') (hΨ) :
    (functorsInvertingIsoOfIso (W := W) (W' := W') Ψ hΨ).hom ≫ (functorsInverting W E').ι =
      (functorsInverting W' E).ι ≫ Ψ.hom := by
  simp [functorsInvertingIsoOfIso]

end

namespace IsLocalization

variable {W : Set (C _⦋1⦌)}

/-- The common part of the proofs of `SSet.IsLocalization.whiskerLeft` and
`SSet.IsLocalization.whiskerRight`: a map `f'` is a localization at `W'` when its functor
quasicategories are identified, compatibly with precomposition, with those of a localization `f`
at `W` valued in `Fun(K, -)`, in a way matching the maps inverting `W'` with those inverting `W`. -/
private theorem of_ihomIso {X Y : SSet.{u}} {f : C ⟶ D} (hf : IsLocalization f W) (K : SSet.{u})
    {f' : X ⟶ Y} {W' : Set (X _⦋1⦌)}
    (hW' : ∀ w ∈ W', IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f')))
    (Φ : ∀ E : SSet.{u}, (ihom Y).obj E ≅ (ihom D).obj ((ihom K).obj E))
    (Ψ : ∀ E : SSet.{u}, (ihom X).obj E ≅ (ihom C).obj ((ihom K).obj E))
    (hΦΨ : ∀ E : SSet.{u}, (pre f').app E ≫ (Ψ E).hom = (Φ E).hom ≫ (pre f).app ((ihom K).obj E))
    (hΨ : ∀ (E : SSet.{u}) [Quasicategory E] (v : ((ihom X).obj E) _⦋0⦌),
      (∀ w ∈ W', ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence) ↔
        ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ ((Ψ E).hom.app _ v))).IsEquivalence) :
    IsLocalization f' W' where
  isIso_homotopyCategoryHomMk_map := hW'
  isCategoricalEquivalence E _ := by
    -- `Ψ E` restricts to an isomorphism `ψ` of the full subquasicategories of inverting maps,
    -- through which precomposition with `f'` becomes precomposition with `f`.
    let ψ := functorsInvertingIsoOfIso (Ψ E) (hΨ E)
    have hψ : functorsInverting.precomp f' hW' E ≫ ψ.hom =
        (Φ E).hom ≫ functorsInverting.precomp f hf.isIso_homotopyCategoryHomMk_map _ := by
      rw [← cancel_mono (functorsInverting W ((ihom K).obj E)).ι]
      simp [ψ, functorsInvertingIsoOfIso_hom_ι, hΦΨ]
    let A : QCat.{u} := ⟨(ihom Y).obj E, inferInstance⟩
    let A' : QCat.{u} := ⟨(ihom D).obj ((ihom K).obj E), inferInstance⟩
    let B : QCat.{u} := ⟨functorsInverting W' E, inferInstance⟩
    let B' : QCat.{u} := ⟨functorsInverting W ((ihom K).obj E), inferInstance⟩
    have heq : ObjectProperty.homMk (X := A) (Y := B) (functorsInverting.precomp f' hW' E) ≫
        ObjectProperty.homMk (X := B) (Y := B') ψ.hom =
        (ObjectProperty.isoMk (P := Quasicategory) (X := A) (Y := A') (Φ E)).hom ≫
          ObjectProperty.homMk (X := A') (Y := B')
            (functorsInverting.precomp f hf.isIso_homotopyCategoryHomMk_map _) := by
      ext1
      exact hψ
    have h : QCat.IsCategoricalEquivalence
        (ObjectProperty.homMk (X := A) (Y := B) (functorsInverting.precomp f' hW' E) ≫
          ObjectProperty.homMk (X := B) (Y := B') ψ.hom) :=
      heq ▸ (QCat.IsCategoricalEquivalence.of_isIso
        (ObjectProperty.isoMk (P := Quasicategory) (X := A) (Y := A') (Φ E)).hom).comp
        (hf.isCategoricalEquivalence ((ihom K).obj E))
    exact (QCat.IsCategoricalEquivalence.of_isIso
      (ObjectProperty.isoMk (P := Quasicategory) (X := B) (Y := B') ψ).hom).of_comp_right h

/-- **Localization commutes with products by a simplicial set, on the left.** If `f : C ⟶ D` is a
localization at `W`, then `K ◁ f : K ⊗ C ⟶ K ⊗ D` is a localization at the edges `(σ₀ k, w)` of
`K ⊗ C` with `k` a vertex of `K` and `w ∈ W`. -/
theorem whiskerLeft {f : C ⟶ D} (hf : IsLocalization f W) (K : SSet.{u}) :
    IsLocalization (K ◁ f) (Set.range (K.σ 0) ×ˢ W) := by
  refine hf.of_ihomIso K ?_ (fun E ↦ ihomCurryIso K D E) (fun E ↦ ihomCurryIso K C E)
    (fun E ↦ pre_whiskerLeft_app_comp_ihomCurryIso_hom E f) fun E _ v ↦ ?_
  · rintro ⟨_, w⟩ ⟨⟨k, rfl⟩, hw⟩
    -- The edge `(σ₀ k, f w)` is the image of `f w` under the inclusion of `{k} ⊗ D`.
    have := hf.isIso_homotopyCategoryHomMk_map w hw
    have h : IsIso ((mapHomotopyCategory (lift (const k) (𝟙 D))).map
        (HomotopyCategory.homMk ((Edge.mk' w).map f))) := inferInstance
    rw [mapHomotopyCategory_map_homMk] at h
    refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq ?_).1 h
    -- Both edges are the pair `(σ₀ k, f w)`: the simplices of `K ⊗ D` are pairs of simplices.
    change ((const k : D ⟶ K).app _ (f.app _ w), f.app _ w) = (K.σ 0 k, f.app _ w)
    rw [const_app_one, Edge.id_edge]
  · rw [ihomCurryIso_hom, ihomObj₀Equiv_ihomCurry_app]
    -- At the vertex `k` of `K`, the image of the edge `w` of `C` is that of `(σ₀ k, w)`.
    have key (k : K _⦋0⦌) (w : C _⦋1⦌) :
        (((Edge.mk' w).map (curry (ihomObj₀Equiv _ E v))).map (evalAt k E)).edge =
          ((Edge.mk' ((K.σ 0 k, w) : (K ⊗ C) _⦋1⦌)).map (ihomObj₀Equiv _ E v)).edge := by
      simp only [Edge.map_edge, Edge.mk'_edge, evalAt_app_curry_app, const_app_one, Edge.id_edge]
    constructor
    · intro h w hw
      rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
      exact fun k ↦ (Edge.isEquivalence_iff_of_edge_eq (key k w)).2 (h _ ⟨⟨k, rfl⟩, hw⟩)
    · rintro h ⟨_, w⟩ ⟨⟨k, rfl⟩, hw⟩
      exact (Edge.isEquivalence_iff_of_edge_eq (key k w)).1
        ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 (h w hw) k)

/-- **Localization commutes with products by a simplicial set, on the right.** If `f : C ⟶ D` is a
localization at `W`, then `f ▷ K : C ⊗ K ⟶ D ⊗ K` is a localization at the edges `(w, σ₀ k)` of
`C ⊗ K` with `w ∈ W` and `k` a vertex of `K`. -/
theorem whiskerRight {f : C ⟶ D} (hf : IsLocalization f W) (K : SSet.{u}) :
    IsLocalization (f ▷ K) (W ×ˢ Set.range (K.σ 0)) := by
  refine hf.of_ihomIso K ?_ (fun E ↦ asIso ((pre (β_ K D).hom).app E) ≪≫ ihomCurryIso K D E)
    (fun E ↦ asIso ((pre (β_ K C).hom).app E) ≪≫ ihomCurryIso K C E) (fun E ↦ ?_)
    fun E _ v ↦ ?_
  · rintro ⟨w, _⟩ ⟨hw, ⟨k, rfl⟩⟩
    -- The edge `(f w, σ₀ k)` is the image of `f w` under the inclusion of `D ⊗ {k}`.
    have := hf.isIso_homotopyCategoryHomMk_map w hw
    have h : IsIso ((mapHomotopyCategory (lift (𝟙 D) (const k))).map
        (HomotopyCategory.homMk ((Edge.mk' w).map f))) := inferInstance
    rw [mapHomotopyCategory_map_homMk] at h
    refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq ?_).1 h
    -- Both edges are the pair `(f w, σ₀ k)`: the simplices of `D ⊗ K` are pairs of simplices.
    change (f.app _ w, (const k : D ⟶ K).app _ (f.app _ w)) = (f.app _ w, K.σ 0 k)
    rw [const_app_one, Edge.id_edge]
  · simp only [Iso.trans_hom, asIso_hom]
    rw [← NatTrans.comp_app_assoc, ← pre_map, ← BraidedCategory.braiding_naturality_right, pre_map,
      NatTrans.comp_app_assoc, pre_whiskerLeft_app_comp_ihomCurryIso_hom, Category.assoc]
  · obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ E).symm.surjective v
    rw [Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply, asIso_hom, ihomCurryIso_hom,
      ihomObj₀Equiv_ihomCurry_app, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    -- At the vertex `k` of `K`, the image of the edge `w` of `C` is that of `(w, σ₀ k)`.
    have key (k : K _⦋0⦌) (w : C _⦋1⦌) :
        (((Edge.mk' w).map (curry ((β_ K C).hom ≫ g))).map (evalAt k E)).edge =
          ((Edge.mk' ((w, K.σ 0 k) : (C ⊗ K) _⦋1⦌)).map g).edge := by
      simp only [Edge.map_edge, Edge.mk'_edge, evalAt_app_curry_app, const_app_one, Edge.id_edge]
      -- The braiding swaps the two components of a simplex of `K ⊗ C`.
      rfl
    constructor
    · intro h w hw
      rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
      exact fun k ↦ (Edge.isEquivalence_iff_of_edge_eq (key k w)).2 (h _ ⟨hw, ⟨k, rfl⟩⟩)
    · rintro h ⟨w, _⟩ ⟨hw, ⟨k, rfl⟩⟩
      exact (Edge.isEquivalence_iff_of_edge_eq (key k w)).1
        ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 (h w hw) k)

end IsLocalization

end SSet
