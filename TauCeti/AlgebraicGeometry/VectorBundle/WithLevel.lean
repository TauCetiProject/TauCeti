/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.CategoryTheory.Comma.StructuredArrow.Core
import TauCeti.CategoryTheory.Comma.Projection

/-!
# The groupoid of vector bundles with level structure

Let `i : N ⟶ X` be a morphism of schemes, for instance the inclusion of a finite subscheme of a
curve. A _full level structure_ along `i` on a vector bundle `V` of rank `n` on `X` is a
trivialization `i^* V ≅ 𝒪_N^n`. This file defines the groupoid of pairs `(V, φ)` of a bundle with a
level structure. An isomorphism `(V, φ) ≅ (W, ψ)` is an isomorphism `e : V ≅ W` of bundles with
`φ = ψ ∘ i^* e`.

These are the groupoids of points of the stack of vector bundles with level structure, see
`TauCeti.AlgebraicGeometry.vectorBundleLevelStack.objEquiv`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.WithLevel`: the groupoid, with
  `WithLevel.bundle` and `WithLevel.trivialization` for the components of its objects. Objects and
  morphisms are constructed by `CategoryTheory.CostructuredArrow.coreMk`,
  `CategoryTheory.CostructuredArrow.coreHomMk` and `CategoryTheory.CostructuredArrow.coreIsoMk`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.WithLevel.pullback`: the pullback
  along a commutative square. It contains the restriction of a level structure to `N' ⟶ N` and
  the pullback of bundles along `X' ⟶ X`, and it is an equivalence if the square consists of
  isomorphisms `N' ≅ N` and `X' ≅ X`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open _root_.AlgebraicGeometry

noncomputable section

variable {n : ℕ} {X X' X'' N N' N'' : Scheme.{u}}

variable (n) in
/-- The groupoid of **vector bundles of rank `n` on `X` with full level structure** along
`i : N ⟶ X`: pairs of a bundle `V` and a trivialization `i^* V ≅ 𝒪_N^n`, with the isomorphisms of
bundles that are compatible with the trivializations. Instance search finds from
`CostructuredArrow.isGroupoid` that it is a groupoid. -/
abbrev WithLevel (i : N ⟶ X) : Type _ :=
  CostructuredArrow (pullback (r := n) i).core (Core.mk (free N n))

namespace WithLevel

variable {i : N ⟶ X}

variable (n i) in
/-- The functor that forgets the level structure. -/
abbrev forget : WithLevel n i ⥤ Core (FixedRank X n) :=
  CostructuredArrow.proj _ _

/-- The bundle underlying a bundle with level structure. -/
abbrev bundle (V : WithLevel n i) : FixedRank X n := V.left.of

/-- The trivialization of the restriction to `N` of a bundle with level structure. -/
abbrev trivialization (V : WithLevel n i) : (pullback i).obj V.bundle ≅ free N n := V.hom.iso

/-- If `N` is empty, a level structure along `N` is no datum, and forgetting it is an equivalence.
-/
instance isEquivalence_forget [IsEmpty N] : (forget n i).IsEquivalence :=
  have h : Limits.IsTerminal (Core.mk (free N n)) := Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    fun _ _ ↦ Core.hom_ext (Subsingleton.elim _ _)
  (CostructuredArrow.equivalenceOfIsTerminal _ h).isEquivalence_functor

section Pullback

variable {i' : N' ⟶ X'} {j : N' ⟶ N} {g : X' ⟶ X}

variable (n) in
/-- **Pullback of bundles with level structure** along a commutative square from `i' : N' ⟶ X'` to
`i : N ⟶ X`. The bundle is pulled back along `g : X' ⟶ X`, and its trivialization along
`j : N' ⟶ N`. For `g = 𝟙 X` this restricts a level structure along `N` to one along `N'`. -/
-- Exposed, since the bundle of a pullback occurs in the type of its trivialization.
@[expose]
def pullback (sq : CommSq i' j g i) : WithLevel n i ⥤ WithLevel n i' :=
  CostructuredArrow.coreMap₂ (pullbackCompIsoOfCommSq sq) (pullbackFreeIso n j)

@[simp]
theorem pullback_obj_bundle (sq : CommSq i' j g i) (V : WithLevel n i) :
    ((pullback n sq).obj V).bundle = (FixedRank.pullback g).obj V.bundle := rfl

@[simp]
theorem pullback_obj_trivialization (sq : CommSq i' j g i) (V : WithLevel n i) :
    ((pullback n sq).obj V).trivialization = (pullbackCompIsoOfCommSq sq).app V.bundle ≪≫
      (FixedRank.pullback j).mapIso V.trivialization ≪≫ pullbackFreeIso n j :=
  CostructuredArrow.coreMap₂_obj_hom_iso ..

@[simp]
theorem pullback_map_left_iso (sq : CommSq i' j g i) {V W : WithLevel n i} (u : V ⟶ W) :
    ((pullback n sq).map u).left.iso = (FixedRank.pullback g).mapIso u.left.iso := (rfl)

/-- Pullback along a square in which `X' ⟶ X` and `N' ⟶ N` are isomorphisms is an equivalence. -/
instance isEquivalence_pullback (sq : CommSq i' j g i) [IsIso g] [IsIso j] :
    (pullback n sq).IsEquivalence :=
  CostructuredArrow.isEquivalence_coreMap₂ _ _

/-- The trivialization of the pullback along the identity square is the given one. -/
private theorem pullbackId_comp_trivialization (sq : CommSq i (𝟙 N) (𝟙 X) i) (V : WithLevel n i) :
    (FixedRank.pullback i).map ((FixedRank.pullbackId X n).hom.app V.bundle) ≫
        V.trivialization.hom = ((pullback n sq).obj V).trivialization.hom := by
  have hn := (FixedRank.pullbackId N n).hom.naturality V.trivialization.hom
  simp only [pullback_obj_trivialization, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    ← pullbackId_hom_app_free, hn, pullbackCompIsoOfCommSq_hom_app_comp_pullbackId_hom_app_assoc,
    Functor.id_map]

/-- The trivializations of the pullback along a pasted square are those of the two-step pullback. -/
private theorem pullbackComp_comp_trivialization {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'}
    {g' : X'' ⟶ X'} (sq : CommSq i' j g i) (sq' : CommSq i'' j' g' i')
    (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i) (V : WithLevel n i) :
    (FixedRank.pullback i'').map ((FixedRank.pullbackComp g' g).hom.app V.bundle) ≫
        ((pullback n sq'').obj V).trivialization.hom =
      ((pullback n sq').obj ((pullback n sq).obj V)).trivialization.hom := by
  have hn := (FixedRank.pullbackComp j' j).hom.naturality V.trivialization.hom
  simp only [Functor.comp_map] at hn
  rw [pullback_obj_trivialization, pullback_obj_trivialization, pullback_obj_trivialization]
  simp only [pullback_obj_bundle, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, ← pullbackComp_hom_app_free_comp_pullbackFreeIso_hom,
    reassoc_of% hn,
    pullback_map_pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_hom_app_assoc sq' sq sq'']

variable (n i) in
/-- Pullback along the identity square does not change a bundle with level structure. -/
def pullbackId : pullback n (⟨by simp⟩ : CommSq i (𝟙 N) (𝟙 X) i) ≅ 𝟭 (WithLevel n i) :=
  CostructuredArrow.coreNatIsoMk (fun V ↦ (FixedRank.pullbackId X n).app V.bundle)
    (pullbackId_comp_trivialization _) fun _ _ u ↦ by
      rw [pullback_map_left_iso]
      exact (FixedRank.pullbackId X n).hom.naturality u.left.iso.hom

/-- Pulling back along two squares is pulling back along the pasted square. -/
def pullbackComp {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'} {g' : X'' ⟶ X'} (sq : CommSq i' j g i)
    (sq' : CommSq i'' j' g' i') (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i) :
    pullback n sq ⋙ pullback n sq' ≅ pullback n sq'' :=
  CostructuredArrow.coreNatIsoMk (fun V ↦ (FixedRank.pullbackComp g' g).app V.bundle)
    (pullbackComp_comp_trivialization sq sq' sq'') fun _ _ u ↦ by
      rw [Functor.comp_map, pullback_map_left_iso, pullback_map_left_iso, pullback_map_left_iso]
      exact (FixedRank.pullbackComp g' g).hom.naturality u.left.iso.hom

/-! On bundles, `pullbackId` and `pullbackComp` are the comparisons of the pullbacks of bundles. -/

@[simp]
theorem pullbackId_hom_app_left_iso (V : WithLevel n i) :
    ((pullbackId n i).hom.app V).left.iso = (FixedRank.pullbackId X n).app V.bundle :=
  CostructuredArrow.coreNatIsoMk_hom_app_left_iso ..

@[simp]
theorem pullbackId_inv_app_left_iso (V : WithLevel n i) :
    ((pullbackId n i).inv.app V).left.iso = ((FixedRank.pullbackId X n).app V.bundle).symm :=
  CostructuredArrow.coreNatIsoMk_inv_app_left_iso ..

@[simp]
theorem pullbackComp_hom_app_left_iso {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'} {g' : X'' ⟶ X'}
    (sq : CommSq i' j g i) (sq' : CommSq i'' j' g' i') (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i)
    (V : WithLevel n i) : ((pullbackComp sq sq' sq'').hom.app V).left.iso =
      (FixedRank.pullbackComp g' g).app V.bundle :=
  CostructuredArrow.coreNatIsoMk_hom_app_left_iso ..

@[simp]
theorem pullbackComp_inv_app_left_iso {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'} {g' : X'' ⟶ X'}
    (sq : CommSq i' j g i) (sq' : CommSq i'' j' g' i') (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i)
    (V : WithLevel n i) : ((pullbackComp sq sq' sq'').inv.app V).left.iso =
      ((FixedRank.pullbackComp g' g).app V.bundle).symm :=
  CostructuredArrow.coreNatIsoMk_inv_app_left_iso ..

end Pullback

end WithLevel

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
