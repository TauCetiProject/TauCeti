/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.CategoryTheory.Comma.Groupoid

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
  `WithLevel.mk`, `WithLevel.bundle` and `WithLevel.trivialization` to pass to pairs and back, and
  `WithLevel.homMk` and `WithLevel.isoMk` for its morphisms;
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
bundles that are compatible with the trivializations. -/
abbrev WithLevel (i : N ⟶ X) : Type _ :=
  CostructuredArrow (pullback (r := n) i).core (Core.mk (free N n))

namespace WithLevel

variable {i : N ⟶ X}

/-- Bundles with level structure form a groupoid. This is not an instance, because instance search
finds it from `CostructuredArrow.isGroupoid`. -/
theorem isGroupoid : IsGroupoid (WithLevel n i) := inferInstance

variable (n i) in
/-- The functor that forgets the level structure. -/
abbrev forget : WithLevel n i ⥤ Core (FixedRank X n) :=
  CostructuredArrow.proj _ _

/-- The bundle underlying a bundle with level structure. -/
abbrev bundle (V : WithLevel n i) : FixedRank X n := V.left.of

/-- The trivialization of the restriction to `N` of a bundle with level structure. -/
abbrev trivialization (V : WithLevel n i) : (pullback i).obj V.bundle ≅ free N n := V.hom.iso

/-- The bundle `V` with the level structure given by a trivialization `φ` of `i^* V`. -/
abbrev mk (V : FixedRank X n) (φ : (pullback i).obj V ≅ free N n) : WithLevel n i :=
  CostructuredArrow.mk (Y := Core.mk V) ⟨φ⟩

@[simp]
theorem bundle_mk (V : FixedRank X n) (φ : (pullback i).obj V ≅ free N n) :
    (mk V φ).bundle = V := rfl

@[simp]
theorem trivialization_mk (V : FixedRank X n) (φ : (pullback i).obj V ≅ free N n) :
    (mk V φ).trivialization = φ := rfl

/-- The isomorphism of bundles underlying a morphism of bundles with level structure is compatible
with the trivializations. -/
@[reassoc]
theorem map_left_comp_trivialization {V W : WithLevel n i} (g : V ⟶ W) :
    (pullback i).map g.left.iso.hom ≫ W.trivialization.hom = V.trivialization.hom :=
  congr(($(CostructuredArrow.w g)).iso.hom)

/-- An isomorphism of bundles that is compatible with the trivializations is a morphism of bundles
with level structure. -/
def homMk {V W : WithLevel n i} (e : V.bundle ≅ W.bundle)
    (h : (pullback i).map e.hom ≫ W.trivialization.hom = V.trivialization.hom) : V ⟶ W :=
  CostructuredArrow.homMk ⟨e⟩ (Core.hom_ext h)

@[simp]
theorem homMk_left_iso {V W : WithLevel n i} (e : V.bundle ≅ W.bundle)
    (h : (pullback i).map e.hom ≫ W.trivialization.hom = V.trivialization.hom) :
    (homMk e h).left.iso = e := (rfl)

/-- A morphism of bundles with level structure is determined by the underlying morphism of
bundles. -/
theorem hom_ext {V W : WithLevel n i} {g g' : V ⟶ W} (h : g.left.iso.hom = g'.left.iso.hom) :
    g = g' :=
  CostructuredArrow.hom_ext _ _ (Core.hom_ext h)

/-- An isomorphism of bundles that is compatible with the trivializations is an isomorphism of
bundles with level structure. -/
def isoMk {V W : WithLevel n i} (e : V.bundle ≅ W.bundle)
    (h : (pullback i).map e.hom ≫ W.trivialization.hom = V.trivialization.hom) : V ≅ W :=
  CostructuredArrow.isoMk (Core.isoMk e) (Core.hom_ext h)

@[simp]
theorem isoMk_hom_left_iso {V W : WithLevel n i} (e : V.bundle ≅ W.bundle)
    (h : (pullback i).map e.hom ≫ W.trivialization.hom = V.trivialization.hom) :
    (isoMk e h).hom.left.iso = e := (rfl)

@[simp]
theorem isoMk_inv_left_iso {V W : WithLevel n i} (e : V.bundle ≅ W.bundle)
    (h : (pullback i).map e.hom ≫ W.trivialization.hom = V.trivialization.hom) :
    (isoMk e h).inv.left.iso = e.symm := (rfl)

/-- If `N` is empty, a level structure along `N` is no datum, and forgetting it is an equivalence.
-/
instance isEquivalence_forget [IsEmpty N] : (forget n i).IsEquivalence where
  full := ⟨fun {V W} g ↦ ⟨homMk g.iso (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun V ↦ ⟨mk V.of
    ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ⟨Iso.refl _⟩⟩⟩

section Pullback

variable {i' : N' ⟶ X'} {j : N' ⟶ N} {g : X' ⟶ X}

variable (n) in
/-- **Pullback of bundles with level structure** along a commutative square from `i' : N' ⟶ X'` to
`i : N ⟶ X`. The bundle is pulled back along `g : X' ⟶ X`, and its trivialization along
`j : N' ⟶ N`. For `g = 𝟙 X` this restricts a level structure along `N` to one along `N'`. -/
-- Exposed, since the bundle of a pullback occurs in the type of its trivialization.
@[expose]
def pullback (sq : CommSq i' j g i) : WithLevel n i ⥤ WithLevel n i' :=
  CostructuredArrow.map₂ (F := (FixedRank.pullback g).core) (G := (FixedRank.pullback j).core)
    (pullbackCompIsoOfCommSq sq).core.hom
    (Core.isoMk (x := (FixedRank.pullback j).core.obj (.mk (free N n))) (pullbackFreeIso n j)).hom

@[simp]
theorem pullback_obj_bundle (sq : CommSq i' j g i) (V : WithLevel n i) :
    ((pullback n sq).obj V).bundle = (FixedRank.pullback g).obj V.bundle := rfl

@[simp]
theorem pullback_obj_trivialization (sq : CommSq i' j g i) (V : WithLevel n i) :
    ((pullback n sq).obj V).trivialization = (pullbackCompIsoOfCommSq sq).app V.bundle ≪≫
      (FixedRank.pullback j).mapIso V.trivialization ≪≫ pullbackFreeIso n j :=
  congrArg CoreHom.iso (CostructuredArrow.map₂_obj_hom ..)

@[simp]
theorem pullback_map_left_iso (sq : CommSq i' j g i) {V W : WithLevel n i} (u : V ⟶ W) :
    ((pullback n sq).map u).left.iso = (FixedRank.pullback g).mapIso u.left.iso := (rfl)

/-- Pullback along a square in which `X' ⟶ X` and `N' ⟶ N` are isomorphisms is an equivalence. -/
instance isEquivalence_pullback (sq : CommSq i' j g i) [IsIso g] [IsIso j] :
    (pullback n sq).IsEquivalence := by
  have : (FixedRank.pullback (r := n) g).core.IsEquivalence :=
    (FixedRank.pullback g).asEquivalence.core.isEquivalence_functor
  apply +allowSynthFailures CostructuredArrow.isEquivalenceMap₂
  exact Iso.isIso_hom _

/-- The trivialization of a pullback on underlying finite locally free sheaves. -/
theorem pullback_obj_trivialization_hom_hom (sq : CommSq i' j g i) (V : WithLevel n i) :
    ((pullback n sq).obj V).trivialization.hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.app V.bundle.obj ≫
        (FiniteLocallyFreeSheaf.pullback j).map V.trivialization.hom.hom ≫
          (FiniteLocallyFreeSheaf.pullbackFreeIso j (ULift.{u} (Fin n))).hom := by
  rw [pullback_obj_trivialization]
  -- Composition and pullback of sheaves of fixed rank are those of the underlying finite locally
  -- free sheaves, by definition.
  exact congrArg₂ (· ≫ ·) (pullbackCompIsoOfCommSq_hom_app_hom sq _)
    (congrArg (_ ≫ ·) (pullbackFreeIso_hom_hom n j))

/-- The trivialization of the pullback along the identity square is the given one. -/
private theorem pullbackId_comp_trivialization (sq : CommSq i (𝟙 N) (𝟙 X) i) (V : WithLevel n i) :
    (FixedRank.pullback i).map ((FixedRank.pullbackId X n).hom.app V.bundle) ≫
        V.trivialization.hom = ((pullback n sq).obj V).trivialization.hom := by
  refine ObjectProperty.hom_ext _ ?_
  have h := pullbackCompIsoOfCommSq_hom_app_of_eq_id rfl rfl sq V.bundle.obj
  have h' := pullbackIsoIdOfEq_hom_app_free (X := N) rfl (ULift.{u} (Fin n))
  have hn := (FiniteLocallyFreeSheaf.pullbackId N).hom.naturality V.trivialization.hom.hom
  rw [pullbackIsoIdOfEq_rfl, pullbackIsoIdOfEq_rfl] at h
  rw [pullbackIsoIdOfEq_rfl] at h'
  rw [pullback_obj_trivialization_hom_hom, ← h']
  have hc : ((FixedRank.pullbackId X n).hom.app V.bundle).hom =
      (FiniteLocallyFreeSheaf.pullbackId X).hom.app V.bundle.obj :=
    (pullbackId_hom_app_hom X n _).trans (Category.id_comp _)
  -- As above, composition and pullback of sheaves of fixed rank are those of the underlying
  -- sheaves.
  exact (congrArg (· ≫ _)
    ((congrArg (FiniteLocallyFreeSheaf.pullback i).map hc).trans h.symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn.symm))

/-- The trivializations of the pullback along a pasted square are those of the two-step pullback. -/
private theorem pullbackComp_comp_trivialization {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'}
    {g' : X'' ⟶ X'} (sq : CommSq i' j g i) (sq' : CommSq i'' j' g' i')
    (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i) (V : WithLevel n i) :
    (FixedRank.pullback i'').map ((FixedRank.pullbackComp g' g).hom.app V.bundle) ≫
        ((pullback n sq'').obj V).trivialization.hom =
      ((pullback n sq').obj ((pullback n sq).obj V)).trivialization.hom := by
  refine ObjectProperty.hom_ext _ ?_
  let J := ULift.{u} (Fin n)
  let φ : (FiniteLocallyFreeSheaf.pullback i).obj V.bundle.obj ⟶ FiniteLocallyFreeSheaf.free N J :=
    V.trivialization.hom.hom
  have h := pullbackCompIsoOfCommSq_hom_app_comp_map_of_comp_eq rfl rfl sq' sq sq'' φ
  have h' := pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom (f := j') (g := j) rfl J
  rw [pullbackCompIsoOfEq_rfl, pullbackCompIsoOfEq_rfl] at h
  rw [pullbackCompIsoOfEq_rfl] at h'
  have hc : ((FixedRank.pullbackComp g' g).hom.app V.bundle).hom =
      (FiniteLocallyFreeSheaf.pullbackComp g' g).hom.app V.bundle.obj :=
    (pullbackComp_hom_app_hom g' g _).trans ((Category.id_comp _).trans (Category.comp_id _))
  have h₁ : (FiniteLocallyFreeSheaf.pullback i'').map
        ((FiniteLocallyFreeSheaf.pullbackComp g' g).hom.app V.bundle.obj) ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq'').hom.app V.bundle.obj ≫
        (FiniteLocallyFreeSheaf.pullback (j' ≫ j)).map φ ≫
          (FiniteLocallyFreeSheaf.pullbackFreeIso (j' ≫ j) J).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq').hom.app
          ((FiniteLocallyFreeSheaf.pullback g).obj V.bundle.obj) ≫
        (FiniteLocallyFreeSheaf.pullback j').map
          ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.app V.bundle.obj ≫
            (FiniteLocallyFreeSheaf.pullback j).map φ ≫
              (FiniteLocallyFreeSheaf.pullbackFreeIso j J).hom) ≫
          (FiniteLocallyFreeSheaf.pullbackFreeIso j' J).hom := by
    have h₂ := congr($h ≫ (FiniteLocallyFreeSheaf.pullbackFreeIso (j' ≫ j) J).hom)
    simp only [Functor.map_comp, Category.assoc, h'] at h₂ ⊢
    exact h₂.symm
  rw [pullback_obj_trivialization_hom_hom sq', pullback_obj_trivialization_hom_hom sq]
  -- As above, composition and pullback of sheaves of fixed rank are those of the underlying
  -- sheaves.
  exact (congrArg₂ (· ≫ ·) (congrArg (FiniteLocallyFreeSheaf.pullback i'').map hc)
    (pullback_obj_trivialization_hom_hom sq'' V)).trans h₁

variable (n i) in
/-- Pullback along the identity square does not change a bundle with level structure. -/
def pullbackId : pullback n (⟨by simp⟩ : CommSq i (𝟙 N) (𝟙 X) i) ≅ 𝟭 (WithLevel n i) :=
  NatIso.ofComponents (fun V ↦ isoMk ((FixedRank.pullbackId X n).app V.bundle)
      (pullbackId_comp_trivialization _ V))
    fun u ↦ hom_ext ((FixedRank.pullbackId X n).hom.naturality u.left.iso.hom)

/-- Pulling back along two squares is pulling back along the pasted square. -/
def pullbackComp {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'} {g' : X'' ⟶ X'} (sq : CommSq i' j g i)
    (sq' : CommSq i'' j' g' i') (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i) :
    pullback n sq ⋙ pullback n sq' ≅ pullback n sq'' :=
  NatIso.ofComponents (fun V ↦ isoMk ((FixedRank.pullbackComp g' g).app V.bundle)
      (pullbackComp_comp_trivialization sq sq' sq'' V))
    fun u ↦ hom_ext ((FixedRank.pullbackComp g' g).hom.naturality u.left.iso.hom)

/-! On bundles, `pullbackId` and `pullbackComp` are the comparisons of the pullbacks of bundles. -/

@[simp]
theorem pullbackId_hom_app_left_iso (V : WithLevel n i) :
    ((pullbackId n i).hom.app V).left.iso = (FixedRank.pullbackId X n).app V.bundle := (rfl)

@[simp]
theorem pullbackId_inv_app_left_iso (V : WithLevel n i) :
    ((pullbackId n i).inv.app V).left.iso = ((FixedRank.pullbackId X n).app V.bundle).symm := (rfl)

@[simp]
theorem pullbackComp_hom_app_left_iso {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'} {g' : X'' ⟶ X'}
    (sq : CommSq i' j g i) (sq' : CommSq i'' j' g' i') (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i)
    (V : WithLevel n i) : ((pullbackComp sq sq' sq'').hom.app V).left.iso =
      (FixedRank.pullbackComp g' g).app V.bundle := (rfl)

@[simp]
theorem pullbackComp_inv_app_left_iso {i'' : N'' ⟶ X''} {j' : N'' ⟶ N'} {g' : X'' ⟶ X'}
    (sq : CommSq i' j g i) (sq' : CommSq i'' j' g' i') (sq'' : CommSq i'' (j' ≫ j) (g' ≫ g) i)
    (V : WithLevel n i) : ((pullbackComp sq sq' sq'').inv.app V).left.iso =
      ((FixedRank.pullbackComp g' g).app V.bundle).symm := (rfl)

end Pullback

end WithLevel

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
