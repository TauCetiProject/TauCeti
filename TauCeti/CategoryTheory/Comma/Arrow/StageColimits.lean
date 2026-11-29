/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Colimits over arrows and stages

A filtered diagram of row colimits computes the colimit over all arrows of the
stage category. This allows a second colimit calculation on the diagonal of
identity arrows, which is final.

For the application to varying presheaves in a limit of sites, see
[Stacks Project, Lemma 7.18.4](https://stacks.math.columbia.edu/tag/09YN).
-/

public noncomputable section

namespace CategoryTheory.Arrow

open CategoryTheory.Limits

variable {I A : Type*} [Category* I] [Category* A]

/-- The functor that includes a category as the identity arrows of its arrow category. -/
def identityArrow : I ⥤ Arrow I where
  obj i := Arrow.mk (𝟙 i)
  map f := Arrow.homMk f f (by simp)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- The diagonal object at a stage is the identity arrow of that stage. -/
@[simp]
theorem identityArrow_obj (i : I) : (identityArrow : I ⥤ Arrow I).obj i = Arrow.mk (𝟙 i) := by
  unfold identityArrow
  rfl

/-- A square from an arrow to an identity is determined by the map out of its target. -/
def rightFuncIdentityArrowAdjunction : (rightFunc : Arrow I ⥤ I) ⊣ identityArrow :=
  Adjunction.mkOfHomEquiv
    { homEquiv a i :=
        { toFun := fun f ↦ Arrow.homMk (a.hom ≫ f) f (by simp [identityArrow])
          invFun := fun f ↦ f.right
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ by
            apply Arrow.hom_ext
            · exact ((Category.comp_id f.left).symm.trans f.w).symm
            · rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        apply Arrow.hom_ext
        · exact (Category.assoc _ _ _).symm
        · rfl }

instance : (identityArrow : I ⥤ Arrow I).Final := by
  have := (rightFuncIdentityArrowAdjunction (I := I)).isRightAdjoint
  infer_instance

/-- The row of arrows having a fixed source. -/
def sourceRow (i : I) : Under i ⥤ Arrow I where
  obj a := Arrow.mk a.hom
  map f := Arrow.homMk (𝟙 i) f.right ((Category.id_comp _).trans (Under.w f).symm)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · rfl

/-- A source row regards an object of the under category as its underlying arrow. -/
@[simp]
theorem sourceRow_obj (i : I) (a : Under i) : (sourceRow i).obj a = Arrow.mk a.hom := by
  unfold sourceRow
  rfl

variable {H : Arrow I ⥤ A} {G : I ⥤ A}

/-- A transformation into the source diagram supplies a cocone on each fixed-source row. -/
def sourceRowCocone (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (i : I) :
    Cocone (sourceRow i ⋙ H) where
  pt := G.obj i
  ι.app a := α.app ((sourceRow i).obj a)
  ι.naturality a b f := by
    have hn := α.naturality ((sourceRow i).map f)
    change H.map ((sourceRow i).map f) ≫ α.app ((sourceRow i).obj b) =
      α.app ((sourceRow i).obj a) ≫ G.map (𝟙 i) at hn
    exact hn.trans (congrArg (α.app ((sourceRow i).obj a) ≫ ·) (G.map_id i))

/-- Restrict a cocone along a transformation into the diagram pulled back by the source. -/
def mapSourceCocone (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (s : Cocone G) :
    Cocone H where
  pt := s.pt
  ι := α ≫ Functor.whiskerLeft leftFunc s.ι

private def rowDesc {α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G}
    (hRow : ∀ i, IsColimit (sourceRowCocone α i)) (s : Cocone H) (i : I) :
    G.obj i ⟶ s.pt :=
  (hRow i).desc (s.whisker (sourceRow i))

private lemma rowDesc_fac {α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G}
    (hRow : ∀ i, IsColimit (sourceRowCocone α i)) (s : Cocone H) (i : I) (a : Under i) :
    α.app ((sourceRow i).obj a) ≫ rowDesc hRow s i = s.ι.app ((sourceRow i).obj a) :=
  (hRow i).fac _ a

private lemma rowDesc_natural
    (completeSpan : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : i ⟶ k),
      ∃ (l : I) (p : j ⟶ l) (q : k ⟶ l), f ≫ p = g ≫ q)
    {α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G} (hRow : ∀ i, IsColimit (sourceRowCocone α i))
    (s : Cocone H) {i j : I} (f : i ⟶ j) :
    G.map f ≫ rowDesc hRow s j = rowDesc hRow s i := by
  apply (hRow i).hom_ext
  intro a
  obtain ⟨k, p, q, hpq⟩ := completeSpan f a.hom
  let b : Under j := Under.mk p
  let m : (sourceRow i).obj a ⟶ (sourceRow j).obj b := Arrow.homMk f q hpq
  have hα : H.map m ≫ α.app ((sourceRow j).obj b) = α.app ((sourceRow i).obj a) ≫ G.map f :=
    α.naturality m
  have hs : H.map m ≫ s.ι.app ((sourceRow j).obj b) = s.ι.app ((sourceRow i).obj a) :=
    s.w m
  change α.app ((sourceRow i).obj a) ≫ G.map f ≫ rowDesc hRow s j =
    α.app ((sourceRow i).obj a) ≫ rowDesc hRow s i
  calc
    α.app ((sourceRow i).obj a) ≫ G.map f ≫ rowDesc hRow s j =
        (α.app ((sourceRow i).obj a) ≫ G.map f) ≫ rowDesc hRow s j :=
      (Category.assoc _ _ _).symm
    _ = (H.map m ≫ α.app ((sourceRow j).obj b)) ≫ rowDesc hRow s j :=
      congrArg (· ≫ rowDesc hRow s j) hα.symm
    _ = H.map m ≫ (α.app ((sourceRow j).obj b) ≫ rowDesc hRow s j) :=
      Category.assoc _ _ _
    _ = H.map m ≫ s.ι.app ((sourceRow j).obj b) :=
      congrArg (H.map m ≫ ·) (rowDesc_fac hRow s j b)
    _ = s.ι.app ((sourceRow i).obj a) := hs
    _ = α.app ((sourceRow i).obj a) ≫ rowDesc hRow s i :=
      (rowDesc_fac hRow s i a).symm

/-- When every span admits a commutative completion, a colimit of source row
colimits computes the colimit over all arrows. A filtered category gives such
completions. -/
def isColimitMapSourceCocone
    (completeSpan : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : i ⟶ k),
      ∃ (l : I) (p : j ⟶ l) (q : k ⟶ l), f ≫ p = g ≫ q)
    (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G)
    (hRow : ∀ i, IsColimit (sourceRowCocone α i)) {s : Cocone G} (hs : IsColimit s) :
    IsColimit (mapSourceCocone α s) := by
  let d (t : Cocone H) : Cocone G :=
    { pt := t.pt
      ι.app i := rowDesc hRow t i
      ι.naturality _ _ f := by
        exact (rowDesc_natural completeSpan hRow t f).trans (Category.comp_id _).symm }
  refine IsColimit.mk (fun t ↦ hs.desc (d t)) (fun t a ↦ ?_) (fun t m hm ↦ ?_)
  · have h := hs.fac (d t) a.left
    have hf := rowDesc_fac hRow t a.left (Under.mk a.hom)
    -- The row object of the source of an arrow represents the original arrow.
    have ha : (sourceRow a.left).obj (Under.mk a.hom) = a := Arrow.mk_eq a
    change (α.app a ≫ s.ι.app a.left) ≫ hs.desc (d t) = _
    rw [Category.assoc, h]
    exact ha ▸ hf
  · apply hs.hom_ext
    intro i
    rw [hs.fac]
    apply (hRow i).hom_ext
    intro a
    change α.app ((sourceRow i).obj a) ≫ (s.ι.app i ≫ m) =
      α.app ((sourceRow i).obj a) ≫ rowDesc hRow t i
    rw [rowDesc_fac]
    exact (Category.assoc (α.app ((sourceRow i).obj a)) (s.ι.app i) m).symm.trans
      (hm ((sourceRow i).obj a))

end CategoryTheory.Arrow
