/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import TauCeti.CategoryTheory.Comma.Arrow.Hom

/-!
# Colimits over arrows and stages

A filtered diagram of row colimits computes the colimit over all arrows of the
stage category. This allows a second colimit calculation on the diagonal of
identity arrows, which is final.

For the application to varying presheaves in a limit of sites, see
[Stacks Project, Lemma 7.18.4](https://stacks.math.columbia.edu/tag/09YN).
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Arrow CategoryTheory.Limits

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

/-- The left side of an identity-arrow square is the given map. -/
@[simp]
theorem identityArrow_map_left {i j : I} (f : i ⟶ j) :
    eqToHom (congrArg Arrow.left (identityArrow_obj i)).symm ≫
      ((identityArrow : I ⥤ Arrow I).map f).left ≫
      eqToHom (congrArg Arrow.left (identityArrow_obj j)) = f := by
  unfold identityArrow
  -- Both endpoint equalities are reflexive on the defining identity arrows.
  change 𝟙 _ ≫ f ≫ 𝟙 _ = f
  simp only [Category.id_comp, Category.comp_id]

/-- The right side of an identity-arrow square is the given map. -/
@[simp]
theorem identityArrow_map_right {i j : I} (f : i ⟶ j) :
    eqToHom (congrArg Arrow.right (identityArrow_obj i)).symm ≫
      ((identityArrow : I ⥤ Arrow I).map f).right ≫
      eqToHom (congrArg Arrow.right (identityArrow_obj j)) = f := by
  unfold identityArrow
  -- Both endpoint equalities are reflexive on the defining identity arrows.
  change 𝟙 _ ≫ f ≫ 𝟙 _ = f
  simp only [Category.id_comp, Category.comp_id]

/-- The identity-arrow map, transported to the displayed identity arrows. -/
@[simp]
theorem identityArrow_map_transported {i j : I} (f : i ⟶ j) :
    eqToHom (identityArrow_obj i).symm ≫ (identityArrow : I ⥤ Arrow I).map f ≫
      eqToHom (identityArrow_obj j) = Arrow.homMk f f (by simp) := by
  apply Arrow.hom_ext
  · simpa only [Arrow.comp_left, Arrow.eqToHom_left, Arrow.homMk_left]
      using identityArrow_map_left f
  · simpa only [Arrow.comp_right, Arrow.eqToHom_right, Arrow.homMk_right]
      using identityArrow_map_right f

/-- A square from an arrow to an identity is determined by the map out of its target. -/
def rightFuncIdentityArrowAdjunction : (rightFunc : Arrow I ⥤ I) ⊣ identityArrow :=
  Adjunction.mkOfHomEquiv
    { homEquiv a i :=
        { toFun := fun f ↦ Arrow.homMk (a.hom ≫ f) f (by simp [identityArrow])
          invFun := fun f ↦ f.right
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Arrow.hom_ext_of_mono_hom (g := Arrow.mk (𝟙 i)) rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun {_ _ i} _ _ ↦
        Arrow.hom_ext_of_mono_hom (g := Arrow.mk (𝟙 i)) rfl }

/-- The unit of the adjunction at an arrow is the canonical map to the identity of its target. -/
@[simp]
theorem rightFuncIdentityArrowAdjunction_unit_app (a : Arrow I) :
    rightFuncIdentityArrowAdjunction.unit.app a =
      a.toMkId ≫ eqToHom (identityArrow_obj a.right).symm := by
  -- The displayed identity arrow is the value of `identityArrow`, so the transport is trivial.
  change _ = a.toMkId ≫ 𝟙 (Arrow.mk (𝟙 a.right))
  rw [Category.comp_id]
  refine Arrow.hom_ext_of_mono_hom (g := Arrow.mk (𝟙 a.right)) ?_
  rw [Arrow.toMkId_right, ← Adjunction.homEquiv_id, rightFuncIdentityArrowAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  -- The hom-set equivalence sends `f` to `Arrow.homMk (a.hom ≫ f) f`, here with `f = 𝟙 a.right`.
  -- Rewriting with `Equiv.coe_fn_mk` fails, since its codomain is stated with `identityArrow`.
  exact Arrow.homMk_right (g := Arrow.mk (𝟙 a.right)) (a.hom ≫ 𝟙 a.right) (𝟙 a.right) (by simp)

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

/-- The left map of a square in a fixed-source row is an identity. -/
@[simp]
theorem sourceRow_map_left {i : I} {a b : Under i} (f : a ⟶ b) :
    eqToHom (congrArg Arrow.left (sourceRow_obj i a)).symm ≫
      ((sourceRow i).map f).left ≫
      eqToHom (congrArg Arrow.left (sourceRow_obj i b)) = 𝟙 i := by
  unfold sourceRow
  -- The public row-object equalities give identity transports on the defining arrows.
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp only [Category.id_comp]

/-- The right map of a square in a fixed-source row is the under-category map. -/
@[simp]
theorem sourceRow_map_right {i : I} {a b : Under i} (f : a ⟶ b) :
    eqToHom (congrArg Arrow.right (sourceRow_obj i a)).symm ≫
      ((sourceRow i).map f).right ≫
      eqToHom (congrArg Arrow.right (sourceRow_obj i b)) = f.right := by
  unfold sourceRow
  -- The public row-object equalities give identity transports on the defining arrows.
  change 𝟙 _ ≫ f.right ≫ 𝟙 _ = f.right
  simp only [Category.id_comp, Category.comp_id]

variable {H : Arrow I ⥤ A} {G : I ⥤ A}

/-- A transformation into the source diagram supplies a cocone on each fixed-source row. -/
def sourceRowCocone (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (i : I) :
    Cocone (sourceRow i ⋙ H) where
  pt := G.obj i
  ι.app a := α.app ((sourceRow i).obj a)
  ι.naturality a b f := by
    have hn := α.naturality ((sourceRow i).map f)
    -- On the defining square in this row the left projection is the literal identity.
    change H.map ((sourceRow i).map f) ≫ α.app ((sourceRow i).obj b) =
      α.app ((sourceRow i).obj a) ≫ G.map (𝟙 i) at hn
    exact hn.trans (congrArg (α.app ((sourceRow i).obj a) ≫ ·) (G.map_id i))

/-- Restrict a cocone along a transformation into the diagram pulled back by the source. -/
def mapSourceCocone (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (s : Cocone G) :
    Cocone H where
  pt := s.pt
  ι := α ≫ Functor.whiskerLeft leftFunc s.ι

/-- The fixed-source cocone has the vertex of the outer diagram at the source. -/
@[simp]
theorem sourceRowCocone_pt (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (i : I) :
    (sourceRowCocone α i).pt = G.obj i := by
  unfold sourceRowCocone
  rfl

/-- The fixed-source cocone uses the comparison on the corresponding arrow. -/
@[simp]
theorem sourceRowCocone_ι_app (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (i : I) (a : Under i) :
    (sourceRowCocone α i).ι.app a = α.app ((sourceRow i).obj a) ≫
      G.map (eqToHom (congrArg Arrow.left (sourceRow_obj i a))) ≫
      eqToHom (sourceRowCocone_pt α i).symm := by
  unfold sourceRowCocone sourceRow
  -- The object and vertex transports reduce to identities on the defining row.
  change α.app (Arrow.mk a.hom) = α.app (Arrow.mk a.hom) ≫ G.map (𝟙 i) ≫ 𝟙 (G.obj i)
  simp only [Category.comp_id]
  erw [G.map_id i, Category.comp_id]

/-- The comparison of cocones preserves the original vertex. -/
@[simp]
theorem mapSourceCocone_pt (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (s : Cocone G) :
    (mapSourceCocone α s).pt = s.pt := by
  unfold mapSourceCocone
  rfl

/-- The comparison composes the comparison at an arrow with the original leg
at its source. -/
@[simp]
theorem mapSourceCocone_ι_app (α : H ⟶ (leftFunc : Arrow I ⥤ I) ⋙ G) (s : Cocone G)
    (a : Arrow I) :
    (mapSourceCocone α s).ι.app a =
      (α.app a ≫ s.ι.app a.left) ≫ eqToHom (mapSourceCocone_pt α s).symm := by
  unfold mapSourceCocone
  -- The mapped cocone retains the original vertex, so the vertex transport is trivial.
  change α.app a ≫ s.ι.app a.left = (α.app a ≫ s.ι.app a.left) ≫ 𝟙 s.pt
  exact (Category.comp_id _).symm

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
  -- Expanding the row cocone at a fixes the source and leaves the comparison component.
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
    -- Expanding the mapped cocone leg uses the same vertex as the outer cocone.
    change (α.app a ≫ s.ι.app a.left) ≫ hs.desc (d t) = _
    rw [Category.assoc, h]
    exact ha ▸ hf
  · apply hs.hom_ext
    intro i
    rw [hs.fac]
    apply (hRow i).hom_ext
    intro a
    -- The row leg and its source reduce to the defining arrow comparison and i.
    change α.app ((sourceRow i).obj a) ≫ (s.ι.app i ≫ m) =
      α.app ((sourceRow i).obj a) ≫ rowDesc hRow t i
    rw [rowDesc_fac]
    exact (Category.assoc (α.app ((sourceRow i).obj a)) (s.ι.app i) m).symm.trans
      (hm ((sourceRow i).obj a))

end TauCeti
