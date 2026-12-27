/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.LaxEqualizer.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.LaxEqualizer.Fiber
public import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Equalizers of functors of quasicategories

For `f g : A ⟶ X`, the equalizer is the full subcategory of the lax equalizer spanned
by pairs `(a, e)` in which `e : f a ⟶ g a` is an equivalence. Diagrams in the equalizer
record a family of parameters together with a natural equivalence between its two images.
This includes the fixed points of an endofunctor in T. Nikolaus and P. Scholze,
*On topological cyclic homology*, Definition II.5.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.homotopyEqualizer

variable {A X P : SSet.{u}} (f g : A ⟶ X)

/-- The full subcategory of the lax equalizer on objects with invertible structure arrow. -/
noncomputable def equalizer : (homotopyEqualizer f g).Subcomplex :=
  (isom X).preimage (path f g)

namespace equalizer

/-- The defining condition on every simplex depends only on its vertices. -/
theorem eq_fullEnhancedSubcategory :
    equalizer f g = (homotopyEqualizer f g).fullEnhancedSubcategory fun x ↦
      (path f g).app _ x ∈ (isom X).obj _ := by
  rw [equalizer, isom_def, preimage_fullEnhancedSubcategory]
  simp only [← isom_def, mem_isom_obj_zero_iff]

/-- A vertex lies in the equalizer exactly when its structure arrow is invertible. -/
@[simp]
theorem mem_obj_zero_iff (x : (homotopyEqualizer f g) _⦋0⦌) :
    x ∈ (equalizer f g).obj _ ↔
      (homotopyEqualizer.obj₀Equiv f g x).2.IsEquivalence := by
  rw [eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff, mem_isom_obj_zero_iff]
  apply Edge.isEquivalence_iff_of_edge_eq
  rw [Edge.mk'_edge, stdSimplex.edge_zero_one_eq_yonedaEquiv_id, ← yonedaEquiv_comp,
    Category.id_comp, obj₀Equiv_snd_edge]

/-- A vertex of the equalizer consists of a parameter and an equivalence between its images. -/
noncomputable def obj₀Equiv :
    (equalizer f g : SSet) _⦋0⦌ ≃
      {s : Σ x : A _⦋0⦌, Edge (f.app _ x) (g.app _ x) // s.2.IsEquivalence} :=
  (homotopyEqualizer.obj₀Equiv f g).subtypeEquiv (mem_obj_zero_iff f g)

@[simp]
lemma obj₀Equiv_apply_val (x : (equalizer f g : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv f g x).val = homotopyEqualizer.obj₀Equiv f g x.val :=
  (rfl)

@[simp]
lemma obj₀Equiv_symm_apply_val
    (x : {s : Σ a : A _⦋0⦌, Edge (f.app _ a) (g.app _ a) // s.2.IsEquivalence}) :
    dsimp% ((obj₀Equiv f g).symm x).val = (homotopyEqualizer.obj₀Equiv f g).symm x.val :=
  (rfl)

instance isFullyFaithful_ι : IsFullyFaithful (equalizer f g).ι := by
  rw [eq_fullEnhancedSubcategory]
  infer_instance

instance quasicategory [Quasicategory A] [Quasicategory X] :
    Quasicategory (equalizer f g : SSet) := by
  rw [eq_fullEnhancedSubcategory]
  infer_instance

/-- For a Kan complex target, the entire lax equalizer is the equalizer. -/
@[simp]
lemma eq_top_of_kanComplex [KanComplex X] : equalizer f g = ⊤ := by
  rw [eq_fullEnhancedSubcategory]
  exact top_unique ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ ↦
    (mem_isom_obj_zero_iff _).2 (Edge.isEquivalence_of_kanComplex _))

variable [Quasicategory X]

/-- The projection to the parameter detects equivalences in the equalizer. -/
theorem isEquivalence_map_ι_comp_parameter_iff [Quasicategory A]
    {x y : (equalizer f g : SSet) _⦋0⦌} (e : Edge x y) :
    (e.map ((equalizer f g).ι ≫ parameter f g)).IsEquivalence ↔ e.IsEquivalence := by
  rw [Edge.map_comp, isEquivalence_map_parameter_iff, Edge.isEquivalence_map_iff_of_isFullyFaithful]

/-- A diagram in the lax equalizer takes values in the equalizer exactly when its
structure transformation is an equivalence in the functor quasicategory. -/
theorem range_le_iff (a : P ⟶ homotopyEqualizer f g) :
    Subcomplex.range a ≤ equalizer f g ↔
      ((ihomEdgeEquiv _ _).symm
        (homotopyEqualizer.homEquiv f g P a).homotopy).IsEquivalence := by
  rw [equalizer, ← Subcomplex.image_le_iff, ← Subcomplex.range_comp,
    ← Edge.isEquivalence_mk'_edge_iff, ihomEdgeEquiv_symm_apply_edge,
    homEquiv_apply_homotopy_h, ← ihomSwapEquiv_apply, ← range_ihomSwapEquiv_le_isom_iff,
    ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

/-- Diagrams in the equalizer correspond to families with invertible
structure transformation. The equivalence is natural in the parameter simplicial set. -/
noncomputable def homEquiv (P : SSet.{u}) :
    (P ⟶ equalizer f g) ≃
      {a : Family f g P // ((ihomEdgeEquiv _ _).symm a.homotopy).IsEquivalence} :=
  (Subfunctor.homEquiv P _).trans <|
    (homotopyEqualizer.homEquiv f g P).subtypeEquiv (range_le_iff f g)

@[simp]
lemma homEquiv_apply_val (a : P ⟶ equalizer f g) :
    (homEquiv f g P a).val =
      homotopyEqualizer.homEquiv f g P (a ≫ (equalizer f g).ι) :=
  congrArg (homotopyEqualizer.homEquiv f g P) (Subfunctor.homEquiv_apply_coe a)

@[reassoc (attr := simp)]
lemma homEquiv_symm_ι
    (a : {a : Family f g P // ((ihomEdgeEquiv _ _).symm a.homotopy).IsEquivalence}) :
    (homEquiv f g P).symm a ≫ (equalizer f g).ι =
      (homotopyEqualizer.homEquiv f g P).symm a.val := by
  apply (homotopyEqualizer.homEquiv f g P).injective
  rw [← homEquiv_apply_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Precomposition restricts both the diagram and its invertible structure transformation. -/
lemma homEquiv_comp {P' : SSet.{u}} (i : P' ⟶ P) (a : P ⟶ equalizer f g) :
    (homEquiv f g P' (i ≫ a)).val = (homEquiv f g P a).val.precomp i := by
  rw [homEquiv_apply_val, Category.assoc, homotopyEqualizer.homEquiv_comp, homEquiv_apply_val]

end equalizer

/-- A commuting map of pairs takes the equalizer into the equalizer. -/
lemma equalizer_le_preimage_map {B Y : SSet.{u}} {f' g' : B ⟶ Y} (u : A ⟶ B) (v : X ⟶ Y)
    (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g') :
    equalizer f g ≤ (equalizer f' g').preimage (map u v hf hg) := by
  rw [equalizer, equalizer, ← Subcomplex.preimage_comp, map_path,
    ← Subcomplex.image_le_iff, Subcomplex.image_eq_range, range_le_isom_iff]
  intro x
  -- Membership in the preimage is definitionally membership of the path in isom X.
  -- Rewriting preimage_obj here would also change the subtype underlying x.val.
  have hx : (path f g).app _ x.val ∈ (isom X).obj _ := x.property
  have he := (mem_isom_obj_zero_iff _).1 hx
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ihomObj₀Equiv_ihom_map_app]
  exact (Edge.isEquivalence_mk'_edge_iff _).2 (he.map v)

namespace equalizer

variable {f g} {B Y : SSet.{u}} {f' g' : B ⟶ Y} (u : A ⟶ B) (v : X ⟶ Y)
  (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g')

/-- The functor on equalizers induced by a commuting map of pairs. -/
noncomputable def map : (equalizer f g : SSet) ⟶ equalizer f' g' :=
  Subcomplex.lift ((equalizer f g).ι ≫ homotopyEqualizer.map u v hf hg)
    (by rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
        exact equalizer_le_preimage_map f g u v hf hg)

@[reassoc (attr := simp)]
lemma map_ι :
    map u v hf hg ≫ (equalizer f' g').ι =
      (equalizer f g).ι ≫ homotopyEqualizer.map u v hf hg :=
  Subcomplex.lift_ι _ _

@[simp]
lemma map_id (f g : A ⟶ X) :
    map (f := f) (g := g) (f' := f) (g' := g) (𝟙 A) (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  rw [← cancel_mono (equalizer f g).ι, map_ι, homotopyEqualizer.map_id,
    Category.comp_id, Category.id_comp]

@[reassoc]
lemma map_comp {C Z : SSet.{u}} {f'' g'' : C ⟶ Z} (u' : B ⟶ C) (v' : Y ⟶ Z)
    (hf' : f' ≫ v' = u' ≫ f'') (hg' : g' ≫ v' = u' ≫ g'') :
    map u v hf hg ≫ map u' v' hf' hg' =
      map (f := f) (g := g) (f' := f'') (g' := g'') (u ≫ u') (v ≫ v')
        (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
        (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]) := by
  rw [← cancel_mono (equalizer f'' g'').ι, Category.assoc, map_ι, ← Category.assoc,
    map_ι, Category.assoc, homotopyEqualizer.map_comp, map_ι]

/-- Mapping a diagram pushes forward its family and its invertible structure map. -/
lemma homEquiv_map [Quasicategory X] [Quasicategory Y] (a : P ⟶ equalizer f g) :
    (homEquiv f' g' P (a ≫ map u v hf hg)).val = (homEquiv f g P a).val.map u v hf hg := by
  rw [homEquiv_apply_val, Category.assoc, map_ι, ← Category.assoc,
    homotopyEqualizer.homEquiv_map, homEquiv_apply_val]

/-- On vertices the induced map sends the parameter along `u` and the equivalence along `v`. -/
@[simp]
lemma map_obj₀Equiv_symm (a : A _⦋0⦌) (e : Edge (f.app _ a) (g.app _ a))
    (he : e.IsEquivalence) :
    dsimp% (map u v hf hg).app _ ((obj₀Equiv f g).symm ⟨⟨a, e⟩, he⟩) =
      (obj₀Equiv f' g').symm ⟨⟨u.app _ a, (e.map v).ofEq
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf _) a)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) a)⟩,
          (Edge.isEquivalence_ofEq_iff (e := e.map v)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hf _) a)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) a)).2 (he.map v)⟩ := by
  refine Subtype.ext ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (map_ι u v hf hg) _)
    ((obj₀Equiv f g).symm ⟨⟨a, e⟩, he⟩)).trans
      (homotopyEqualizer.map_obj₀Equiv_symm a u v hf hg e)

end equalizer

end SSet.homotopyEqualizer
