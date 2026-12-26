/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Transpose
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Reindex

/-!
# Cartesian nerves with one unrestricted direction

If every first-direction map is allowed and all second-direction maps are monomorphisms,
then the diagonal restriction of cartesian grids admits a section. Its composite with the
restriction is homotopic to the identity by a zigzag of two homotopies fixing all vertices.
Both homotopies start with the grid obtained by replacing `(i, j)` with `(i, min i j)`.
Transposing the grids gives the corresponding gluing theorem with the two directions
interchanged.
-/

open CategoryTheory Opposite Simplicial SSet MonoidalCategory

universe u v

namespace TauCeti

variable {C : Type u} [Category.{v} C] {E : MorphismProperty C}

namespace cartesianNerve

/-- Extend a chain to a cartesian grid by keeping the second direction constant. -/
public def ofChain (C : Type u) [Category.{v} C] (E : MorphismProperty C)
    [E.ContainsIdentities] : nerve C ⟶ cartesianNerve C ⊤ E where
  app m := TypeCat.ofHom fun F ↦ ⟨CategoryTheory.Prod.fst _ _ ⋙ F, {
    fst_mem := fun _ _ _ _ ↦ trivial
    snd_mem := fun i _ _ _ ↦ by
      change E (F.map (𝟙 i))
      rw [F.map_id]
      exact E.id_mem _
    isPullback := fun {i i' j j'} h _ ↦ by
      change IsPullback (F.map (𝟙 i)) (F.map (homOfLE h)) (F.map (homOfLE h)) (F.map (𝟙 i'))
      rw [F.map_id, F.map_id]
      exact IsPullback.id_horiz _ }⟩
  naturality _ _ _ := rfl

/-- A grid extended from a chain evaluates by projection to the first coordinate. -/
@[simp]
public lemma ofChain_app_apply_coe (E : MorphismProperty C) [E.ContainsIdentities]
    {n : SimplexCategoryᵒᵖ} (F : (nerve C).obj n) :
    ((ofChain C E).app n F).val = CategoryTheory.Prod.fst _ _ ⋙ F :=
  (rfl)

@[reassoc (attr := simp)]
public lemma ofChain_cartesianNerveToNerve (C : Type u) [Category.{v} C]
    (E : MorphismProperty C) [E.ContainsIdentities] :
    ofChain C E ≫ cartesianNerveToNerve C ⊤ E = 𝟙 _ := by
  ext n F : 4
  exact cartesianNerveToNerve_app_apply ((ofChain C E).app n F)

variable {I J : Type} [LinearOrder I] [LinearOrder J]

private def index (b : Bool) (t : I →o Fin 2) (i j : I) : I :=
  if b then (if t i = 0 then min i j else j)
  else (if t j = 0 then min i j else i)

private lemma index_min (b : Bool) (t : I →o Fin 2) ⦃i i' j j' : I⦄
    (hi : i ≤ i') (hj : j ≤ j') :
    index b t i j = min (index b t i j') (index b t i' j) := by
  have hi' := t.monotone hi
  have hj' := t.monotone hj
  cases b <;> simp only [index, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> grind

private lemma index_map (b : Bool) (t : I →o Fin 2) (f : J →o I) (i j : J) :
    f (index b (t.comp f) i j) = index b t (f i) (f j) := by
  simp [index, apply_ite f, f.monotone.map_min]

variable (hE : E ≤ MorphismProperty.monomorphisms C)

private def deform (b : Bool) :
    cartesianNerve C ⊤ E ⊗ Δ[1] ⟶ cartesianNerve C ⊤ E where
  app m := TypeCat.ofHom fun x ↦ ⟨_, x.1.property.reindex_of_min hE
    (index b (stdSimplex.asOrderHom x.2)) (index_min b _)⟩
  naturality m n θ := by
    ext x : 3
    apply Subtype.ext
    let t := stdSimplex.asOrderHom x.2
    let f := θ.unop.toOrderHom
    let r := f.monotone.functor.prod f.monotone.functor
    have e : cartesianGridReindex (index b (t.comp f)) (index_min b _) ⋙ r =
        r ⋙ cartesianGridReindex (index b t) (index_min b _) :=
      CategoryTheory.Functor.ext (fun p ↦ Prod.ext rfl (index_map b t f p.1 p.2))
    exact congrArg (· ⋙ x.1.val) e

private lemma deform_zero :
    ι₀ ≫ deform hE true = ι₀ ≫ deform hE false := by
  ext n x : 4
  rfl

private lemma deform_one :
    ι₁ ≫ deform hE true = 𝟙 _ := by
  ext n x : 4
  rfl

private lemma deform_one_diagonal [E.ContainsIdentities] :
    ι₁ ≫ deform hE false = cartesianNerveToNerve C ⊤ E ≫ ofChain C E := by
  ext n x : 4
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, types_comp_apply,
    cartesianNerveToNerve_app_apply]
  rfl

private lemma deform_verticalEdge (b : Bool) (x : (cartesianNerve C ⊤ E) _⦋0⦌) :
    (deform hE b).app _ (verticalEdge x) = (cartesianNerve C ⊤ E).σ 0 x := by
  apply Subtype.ext
  let f := (SimplexCategory.σ (n := 0) 0).toOrderHom.monotone.functor
  let t := stdSimplex.asOrderHom (verticalEdge x).2
  have e : cartesianGridReindex (index b t) (index_min b t) ⋙ f.prod f = f.prod f :=
    CategoryTheory.Functor.ext (fun _ ↦ @Subsingleton.elim (Fin 1 × Fin 1) _ _ _)
  change cartesianGridReindex (index b t) (index_min b t) ⋙ (verticalEdge x).1.val = _
  rw [verticalEdge_fst]
  exact congrArg (· ⋙ x.val) e

end cartesianNerve

open cartesianNerve

/-- When the first direction is unrestricted and the second consists of monomorphisms
including all identities, the cartesian nerve recovers the ordinary nerve up to categorical
equivalence. Neither pullbacks in `C` nor stability properties of `E` are needed. -/
public theorem cartesianNerveToNerve_isEquivalence_hoFunctor_of_monomorphisms
    [E.ContainsIdentities] (hE : E ≤ MorphismProperty.monomorphisms C)
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (SSet.hoFunctor.map ((MonoidalClosed.pre
      (cartesianNerveToNerve C ⊤ E)).app Q)).toFunctor.IsEquivalence := by
  refine isEquivalence_hoFunctor_map_pre_of_retraction _ (ofChain C E)
    (ofChain_cartesianNerveToNerve C E) (ι₀ ≫ deform hE true)
    (.mk' _ rfl (deform_one hE)) (.mk' _ (deform_zero hE).symm (deform_one_diagonal hE))
    (fun x ↦ ?_) (fun x ↦ ?_) Q
  · exact Homotopy.isIso_homMk_component_of_verticalEdge _ x (deform_verticalEdge hE true x)
  · exact Homotopy.isIso_homMk_component_of_verticalEdge _ x (deform_verticalEdge hE false x)

/-- If the horizontal direction is unrestricted and the vertical direction consists of
monomorphisms including all identities, then restriction along the diagonal is a categorical
equivalence. -/
public theorem cartesianNerveToNerve_isEquivalence_hoFunctor_of_monomorphisms_fst
    [E.ContainsIdentities] (hE : E ≤ MorphismProperty.monomorphisms C)
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (SSet.hoFunctor.map ((MonoidalClosed.pre
      (cartesianNerveToNerve C E ⊤)).app Q)).toFunctor.IsEquivalence := by
  rw [← transpose_hom_cartesianNerveToNerve C E ⊤, MonoidalClosed.pre_map, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor]
  let e := (MonoidalClosed.internalHom.mapIso (transpose C E ⊤).op).app Q
  exact @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (cartesianNerveToNerve_isEquivalence_hoFunctor_of_monomorphisms hE Q)
    (Cat.equivOfIso (hoFunctor.mapIso e)).isEquivalence_functor

end TauCeti
