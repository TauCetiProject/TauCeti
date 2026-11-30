/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.HomLimit
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Limit

/-!
# Common stage presentations of affine étale objects

Along a cofiltered inverse system of affine schemes, finitely many objects of the
limit affine étale site can be presented at a common stage mapping to any specified
stage. A finite family of arrows with a common target descends simultaneously
with its source and target objects.

* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {I : Type u} [SmallCategory I] [IsCofiltered I]
  (D : I ⥤ AffineScheme.{u}) {c : Cone D}

/-- The affine-source base-change functor associated with a limit projection. -/
noncomputable abbrev affineEtaleConeStage (c : Cone D) (j : I) :
    (D.obj j).obj.AffineEtaleSource ⥤ c.pt.obj.AffineEtaleSource :=
  let p : c.pt ⟶ D.obj j := c.π.app j
  (affineEtalePseudofunctor.map p.op.toLoc).toFunctor

/-- The base change along a cone leg factors through a specified stage arrow. -/
noncomputable def affineEtaleConeStageCompIso {j k : I} (p : k ⟶ j) :
    (affineEtalePseudofunctor.map (D.map p).op.toLoc).toFunctor ⋙
      affineEtaleConeStage D c k ≅ affineEtaleConeStage D c j :=
  (Cat.Hom.toNatIso (affineEtalePseudofunctor.mapComp'
    (D.map p).op.toLoc (c.π.app k).op.toLoc (c.π.app j).op.toLoc
    (congrArg (·.op.toLoc) (c.w p)))).symm

/-- An affine-source object over the limit comes from some stage. -/
theorem exists_affineEtaleConeStage_iso (hc : IsLimit c) (W : c.pt.obj.AffineEtaleSource) :
    ∃ (j : I) (V : (D.obj j).obj.AffineEtaleSource),
      Nonempty ((affineEtaleConeStage D c j).obj V ≅ W) := by
  let U := c.pt.obj.affineEtaleSourceSpec.asEquivalence.inverse.obj W
  let D₀ := D ⋙ AffineScheme.forgetToScheme
  let c₀ := AffineScheme.forgetToScheme.mapCone c
  have hc₀ := isLimitOfPreserves AffineScheme.forgetToScheme hc
  have : ∀ j, IsAffine (D₀.obj j) := fun j ↦ inferInstanceAs (IsAffine (D.obj j).obj)
  obtain ⟨j, V, ⟨e⟩⟩ :=
    AlgebraicGeometry.Scheme.AffineEtale.exists_baseChange_iso_of_isLimit (D := D₀) (c := c₀) U hc₀
  let V' := (D.obj j).obj.affineEtaleSourceSpec.obj V
  let p : c.pt ⟶ D.obj j := c.π.app j
  let g : c.pt.obj ⟶ (D.obj j).obj := AffineScheme.forgetToScheme.map p
  have : IsAffineHom g := isAffineHom_of_isAffine g
  have eV : (D.obj j).obj.affineEtaleSource.ι.obj V' =
      (AlgebraicGeometry.Scheme.AffineEtale.Spec (D.obj j).obj).obj V :=
    congrArg (fun L ↦ L.obj V)
      (AlgebraicGeometry.Scheme.affineEtaleSourceSpec_comp_ι (D.obj j).obj)
  have eU : c.pt.obj.affineEtaleSource.ι.obj (c.pt.obj.affineEtaleSourceSpec.obj U) =
      (AlgebraicGeometry.Scheme.AffineEtale.Spec c.pt.obj).obj U :=
    congrArg (fun L ↦ L.obj U) (AlgebraicGeometry.Scheme.affineEtaleSourceSpec_comp_ι c.pt.obj)
  refine ⟨j, V', ⟨?_⟩⟩
  -- Unfold the cone-leg base change at the chosen stage.
  change (affineEtalePseudofunctor.map p.op.toLoc).toFunctor.obj V' ≅ W
  rw [affineEtalePseudofunctor_map_toFunctor]
  apply c.pt.obj.affineEtaleSource.fullyFaithfulι.preimageIso
  exact g.affineEtaleSourceBaseChangeCompιIso.app V' ≪≫
    g.smallEtaleBaseChange.mapIso (eqToIso eV) ≪≫ e ≪≫ eqToIso eU.symm ≪≫
    c.pt.obj.affineEtaleSource.ι.mapIso
      (c.pt.obj.affineEtaleSourceSpec.asEquivalence.counitIso.app W)

/-- Finitely many affine-source objects of the limit have presentations at a common later
stage over a specified stage. -/
theorem exists_common_affineEtaleConeStage_iso (hc : IsLimit c) (i : I)
    {ι : Type*} [Finite ι] (U : ι → c.pt.obj.AffineEtaleSource) :
    ∃ (a : Over i) (V : ι → (D.obj a.left).obj.AffineEtaleSource),
      ∀ l, Nonempty ((affineEtaleConeStage D c a.left).obj (V l) ≅ U l) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose j W e using fun l ↦ exists_affineEtaleConeStage_iso D hc (U l)
  let S := insert i (Finset.univ.image j)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists S
  let q : k ⟶ i := (hk (Finset.mem_insert_self _ _)).some
  let p (l : ι) : k ⟶ j l :=
    (hk (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j (Finset.mem_univ l)))).some
  refine ⟨Over.mk q,
    fun l ↦ (affineEtalePseudofunctor.map (D.map (p l)).op.toLoc).toFunctor.obj (W l), fun l ↦ ?_⟩
  exact ⟨(affineEtaleConeStageCompIso D (p l)).app (W l) ≪≫ (e l).some⟩

/-- A finite family of morphisms between objects presented at one stage descends to a
single later stage. The later stage comes with one arrow to the original stage for
the whole family. -/
private theorem exists_affineEtaleCommonStageHom {i : I}
    (V : (D.obj i).obj.AffineEtaleSource) (hc : IsLimit c) {ι : Type*} [Finite ι]
    (W : ι → (D.obj i).obj.AffineEtaleSource)
    (f : ∀ l, (affineEtalePseudofunctor.coneHomWeight D (W l) c).obj V) :
    ∃ a : (Over i)ᵒᵖ, ∀ l,
      ∃ g : ((affineEtalePseudofunctor.stageHomDiagram D (W l)).obj a).obj V,
        ((affineEtalePseudofunctor.stageHomComparison D (W l) c).app a).app V g = f l := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose a g hg using fun l ↦ Types.jointly_surjective_of_isColimit
    (isColimitAffineEtaleStageHom D (W l) V hc) (f l)
  obtain ⟨b, hb⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image fun l ↦ (a l).unop)
  refine ⟨op b, fun l ↦ ?_⟩
  let p : b ⟶ (a l).unop := (hb (Finset.mem_image_of_mem _ (Finset.mem_univ l))).some
  let F := affineEtalePseudofunctor.stageHomDiagram D (W l)
  let t := affineEtalePseudofunctor.stageHomComparison D (W l) c
  refine ⟨(F.map p.op).app V (g l), ?_⟩
  have h : F.map p.op ≫ t.app (op b) = t.app (a l) := by
    have h := t.naturality p.op
    rw [Functor.const_obj_map] at h
    erw [Category.comp_id] at h
    exact h
  have h' := NatTrans.congr_app h V
  -- Evaluate the natural-transformation equality on the chosen stage generator.
  change ((F.map p.op ≫ t.app (op b)).app V) (g l) = f l
  exact (congrArg (fun m ↦ m (g l)) h').trans (hg l)

/-- A finite family of arrows with common target at the limit admits a simultaneous
presentation at one stage over any chosen original stage. -/
theorem exists_affineEtaleStageFamily (hc : IsLimit c) (i : I)
    {ι : Type*} [Finite ι] {X : c.pt.obj.AffineEtaleSource}
    {U : ι → c.pt.obj.AffineEtaleSource} (f : ∀ l, U l ⟶ X) :
    ∃ (a : Over i) (V : (D.obj a.left).obj.AffineEtaleSource)
      (W : ι → (D.obj a.left).obj.AffineEtaleSource)
      (g : ∀ l, W l ⟶ V) (e : (affineEtaleConeStage D c a.left).obj V ≅ X)
      (eW : ∀ l, (affineEtaleConeStage D c a.left).obj (W l) ≅ U l),
      ∀ l, (affineEtaleConeStage D c a.left).map (g l) ≫ e.hom = (eW l).hom ≫ f l := by
  classical
  obtain ⟨a, V, e⟩ := exists_common_affineEtaleConeStage_iso D hc i
    (fun l : Option ι ↦ l.elim X U)
  let ej (l : Option ι) := (e l).some
  let h (l : ι) : (affineEtalePseudofunctor.coneHomWeight D (V (some l)) c).obj (V none) :=
    (ej (some l)).hom ≫ f l ≫ (ej none).inv
  obtain ⟨b, hb⟩ := exists_affineEtaleCommonStageHom D (V none) hc
    (fun l : ι ↦ V (some l)) h
  choose g hg using hb
  let q := b.unop.hom
  let L := (affineEtalePseudofunctor.map (D.map q).op.toLoc).toFunctor
  let iso := affineEtaleConeStageCompIso D q (c := c)
  refine ⟨Over.mk (q ≫ a.hom), L.obj (V none), fun l ↦ L.obj (V (some l)), g,
    iso.app (V none) ≪≫ ej none, fun l ↦ iso.app (V (some l)) ≪≫ ej (some l), ?_⟩
  intro l
  have hh := hg l
  erw [Pseudofunctor.stageHomComparison_app_apply,
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at hh
  -- Cone-leg coherence expresses the comparison by conjugation with the base-change isomorphism.
  change (iso.inv.app (V (some l))) ≫ (affineEtaleConeStage D c b.unop.left).map (g l) ≫
    iso.hom.app (V none) = h l at hh
  let a₀ := iso.app (V (some l))
  let b₀ := iso.app (V none)
  let v := (affineEtaleConeStage D c b.unop.left).map (g l)
  have hleft : a₀.inv ≫ v ≫ b₀.hom = (ej (some l)).hom ≫ f l ≫ (ej none).inv := hh
  have hright : v ≫ b₀.hom =
      ((a₀.hom ≫ (ej (some l)).hom) ≫ f l) ≫ (ej none).inv := by
    exact (a₀.inv_comp_eq.mp hleft).trans
      ((Category.assoc a₀.hom (ej (some l)).hom (f l ≫ (ej none).inv)).symm.trans
        (Category.assoc (a₀.hom ≫ (ej (some l)).hom) (f l) (ej none).inv).symm)
  -- The witnesses chosen above use the pulled-back map v and the components a₀ and b₀
  -- of the cone comparison. Naming those components lets Iso.trans_hom expand both
  -- composite isomorphisms in the displayed equation.
  change v ≫ (b₀ ≪≫ ej none).hom = (a₀ ≪≫ ej (some l)).hom ≫ f l
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc v]
  exact (ej none).eq_comp_inv.mp hright

end TauCeti.AlgebraicGeometry.Scheme
