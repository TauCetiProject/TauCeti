/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Base change of invariant differentials

Let `G` be a monoid scheme over `S` and `G'` a monoid scheme over `S'`. Given a cartesian square
with top morphism `p : G'.left ⟶ G.left` and bottom morphism `g : S' ⟶ S` over which the unit
section of `G'` is the base change of the unit section of `G`, the pullback of the invariant
differentials of `G` along `g` is the module of invariant differentials of `G'`.

## Main declarations

* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso`: the base-change isomorphism of
  invariant differentials, with its hom formula
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom`.
* `TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso` and
  `TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso`: the base-change isomorphisms of
  invariant-differential bundles and of their determinants.
* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_id` and
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_comp`: base change of invariant
  differentials is compatible with the identity square and with composition of squares.
* `TauCeti.GroupScheme.rank_invariantDifferentialsBundle_baseChange`: base change preserves the
  rank at corresponding points.

## References

* The Stacks Project, Tag 01V0, base change of relative differentials.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S S' : Scheme.{u}}

/-- Base change of invariant differentials along a cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (Scheme.Modules.pullback g).obj (invariantDifferentials G) ≅ invariantDifferentials G' :=
  (Scheme.Modules.pullback g).mapIso (invariantDifferentialsIso G).symm ≪≫
    (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).app
        G.hom.relativeDifferentials ≪≫
    (Scheme.Modules.pullback η[G'].left).mapIso H.relativeDifferentialsBaseChangeIso ≪≫
    invariantDifferentialsIso G'

/-- On underlying modules, the base-change isomorphism of invariant differentials is the
comparison of composite pullbacks around the square followed by the base change of relative
differentials. -/
theorem invariantDifferentialsBaseChangeIso_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom =
      (Scheme.Modules.pullback g).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).hom.app
            G.hom.relativeDifferentials ≫
          (Scheme.Modules.pullback η[G'].left).map H.relativeDifferentialsBaseChangeIso.hom ≫
            (invariantDifferentialsIso G').hom :=
  (rfl)

/-- Base change of invariant differentials along the identity square is the identity pullback
comparison. -/
@[simp]
theorem invariantDifferentialsBaseChangeIso_id (G : Over S) [MonObj G] :
    (invariantDifferentialsBaseChangeIso (𝟙 S) G G (𝟙 G.left)
      IsPullback.of_id_fst (by simp)).hom =
      (Scheme.Modules.pullbackId S).hom.app (invariantDifferentials G) := by
  rw [invariantDifferentialsBaseChangeIso_hom]
  have key : ∀ (sq : CommSq (𝟙 S) (η[G].left) (η[G].left) (𝟙 G.left)),
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app
          G.hom.relativeDifferentials =
        (Scheme.Modules.pullbackId S).hom.app
            ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) ≫
          (Scheme.Modules.pullback (η[G].left)).map
            ((Scheme.Modules.pullbackId G.left).inv.app G.hom.relativeDifferentials) := by
    intro sq
    let C : CommSq (η[G].left) (𝟙 S) (𝟙 G.left) (η[G].left) :=
      ⟨by simp⟩
    have hsq : sq = C.flip := Subsingleton.elim _ _
    rw [hsq, ← Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip C
      G.hom.relativeDifferentials]
    exact Scheme.Modules.pullbackCompIsoOfCommSq_id_inv_app (η[G].left) (by simp)
      G.hom.relativeDifferentials
  rw [key]
  have hrel : (IsPullback.of_id_fst (f := G.hom)).relativeDifferentialsBaseChangeIso.hom =
      (Scheme.Modules.pullbackId G.left).hom.app G.hom.relativeDifferentials := by
    rw [IsPullback.relativeDifferentialsBaseChangeIso_hom]
    exact CommSq.relativeDifferentialsPullbackHom_id _
  rw [hrel]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, (Scheme.Modules.pullbackId S).hom.naturality
    (invariantDifferentialsIso G).inv]
  simp only [CategoryTheory.Functor.id_map]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Pasting the pullback comparisons of two unit-compatible squares around the composite of the
two base changes. -/
private lemma pullbackCompIsoOfCommSq_horiz_comp_unit
    {S'' : Scheme.{u}} (g₂ : S'' ⟶ S') (g₁ : S' ⟶ S)
    (G : Over S) [MonObj G] (G' : Over S') [MonObj G'] (G'' : Over S'') [MonObj G'']
    (p₁ : G'.left ⟶ G.left)
    (hunit₁ : η[G'].left ≫ p₁ = g₁ ≫ η[G].left)
    (p₂ : G''.left ⟶ G'.left)
    (hunit₂ : η[G''].left ≫ p₂ = g₂ ≫ η[G'].left)
    {sq : CommSq (g₂ ≫ g₁) (η[G''].left) (η[G].left) (p₂ ≫ p₁)} :
    (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app
        G.hom.relativeDifferentials ≫
      (Scheme.Modules.pullback (η[G''].left)).map
        ((Scheme.Modules.pullbackComp p₂ p₁).inv.app
          G.hom.relativeDifferentials) =
    (Scheme.Modules.pullbackComp g₂ g₁).inv.app
        ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) ≫
      (Scheme.Modules.pullback g₂).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq
          (⟨hunit₁.symm⟩ : CommSq g₁ (η[G'].left) (η[G].left) p₁)).hom.app
            G.hom.relativeDifferentials) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq
          (⟨hunit₂.symm⟩ : CommSq g₂ (η[G''].left) (η[G'].left) p₂)).hom.app
            ((Scheme.Modules.pullback p₁).obj G.hom.relativeDifferentials) := by
  let C₁ : CommSq g₁ (η[G'].left) (η[G].left) p₁ := ⟨hunit₁.symm⟩
  let C₂ : CommSq g₂ (η[G''].left) (η[G'].left) p₂ := ⟨hunit₂.symm⟩
  have hsq : sq = C₂.horiz_comp C₁ := Subsingleton.elim _ _
  rw [hsq]
  exact Scheme.Modules.pullbackCompIsoOfCommSq_horiz_comp_hom_app C₂ C₁
    G.hom.relativeDifferentials

/-- Naturality of the pullback comparison of a base-change square along the relative-differential
comparison of a pullback square. -/
private lemma pullbackCompIsoOfCommSq_naturality_unit
    {S S' S'' : Scheme.{u}} {g₂ : S'' ⟶ S'} {g₁ : S' ⟶ S}
    {G : Over S} {G' : Over S'} [MonObj G'] {G'' : Over S''} [MonObj G'']
    {p₁ : G'.left ⟶ G.left} (H₁ : IsPullback p₁ G'.hom G.hom g₁)
    {p₂ : G''.left ⟶ G'.left}
    (C₂ : CommSq g₂ (η[G''].left) (η[G'].left) p₂) :
    (Scheme.Modules.pullback g₂).map
        ((Scheme.Modules.pullback (η[G'].left)).map
          H₁.toCommSq.relativeDifferentialsPullbackHom) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq C₂).hom.app
        G'.hom.relativeDifferentials =
    (Scheme.Modules.pullbackCompIsoOfCommSq C₂).hom.app
        ((Scheme.Modules.pullback p₁).obj G.hom.relativeDifferentials) ≫
      (Scheme.Modules.pullback (η[G''].left)).map
        ((Scheme.Modules.pullback p₂).map
          H₁.toCommSq.relativeDifferentialsPullbackHom) := by
  simpa only [Functor.comp_map] using
    (Scheme.Modules.pullbackCompIsoOfCommSq C₂).hom.naturality
      H₁.toCommSq.relativeDifferentialsPullbackHom

/-- Base change of invariant differentials is compatible with pasting two unit-compatible
cartesian squares. -/
theorem invariantDifferentialsBaseChangeIso_comp {S'' : Scheme.{u}}
    (g₂ : S'' ⟶ S') (g₁ : S' ⟶ S) (G : Over S) [MonObj G]
    (G' : Over S') [MonObj G'] (G'' : Over S'') [MonObj G'']
    (p₁ : G'.left ⟶ G.left) (H₁ : IsPullback p₁ G'.hom G.hom g₁)
    (hunit₁ : η[G'].left ≫ p₁ = g₁ ≫ η[G].left)
    (p₂ : G''.left ⟶ G'.left) (H₂ : IsPullback p₂ G''.hom G'.hom g₂)
    (hunit₂ : η[G''].left ≫ p₂ = g₂ ≫ η[G'].left) :
    (invariantDifferentialsBaseChangeIso (g₂ ≫ g₁) G G'' (p₂ ≫ p₁)
        (H₂.paste_horiz H₁)
        (by rw [← Category.assoc, hunit₂, Category.assoc, hunit₁, ← Category.assoc])).hom =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map
          (invariantDifferentialsBaseChangeIso g₁ G G' p₁ H₁ hunit₁).hom ≫
        (invariantDifferentialsBaseChangeIso g₂ G' G'' p₂ H₂ hunit₂).hom := by
  simp only [invariantDifferentialsBaseChangeIso_hom,
    IsPullback.relativeDifferentialsBaseChangeIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (Scheme.Modules.pullback g₂)
    (invariantDifferentialsIso G').hom (invariantDifferentialsIso G').inv, Iso.hom_inv_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  have hnat :
      (Scheme.Modules.pullback (g₂ ≫ g₁)).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackComp g₂ g₁).inv.app
          ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullback g₁).map
          (invariantDifferentialsIso G).inv) := by
    simpa only [Functor.comp_map] using
      (Scheme.Modules.pullbackComp g₂ g₁).inv.naturality (invariantDifferentialsIso G).inv
  conv_rhs => rw [← Category.assoc, ← hnat, Category.assoc]
  apply (cancel_epi ((Scheme.Modules.pullback (g₂ ≫ g₁)).map
    (invariantDifferentialsIso G).inv)).mpr
  have hH : (H₂.paste_horiz H₁).toCommSq.relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackComp p₂ p₁).inv.app G.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback p₂).map
          H₁.toCommSq.relativeDifferentialsPullbackHom ≫
        H₂.toCommSq.relativeDifferentialsPullbackHom := by
    exact CommSq.relativeDifferentialsPullbackHom_comp H₂.toCommSq H₁.toCommSq
  rw [hH]
  simp only [Functor.map_comp]
  simp only [Category.assoc]
  let C₂ : CommSq g₂ (η[G''].left) (η[G'].left) p₂ := ⟨hunit₂.symm⟩
  conv_lhs => rw [← Category.assoc]
  rw [pullbackCompIsoOfCommSq_horiz_comp_unit g₂ g₁ G G' G'' p₁ hunit₁ p₂ hunit₂]
  conv_rhs => enter [2, 2]; rw [← Category.assoc]
  rw [pullbackCompIsoOfCommSq_naturality_unit H₁ C₂]
  simp only [Category.assoc]

/-- The base change of the invariant-differential bundle of a smooth monoid scheme along a
cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBundleBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
        (invariantDifferentialsBundle G) ≅
      invariantDifferentialsBundle G' := by
  letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  let eModule :
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
          (invariantDifferentialsBundle G)).obj ≅
        (invariantDifferentialsBundle G').obj :=
    eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
        (invariantDifferentialsBundle G)) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≪≫
      invariantDifferentialsBaseChangeIso g G G' p H hunit ≪≫
      eqToIso (invariantDifferentialsBundle_obj G').symm
  exact ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree S') eModule

/-- On underlying modules, the base-change isomorphism of invariant-differential bundles is the
base-change isomorphism of invariant differentials. -/
theorem invariantDifferentialsBundleBaseChangeIso_hom_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit).hom.hom =
      eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
          (invariantDifferentialsBundle G)) ≫
        eqToHom (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≫
        (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom ≫
        eqToHom (invariantDifferentialsBundle_obj G').symm :=
  by
    let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    rfl

/-- Base change of invariant-differential bundles preserves rank at corresponding points. -/
theorem rank_invariantDifferentialsBundle_baseChange
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) (s : S') :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (invariantDifferentialsBundle G').rank s =
      (invariantDifferentialsBundle G).rank (g s) := by
  let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply g
    (invariantDifferentialsBundle G) s]
  exact (congrArg (fun r => r s)
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)))).symm

/-- The base change of the determinant of the invariant-differential bundle along a cartesian
square of smooth monoid schemes respecting the unit sections. -/
noncomputable def invariantDifferentialsDetBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det
          (invariantDifferentialsBundle G)) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det (invariantDifferentialsBundle G') :=
  by
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
      (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)

/-- `invariantDifferentialsDetBaseChangeIso` is the determinant pullback comparison applied to
the base-change comparison of invariant-differential bundles. -/
theorem invariantDifferentialsDetBaseChangeIso_def
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    invariantDifferentialsDetBaseChangeIso g G G' p H hunit =
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit) :=
  by
    let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    rfl

end

end TauCeti.GroupScheme
