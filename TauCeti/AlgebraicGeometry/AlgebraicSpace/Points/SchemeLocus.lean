/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Opens
public import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.AlgebraicGeometry.Sites.Representability
import TauCeti.AlgebraicGeometry.Sites.MorphismProperty
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# The largest open subscheme of an algebraic space

An algebraic space covered by open subspaces that are schemes is a scheme: the schemes glue, because
an algebraic space is a sheaf for the Zariski topology. So every algebraic space `F` has a largest
open subspace that is a scheme (Stacks, Lemma 66.13.1 (03JH)). Its set of points is the
*scheme locus* `Spaces.schemeLocus F`, the open set of those points of `|F|` that have an open
neighbourhood which is a scheme. Here a presheaf on schemes is a scheme if it is representable, and
the open subspace of an open subset `W` of `|F|` is `Spaces.opensSubfunctor W`.

Being a scheme can thus be checked locally on `|F|`. Under a morphism `G ⟶ F` representable by
schemes, the inverse image of the scheme locus of `F` is contained in that of `G`, and for open
immersions the two are equal.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.schemeLocus F`: the set of points of the largest open subscheme
  of `F`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.isRepresentable_of_forall_exists_mem_range_ofHom`: a Zariski
  sheaf with a small cover by schemes, open in it, is a scheme.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isRepresentable_opensSubfunctor_iSup`: a union
  of open subschemes of an algebraic space is a scheme.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isGreatest_schemeLocus`: the scheme locus of an
  algebraic space is its largest open subscheme.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isRepresentable_opensSubfunctor_iff`: an open
  subspace of an algebraic space is a scheme if and only if it is contained in the scheme locus.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.schemeLocus_eq_top_iff`: an algebraic space is
  a scheme if and only if its scheme locus contains every point.
* `TauCeti.AlgebraicGeometry.Spaces.comap_schemeLocus_eq`: the scheme locus of an open subspace.

## References

* [Stacks Project, Lemma 66.13.1](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Lemma 26.15.4](https://stacks.math.columbia.edu/tag/01JJ)
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G : SchemePresheaf.{u}}

/-- **Gluing schemes inside a Zariski sheaf** (Stacks, Lemma 26.15.4 (01JJ)): a Zariski sheaf `F` on
schemes is a scheme if there is a small family of morphisms `h_{X i} ⟶ F` representable by open
immersions whose images cover `|F|`. -/
theorem isRepresentable_of_forall_exists_mem_range_ofHom {ι : Type*} [Small.{u} ι]
    (hF : Presheaf.IsSheaf Scheme.zariskiTopology F) {X : ι → Scheme.{u}}
    {f : ∀ i, yoneda.obj (X i) ⟶ F} (hf : ∀ i, MorphismProperty.presheaf @IsOpenImmersion (f i))
    (hs : ∀ p : pointSet F, ∃ i, p ∈ Set.range (pointSet.ofHom (f i))) : F.IsRepresentable := by
  let e := (equivShrink.{u} ι).symm
  have := Scheme.isLocallySurjective_sigmaDesc (fun i ↦ hf (e i)) fun T g x ↦ by
    obtain ⟨i, y, hy⟩ := hs (pointSet.ofHom g x)
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨w, -, hw⟩ := pointSet.exists_ofHom_eq_apply_eq ((hf (e i)).rep.isPullback g)
      (q := pointSet.ofHom (𝟙 _) y) (by simpa using hy)
    exact ⟨i, w, hw⟩
  exact Scheme.LocalRepresentability.isRepresentable (F := ⟨F, hF⟩) fun i ↦ hf (e i)

/-- An open subspace of an open subspace that is a scheme is a scheme. -/
theorem isRepresentable_opensSubfunctor_of_le {W W' : Opens (pointSet F)} (h : W ≤ W')
    (_ : (opensSubfunctor W').toFunctor.IsRepresentable) :
    (opensSubfunctor W).toFunctor.IsRepresentable :=
  (presheaf_isOpenImmersion_homOfLe_opensSubfunctor h).rep.isRepresentable_of_isPullback
    (IsPullback.id_horiz _)

/-- If `f : G ⟶ F` is representable by schemes, then the inverse image in `G` of an open subscheme
of `F` is a scheme. -/
theorem isRepresentable_opensSubfunctor_comap {f : G ⟶ F} (hf : yoneda.relativelyRepresentable f)
    {W : Opens (pointSet F)} (hW : (opensSubfunctor W).toFunctor.IsRepresentable) :
    (opensSubfunctor (W.comap ⟨_, pointSet.continuous_map f⟩)).toFunctor.IsRepresentable := by
  rw [opensSubfunctor_comap]
  exact hf.isRepresentable_of_isPullback (Subfunctor.isPullback_fromPreimage _ f)

/-- The *scheme locus* of a presheaf `F` on schemes: the set of points of `|F|` with an open
neighbourhood whose open subspace is a scheme. For an algebraic space `F` its open subspace is the
largest open subscheme of `F` (`IsAlgebraicSpace.isGreatest_schemeLocus`). -/
def schemeLocus (F : SchemePresheaf.{u}) : Opens (pointSet F) :=
  sSup {W | (opensSubfunctor W).toFunctor.IsRepresentable}

/-- A point lies in the scheme locus exactly when it has an open neighbourhood that is a scheme. -/
theorem mem_schemeLocus_iff {p : pointSet F} :
    p ∈ schemeLocus F ↔
      ∃ W : Opens (pointSet F), (opensSubfunctor W).toFunctor.IsRepresentable ∧ p ∈ W := by
  simp [schemeLocus, Opens.mem_sSup]

/-- An open subscheme is contained in the scheme locus. -/
theorem le_schemeLocus {W : Opens (pointSet F)}
    (h : (opensSubfunctor W).toFunctor.IsRepresentable) : W ≤ schemeLocus F :=
  le_sSup h

/-- The image of a morphism `h_X ⟶ F` representable by open immersions is contained in the scheme
locus. -/
theorem ofHom_mem_schemeLocus {X : Scheme.{u}} {j : yoneda.obj X ⟶ F}
    (hj : MorphismProperty.presheaf @IsOpenImmersion j) (x : X) :
    pointSet.ofHom j x ∈ schemeLocus F := by
  obtain ⟨W, e, hW, -⟩ := exists_iso_opensSubfunctor hj
  refine mem_schemeLocus_iff.2 ⟨W, .mk' e, ?_⟩
  rw [← SetLike.mem_coe, hW, ← pointSet.map_comp_homeomorphOfScheme]
  exact ⟨_, rfl⟩

/-- A point lies in the scheme locus exactly when it is in the image of a morphism `h_X ⟶ F`
representable by open immersions. -/
theorem mem_schemeLocus_iff_exists_ofHom {p : pointSet F} :
    p ∈ schemeLocus F ↔ ∃ (X : Scheme.{u}) (j : yoneda.obj X ⟶ F),
      MorphismProperty.presheaf @IsOpenImmersion j ∧ p ∈ Set.range (pointSet.ofHom j) := by
  refine ⟨fun hp ↦ ?_, fun ⟨X, j, hj, x, hx⟩ ↦ hx ▸ ofHom_mem_schemeLocus hj x⟩
  obtain ⟨W, hW, hp⟩ := mem_schemeLocus_iff.1 hp
  refine ⟨_, (opensSubfunctor W).toFunctor.reprW.hom ≫ (opensSubfunctor W).ι,
    (MorphismProperty.relative_respectsIso _).precomp _ _ _
      (presheaf_isOpenImmersion_opensSubfunctor_ι W), ?_⟩
  rw [← SetLike.mem_coe, ← range_map_opensSubfunctor_ι] at hp
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨r, rfl⟩ :=
    (pointSet.map_bijective_of_isIso (opensSubfunctor W).toFunctor.reprW.hom).surjective q
  obtain ⟨x, rfl⟩ := (pointSet.homeomorphOfScheme _).surjective r
  exact ⟨x, by simp⟩

/-- A scheme is its own scheme locus. -/
@[simp]
theorem schemeLocus_eq_top [F.IsRepresentable] : schemeLocus F = ⊤ :=
  top_le_iff.1 <| le_schemeLocus <| by
    rw [opensSubfunctor_top]
    exact .mk' (F.reprW ≪≫ (asIso (⊤ : Subfunctor F).ι).symm)

/-- If `f : G ⟶ F` is representable by schemes, then the inverse image of the scheme locus of `F` is
contained in the scheme locus of `G`. -/
theorem comap_schemeLocus_le {f : G ⟶ F} (hf : yoneda.relativelyRepresentable f) :
    (schemeLocus F).comap ⟨_, pointSet.continuous_map f⟩ ≤ schemeLocus G := by
  intro q hq
  obtain ⟨W, hW, hq⟩ := mem_schemeLocus_iff.1 hq
  exact mem_schemeLocus_iff.2 ⟨_, isRepresentable_opensSubfunctor_comap hf hW, hq⟩

/-- If `j : G ⟶ F` is representable by open immersions, then the scheme locus of `G` is the inverse
image of the scheme locus of `F`. -/
theorem comap_schemeLocus_eq {j : G ⟶ F} (hj : MorphismProperty.presheaf @IsOpenImmersion j) :
    (schemeLocus F).comap ⟨_, pointSet.continuous_map j⟩ = schemeLocus G := by
  refine (comap_schemeLocus_le hj.rep).antisymm fun q hq ↦ ?_
  obtain ⟨X, i, hi, x, rfl⟩ := mem_schemeLocus_iff_exists_ofHom.1 hq
  have : MorphismProperty.IsStableUnderComposition @IsOpenImmersion.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have h := ofHom_mem_schemeLocus
    ((MorphismProperty.relative_isStableUnderComposition (F := yoneda)
      (P := @IsOpenImmersion.{u})).comp_mem _ _ hi hj) x
  simpa using h

namespace IsAlgebraicSpace

/-- **A union of open subschemes of an algebraic space is a scheme.** The family may have any
size. -/
theorem isRepresentable_opensSubfunctor_iSup (hF : IsAlgebraicSpace F) {ι : Sort*}
    {W : ι → Opens (pointSet F)}
    (hW : ∀ i, (Spaces.opensSubfunctor (W i)).toFunctor.IsRepresentable) :
    (Spaces.opensSubfunctor (⨆ i, W i)).toFunctor.IsRepresentable := by
  have hV := hF.opensSubfunctor (⨆ i, W i)
  obtain ⟨U, a, ha⟩ := hV.exists_etaleAtlas
  -- One open subscheme for each point of an atlas is enough, and makes the family small.
  have key (x : U) : ∃ (X : Scheme.{u}) (j : yoneda.obj X ⟶ _),
      MorphismProperty.presheaf @IsOpenImmersion j ∧
        pointSet.ofHom a x ∈ Set.range (pointSet.ofHom j) := by
    rw [← mem_schemeLocus_iff_exists_ofHom,
      ← comap_schemeLocus_eq (presheaf_isOpenImmersion_opensSubfunctor_ι _)]
    have hx : pointSet.map (Spaces.opensSubfunctor (⨆ i, W i)).ι (pointSet.ofHom a x) ∈ ⨆ i, W i :=
      SetLike.mem_coe.1 (range_map_opensSubfunctor_ι (⨆ i, W i) ▸ Set.mem_range_self _)
    exact iSup_le (fun i ↦ le_schemeLocus (hW i)) hx
  choose X j hj hx using key
  refine isRepresentable_of_forall_exists_mem_range_ofHom hV.isSheaf_zariskiTopology hj fun p ↦ ?_
  obtain ⟨x, rfl⟩ := ha.ofHom_surjective p
  exact ⟨x, hx x⟩

/-- **The largest open subscheme of an algebraic space** (Stacks, Lemma 66.13.1 (03JH)): among the
open subspaces of an algebraic space that are schemes there is a largest one, whose set of points is
the scheme locus. -/
@[stacks 03JH]
theorem isGreatest_schemeLocus (hF : IsAlgebraicSpace F) :
    IsGreatest {W | (Spaces.opensSubfunctor W).toFunctor.IsRepresentable} (schemeLocus F) := by
  refine ⟨?_, fun _ hW ↦ le_schemeLocus hW⟩
  rw [Set.mem_ofPred_eq, schemeLocus, sSup_eq_iSup']
  exact hF.isRepresentable_opensSubfunctor_iSup fun W ↦ W.property

/-- An open subspace of an algebraic space is a scheme if and only if it is contained in the scheme
locus. -/
theorem isRepresentable_opensSubfunctor_iff (hF : IsAlgebraicSpace F) {W : Opens (pointSet F)} :
    (Spaces.opensSubfunctor W).toFunctor.IsRepresentable ↔ W ≤ schemeLocus F :=
  ⟨le_schemeLocus, fun h ↦ isRepresentable_opensSubfunctor_of_le h hF.isGreatest_schemeLocus.1⟩

/-- An algebraic space is a scheme if and only if its scheme locus is everything. -/
theorem schemeLocus_eq_top_iff (hF : IsAlgebraicSpace F) :
    schemeLocus F = ⊤ ↔ F.IsRepresentable := by
  refine ⟨fun h ↦ ?_, fun _ ↦ schemeLocus_eq_top⟩
  have := hF.isRepresentable_opensSubfunctor_iff.2 h.ge
  rw [opensSubfunctor_top] at this
  exact .mk' ((⊤ : Subfunctor F).toFunctor.reprW ≪≫ asIso (⊤ : Subfunctor F).ι)

/-- **An algebraic space covered by open subschemes is a scheme.** -/
theorem isRepresentable_of_iSup_eq_top (hF : IsAlgebraicSpace F) {ι : Sort*}
    {W : ι → Opens (pointSet F)}
    (hW : ∀ i, (Spaces.opensSubfunctor (W i)).toFunctor.IsRepresentable)
    (h : ⨆ i, W i = ⊤) : F.IsRepresentable :=
  hF.schemeLocus_eq_top_iff.1 <| top_le_iff.1 <|
    h ▸ iSup_le fun i ↦ le_schemeLocus (hW i)

end IsAlgebraicSpace

end TauCeti.AlgebraicGeometry.Spaces
