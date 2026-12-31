/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.ClosedSubfunctor
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Sheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Sheaf

/-!
# Closed immersions into ind-schemes

Let `F` be an ind-scheme over `R`, that is, an fpqc sheaf which is a filtered colimit of functors of
points of quasi-compact schemes along closed immersions. The terms of the presentation are closed in
`F`, and every quasi-compact scheme over `F` lands in one of them. Hence statements about closed
immersions of schemes extend to ind-schemes: a monomorphism from a proper scheme to an ind-scheme
presented by separated schemes is a closed immersion, and a closed subfunctor of an ind-scheme is an
ind-scheme, presented by closed subschemes of the terms.

## Main results

* `TauCeti.FunctorOfPoints.IsClosedImmersion.ι_app_of_isColimit`: the terms of a filtered colimit
  along closed immersions are closed.
* `CategoryTheory.Functor.IsIndSchemeOf.exists_map_comp_eq`: a quasi-compact scheme over an
  ind-scheme lands in a term of the presentation.
* `CategoryTheory.Functor.IsIndSchemeOf.isClosedImmersion_of_mono`: monomorphisms from proper
  schemes are closed immersions.
* `CategoryTheory.Functor.IsIndSchemeOf.of_isClosedImmersion`: closed subfunctors of ind-schemes are
  ind-schemes.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §0.3.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.CommAlgCat

universe u w w' v

variable {R : Type u} [CommRing R]

namespace TauCeti.FunctorOfPoints

/-- **The terms of a filtered colimit along closed immersions are closed.** Let `F` be a filtered
colimit of presheaves on the affine site whose transition maps are closed immersions. Then the maps
to `F` from the terms of the diagram are closed immersions. -/
theorem IsClosedImmersion.ι_app_of_isColimit {I : Type w'} [Category.{v} I] [IsFiltered I]
    [HasColimitsOfShape I (Type w)] {D : I ⥤ (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w}
    (hD : ∀ ⦃i j : I⦄ (f : i ⟶ j), IsClosedImmersion (D.map f)) {c : Cocone D} (hc : IsColimit c)
    (i : I) : IsClosedImmersion (c.ι.app i) := by
  have hc' (A) := isColimitOfPreserves ((evaluation (CommAlgCat.{u} R)ᵒᵖᵒᵖ (Type w)).obj A) hc
  have hw {j k : I} (g : j ⟶ k) (A) (z : (D.obj j).obj A) :
      (c.ι.app k).app A ((D.map g).app A z) = (c.ι.app j).app A z := by
    rw [← NatTrans.comp_app_apply, c.w]
  have hinj (j : I) (A) : Function.Injective ((c.ι.app j).app A) := fun x y hxy ↦ by
    obtain ⟨k, f, h⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hc' A) x y).1 hxy
    exact (hD f).injective A h
  refine ⟨hinj i, (isClosedSubfunctor_iff _).2 fun A x ↦ ?_⟩
  -- The point `x` comes from a term `D j` with `i ⟶ j`, where `D i` is closed.
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit (hc' (op (op A))) x
  obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs i j
  let z := (D.map g).app _ y
  have hz : (c.ι.app k).app _ z = x := (hw g _ y).trans hy
  obtain ⟨J, hJ⟩ := (isClosedSubfunctor_iff _).1 (hD f).isClosedSubfunctor_range A z
  refine ⟨J, fun B φ ↦ Iff.trans ?_ (hJ B φ)⟩
  rw [← hz, ← NatTrans.naturality_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, hinj k _ ((hw f _ a).trans ha)⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, hw]⟩⟩

end TauCeti.FunctorOfPoints

namespace CategoryTheory.Functor.IsIndSchemeOf

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
  {P : ObjectProperty (Over (Spec (CommRingCat.of R)))}

/-- **A quasi-compact scheme over an ind-scheme lands in a term of the presentation.** Let `F` be
an ind-scheme presented by schemes with the property `P`, and `X` a quasi-compact scheme over
`Spec R`. Every morphism from the points functor of `X` to `F` factors through a closed immersion
into `F` of the points functor of a scheme with the property `P`. -/
theorem exists_map_comp_eq (h : F.IsIndSchemeOf P) {X : Over (Spec (CommRingCat.of R))}
    [CompactSpace X.left] (p : (pointsFunctor R).obj X ⟶ F) :
    ∃ (Y : Over (Spec (CommRingCat.of R))) (f : X ⟶ Y) (q : (pointsFunctor R).obj Y ⟶ F),
      P Y ∧ TauCeti.FunctorOfPoints.IsClosedImmersion q ∧ (pointsFunctor R).map f ≫ q = p := by
  obtain ⟨I, _, _, Y, α, -, hP, hY, ⟨hα⟩⟩ := h.exists_isColimit
  have hcl (i : I) : TauCeti.FunctorOfPoints.IsClosedImmersion (α.app i) :=
    .ι_app_of_isColimit (fun i j f ↦ have := hY f; isClosedImmersion_pointsFunctor_map _) hα i
  -- The preimages in `X` of the terms of the presentation are closed and exhaust `X`.
  let G (i : I) : Subfunctor ((pointsFunctor R).obj X) := (Subfunctor.range (α.app i)).preimage p
  obtain ⟨i, hi⟩ := exists_eq_top_of_iSup_eq_top (G := G)
    (fun i ↦ ((hcl i).isClosedSubfunctor_range.preimage p).isSheaf
      ((isSheaf_iff_isSheaf_of_type _ _).1 X.isSheaf_pointsFunctor_obj_zariskiTopology)) (by
      refine top_le_iff.1 fun A x _ ↦ ?_
      obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj A) hα) (p.app A x)
      rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨i, y, hy⟩)
  have := (hcl i).mono
  have hr : Subfunctor.range p ≤ Subfunctor.range (α.app i) := by
    rintro A _ ⟨x, rfl⟩
    exact (hi ▸ Set.mem_univ x : x ∈ (G i).obj A)
  exact ⟨Y.obj i, (fullyFaithfulPointsFunctor R).preimage
    (Subfunctor.lift p hr ≫ (Subfunctor.isoOfRangeEq (α.app i) rfl).inv), α.app i, hP i, hcl i,
    by simp⟩

/-- **Proper schemes in ind-schemes are closed.** Let `F` be an ind-scheme over `R` presented by
separated schemes, and `X` a proper scheme over `R`. Every monomorphism from the points functor of
`X` to `F` is a closed immersion. -/
theorem isClosedImmersion_of_mono (h : F.IsIndSchemeOf P) (hP : ∀ Y, P Y → IsSeparated Y.hom)
    {X : Over (Spec (CommRingCat.of R))} [IsProper X.hom] (p : (pointsFunctor R).obj X ⟶ F)
    [Mono p] : TauCeti.FunctorOfPoints.IsClosedImmersion p := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨Y, f, q, hY, hq, rfl⟩ := h.exists_map_comp_eq p
  have := hP Y hY
  have := mono_of_mono ((pointsFunctor R).map f) q
  have : Mono f := (pointsFunctor R).mono_of_mono_map this
  have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : IsClosedImmersion f.left :=
    (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨.of_comp _ Y.hom, inferInstance⟩
  exact (isClosedImmersion_pointsFunctor_map f).comp hq

/-- **Closed subfunctors of ind-schemes are ind-schemes.** Let `F` be an ind-scheme over `R`
presented by schemes with a property `P` which passes to closed subschemes. A presheaf `G` with a
closed immersion into `F` is then an ind-scheme presented by schemes with the property `P`. -/
theorem of_isClosedImmersion (h : F.IsIndSchemeOf P)
    (hP : ∀ ⦃Y Z : Over (Spec (CommRingCat.of R))⦄ (f : Y ⟶ Z) [IsClosedImmersion f.left],
      P Z → P Y) {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {p : G ⟶ F}
    (hp : TauCeti.FunctorOfPoints.IsClosedImmersion p) : G.IsIndSchemeOf P := by
  obtain ⟨I, _, _, X, α, hX, hPX, hXcl, ⟨hα⟩⟩ := h.exists_isColimit
  -- The pullback of `G` to the term `X i` is a closed subscheme `Z i`.
  choose Z ι y hι hpb using fun i ↦ hp.exists_isPullback_pointsFunctor_map (α.app i)
  have hι' (i : I) : Mono (ι i) := Over.mono_of_mono_left _
  have hsq {i j : I} (f : i ⟶ j) :
      y i ≫ p = (pointsFunctor R).map (ι i ≫ X.map f) ≫ α.app j := by
    rw [(hpb i).w, Functor.map_comp, Category.assoc]
    exact congrArg _ ((α.naturality f).trans (Category.comp_id _)).symm
  let t {i j : I} (f : i ⟶ j) : Z i ⟶ Z j :=
    (fullyFaithfulPointsFunctor R).preimage ((hpb j).lift _ _ (hsq f))
  have ht {i j : I} (f : i ⟶ j) : t f ≫ ι j = ι i ≫ X.map f :=
    (pointsFunctor R).map_injective <| by
      rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, IsPullback.lift_snd]
  let D : I ⥤ Over (Spec (CommRingCat.of R)) :=
    { obj := Z
      map := t
      map_id i := by rw [← cancel_mono (ι i), ht]; simp
      map_comp {i j k} f g := by
        rw [← cancel_mono (ι k), Category.assoc, ht, ht, reassoc_of% ht, X.map_comp] }
  let β : D ⋙ pointsFunctor R ⟶ (const I).obj G :=
    { app := y
      naturality i j f := by
        exact (congrArg (· ≫ y j) (Functor.FullyFaithful.map_preimage _ _)).trans
          (((hpb j).lift_fst _ _ _).trans (Category.comp_id _).symm) }
  refine .of_isColimit (c := Cocone.mk G β) ?_
    (fun i ↦ QuasiCompact.compactSpace_of_compactSpace (ι i).left)
    (fun i ↦ hP (ι i) (hPX i)) fun i j f ↦ ?_
  · refine evaluationJointlyReflectsColimits _ fun A ↦
      Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun i a b hab ↦ ⟨i, 𝟙 _, congrArg _ ?_⟩
    · obtain ⟨i, z, hz⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj A) hα) (p.app A x)
      obtain ⟨a, ha, -⟩ := Types.exists_of_isPullback ((hpb i).map ((evaluation _ _).obj A)) x z
        hz.symm
      exact ⟨i, a, ha.symm⟩
    · have hα' := (TauCeti.FunctorOfPoints.IsClosedImmersion.ι_app_of_isColimit
        (fun i j f ↦ have := hXcl f; isClosedImmersion_pointsFunctor_map _) hα i).mono
      have : Mono (y i) :=
        MorphismProperty.of_isPullback (P := .monomorphisms _) (hpb i).flip hα'
      exact injective_of_mono ((y i).app A) hab
  · have : IsClosedImmersion ((t f).left ≫ (ι j).left) := by
      rw [← Over.comp_left, ht, Over.comp_left]
      have := hXcl f
      infer_instance
    exact .of_comp_isClosedImmersion (t f).left (ι j).left

end CategoryTheory.Functor.IsIndSchemeOf
