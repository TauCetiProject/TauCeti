/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.UniversalFamily
public import TauCeti.AlgebraicGeometry.Quotient.RelationFamily.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Hilbert.Representability
import TauCeti.AlgebraicGeometry.Hilbert.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.AgreementLocus
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FiberProduct
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# Finite locally free equivalence relations and Hilbert schemes

The map from a scheme to its Hilbert scheme of points sends each point to its equivalence
class. Inside the Hilbert scheme we take the closed locus where this map sends the whole
universal family back to its parameter. Over that locus the universal family is the original
scheme, so the quotient projection is finite locally free of the degree of the relation.

The affine neighborhood hypothesis is the one used for representability of the Hilbert
functor of points. All comparisons take place over schemes, including nonreduced ones.

The classifying map and the recovery of the quotient from the universal family follow
S. L. Kleiman, *The Picard scheme*, Lemma 4.9 and its proof, pp. 30–31, adapted here
to finite locally free equivalence classes of constant degree.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.RelationFamily

universe u

noncomputable section

variable {S Z R : Scheme.{u}} {f : Z ⟶ S} {i : R ⟶ pullback f f} {d : ℕ}
  {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H)
  [IsFinite (i ≫ pullback.fst f f)] [Flat (i ≫ pullback.fst f f)]
  (hrank : ∀ z, (i ≫ pullback.fst f f).finrank z = d)

section

variable [IsClosedImmersion i]

private def classifier : Over.mk f ⟶ H :=
  e.homEquiv.symm ⟨i.ker, (mem_hilbertSubfunctor_obj_iff _ _).mpr
    ((Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_ker_iff i (pullback.fst f f)).mpr
      ⟨inferInstance, inferInstance, funext hrank⟩)⟩

private abbrev universalIdeal : (pullback H.hom f).IdealSheafData :=
  e.universalIdeal (hilbertSubfunctor f d).ι

private theorem exists_relationPullback :
    ∃ a : R ⟶ (universalIdeal e).subscheme,
      IsPullback a (i ≫ pullback.fst f f) e.hilbertUniversalProjection (classifier e hrank).left ∧
      a ≫ e.hilbertUniversalPoint = i ≫ pullback.snd f f := by
  let c := classifier e hrank
  let α := (hilbertSubfunctor f d).ι
  have hI : α.app (op (Over.mk f)) (e.homEquiv c) = i.ker := by
    simp only [α, Subfunctor.ι_app, TypeCat.ofHom_apply, c, classifier, Equiv.apply_symm_apply]
  have hfamily : ∃ a : (α.app (op (Over.mk f)) (e.homEquiv c)).subscheme ⟶
      (universalIdeal e).subscheme,
      IsPullback a ((α.app (op (Over.mk f)) (e.homEquiv c)).subschemeι ≫ pullback.fst f f)
        e.hilbertUniversalProjection c.left ∧
      a ≫ e.hilbertUniversalPoint =
        (α.app (op (Over.mk f)) (e.homEquiv c)).subschemeι ≫ pullback.snd f f := by
    refine ⟨e.universalIdealFamilyMap α c, ?_, ?_⟩
    · rw [e.hilbertUniversalProjection_def]
      exact e.isPullback_universalIdealFamilyMap α c
    · have ha := e.universalIdealFamilyMap_subschemeι_assoc α c (pullback.snd H.hom f)
      rw [e.hilbertUniversalPoint_def]
      simpa only [Over.pullback_map_left, pullback.lift_snd, Over.mk_hom] using ha
  rw [hI] at hfamily
  obtain ⟨a, hp, ha⟩ := hfamily
  refine ⟨i.toImage ≫ a, ?_, ?_⟩
  · have hleft : IsPullback i.toImage (i ≫ pullback.fst f f)
        (i.imageι ≫ pullback.fst f f) (𝟙 Z) :=
      IsPullback.of_horiz_isIso ⟨by simp [← Category.assoc]⟩
    simpa only [Category.id_comp, Functor.RepresentableBy.hilbertUniversalProjection_def] using
      hleft.paste_horiz hp
  · rw [Category.assoc, ha, Scheme.Hom.toImage_imageι_assoc]

private theorem isKernelPair_classifier
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f)) :
    IsKernelPair (classifier e hrank).left (i ≫ pullback.fst f f) (i ≫ pullback.snd f f) := by
  have h : relationFamily i.ker =
      yoneda.map (classifier e hrank) ≫ e.toIso.hom ≫ (hilbertSubfunctor f d).ι := by
    apply yonedaEquiv.injective
    have hI : yonedaEquiv (relationFamily i.ker) = i.ker := by
      simp only [yonedaEquiv_apply, relationFamily_app, CategoryTheory.Functor.map_id,
        Over.id_left, Scheme.IdealSheafData.comap_id]
    simp only [hI, ← Category.assoc, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    -- The component of the representing isomorphism applies the representing equivalence.
    change i.ker = (e.homEquiv (classifier e hrank)).val
    simp [classifier]
  have hp := isKernelPair_relationFamily hrel
  rw [h] at hp
  have hover : IsKernelPair (classifier e hrank) (fst i) (snd i) :=
    IsPullback.of_map_of_faithful yoneda hp.cancel_right_of_mono
  simpa only [Over.forget_map, fst_left, snd_left] using hover.map (Over.forget S)

private theorem exists_isPullback_of_agreement
    {Q : Scheme.{u}} {j : Q ⟶ H.left} [Mono j] {q : Z ⟶ Q} (hq : q ≫ j =
      (classifier e hrank).left) (b : Z ⟶ (universalIdeal e).subscheme)
    (hb : b ≫ e.hilbertUniversalProjection = (classifier e hrank).left)
    (hx : b ≫ e.hilbertUniversalPoint = 𝟙 Z)
    (hagree : pullback.fst e.hilbertUniversalProjection j ≫ e.hilbertUniversalPoint ≫
      (classifier e hrank).left = pullback.snd e.hilbertUniversalProjection j ≫ j) :
    IsPullback b q e.hilbertUniversalProjection j := by
  let p := pullback.snd e.hilbertUniversalProjection j
  let v := pullback.fst e.hilbertUniversalProjection j
  let m := v ≫ e.hilbertUniversalPoint
  let g := pullback.lift b q (hb.trans hq.symm)
  have hgv : g ≫ v = b := pullback.lift_fst _ _ _
  have hgp : g ≫ p = q := pullback.lift_snd _ _ _
  have hmb : m ≫ b = v := by
    apply (cancel_mono (universalIdeal e).subschemeι).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc, ← Functor.RepresentableBy.hilbertUniversalProjection_def,
        hb, m, v] using hagree.trans pullback.condition.symm
    -- The second projection of the reflexivity section is the identity on `Z`.
    · simp only [Category.assoc, ← Functor.RepresentableBy.hilbertUniversalPoint_def]
      rw [hx, Category.comp_id]
  let eq : Z ≅ pullback e.hilbertUniversalProjection j :=
    ⟨g, m, by simp only [m, reassoc_of% hgv, hx], by
      apply (cancel_mono v).mp
      rw [Category.assoc, hgv, hmb, Category.id_comp]⟩
  exact IsPullback.of_iso_pullback ⟨hb.trans hq.symm⟩ eq hgv hgp

private theorem exists_locus
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f)) :
    ∃ (Q : Scheme.{u}) (q : Z ⟶ Q) (j : Q ⟶ H.left), IsClosedImmersion j ∧
      q ≫ j = (classifier e hrank).left ∧
      ∃ b, IsPullback b q e.hilbertUniversalProjection j ∧ b ≫ e.hilbertUniversalPoint = 𝟙 Z := by
  obtain ⟨a, ha, haX⟩ := exists_relationPullback e hrank
  let π := e.hilbertUniversalProjection
  let c := (classifier e hrank).left
  let x := e.hilbertUniversalPoint
  let J := Scheme.IdealSheafData.agreementLocus π (x ≫ c) π
  have hS : (x ≫ c) ≫ H.hom = π ≫ H.hom := by
    have hc : c ≫ H.hom = f := Over.w (classifier e hrank)
    rw [Category.assoc, hc]
    exact e.hilbertUniversalPoint_comp
  have hsep := Hilbert.isSeparated_of_representableBy_hilbertFunctor f d e
  have hJ : J ≤ c.ker := (Scheme.IdealSheafData.agreementLocus_le_ker_iff_of_isPullback
    hS ha).mpr (by
      rw [← Category.assoc, haX, ha.w]
      exact (isKernelPair_classifier e hrank hrel).w.symm)
  let j := J.subschemeι
  let q := IsClosedImmersion.lift j c (by rwa [Scheme.IdealSheafData.ker_subschemeι])
  have hq : q ≫ j = c := IsClosedImmersion.lift_fac _ _ _
  let b := hrel.refl ≫ a
  have hb : b ≫ π = c := by
    -- The first projection of the relation's reflexivity section is the identity.
    change (hrel.refl ≫ a) ≫ e.hilbertUniversalProjection = c
    rw [Category.assoc, ha.w, ← Category.assoc hrel.refl (i ≫ pullback.fst f f),
      hrel.reflexivity₁, Category.id_comp]
  have hx : b ≫ x = 𝟙 Z := by
    simp only [b, Category.assoc, x, haX, hrel.reflexivity₂]
  refine ⟨J.subscheme, q, j, inferInstance, hq, b,
    exists_isPullback_of_agreement e hrank hq b hb hx ?_, hx⟩
  have hagree := (Scheme.IdealSheafData.agreementLocus_le_ker_iff_of_isPullback hS
    (IsPullback.of_hasPullback π j)).mp (J.ker_subschemeι.ge)
  simpa only [Category.assoc, pullback.condition] using hagree

include e hrank in
/-- A closed equivalence relation with finite locally free first projection of positive constant
degree has an effective finite locally free quotient when the degree Hilbert functor is
representable. The quotient is a closed subscheme of the Hilbert scheme. Pulling back the
universal family to this subscheme recovers the quotient projection. -/
theorem _root_.CategoryTheory.Functor.RepresentableBy.exists_quotient_of_hilbertFunctor
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f)) (hd : 0 < d) :
    ∃ (Q : Scheme.{u}) (q : Z ⟶ Q) (j : Q ⟶ H.left), IsClosedImmersion j ∧
      q ≫ j ≫ H.hom = f ∧ IsFinite q ∧ Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      (∀ y, q.finrank y = d) ∧
      (∃ b, IsPullback b q e.hilbertUniversalProjection j ∧ b ≫ e.hilbertUniversalPoint = 𝟙 Z) ∧
      ∃ k : IsKernelPair q (i ≫ pullback.fst f f) (i ≫ pullback.snd f f),
        Nonempty (IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map q)
          (by simp only [← Functor.map_comp, k.w]) : Cofork
          (Scheme.fppfTopology.yoneda.map (i ≫ pullback.fst f f))
          (Scheme.fppfTopology.yoneda.map (i ≫ pullback.snd f f)))) := by
  obtain ⟨Q, q, j, hj, hq, b, hp, hb⟩ := exists_locus e hrank hrel
  have hf : IsFinite q := MorphismProperty.of_isPullback hp inferInstance
  have hflat : Flat q := MorphismProperty.of_isPullback hp inferInstance
  have hfp : LocallyOfFinitePresentation q := MorphismProperty.of_isPullback hp inferInstance
  have hdegree (y : Q) : q.finrank y = d :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hp y).trans (e.finrank_hilbertUniversalProjection _)
  have hsurj : Surjective q := q.one_le_finrank_iff_surjective.mp fun y ↦ by rwa [hdegree]
  have hk := isKernelPair_classifier e hrank hrel
  rw [← hq] at hk
  have k := hk.cancel_right_of_mono
  refine ⟨Q, q, j, hj, ?_, hf, hflat, hfp, hsurj, hdegree, ⟨b, hp, hb⟩, k, ⟨?_⟩⟩
  · rw [← Category.assoc, hq]
    exact Over.w (classifier e hrank)
  · exact IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology k
      (Precoverage.generate_mem_toGrothendieck q.singleton_mem_fppfPrecoverage)

end

include hrank in
/-- The effective finite locally free quotient exists if every set of at most `d` points of a
fibre of the separated source lies in an affine open. Its projection has rank `d`, and the
quotient embeds as a closed subscheme of the degree-`d` Hilbert scheme so that its projection
is the restriction of the universal family. -/
theorem exists_quotient_of_forall_subset_affineOpens [IsSeparated f]
    (hrel : IsEquivalenceRelation (i ≫ pullback.fst f f) (i ≫ pullback.snd f f)) (hd : 0 < d)
    (neighborhoods : ∀ (s : S) (A : Set Z), A.Finite → A ⊆ f ⁻¹' {s} → A.ncard ≤ d →
      ∃ U : Z.affineOpens, A ⊆ U.val) :
    ∃ (H : Over S) (Q : Scheme.{u}) (q : Z ⟶ Q) (j : Q ⟶ H.left),
      ∃ e : (hilbertFunctor f d).RepresentableBy H,
      IsClosedImmersion j ∧ q ≫ j ≫ H.hom = f ∧ IsFinite q ∧ Flat q ∧
      LocallyOfFinitePresentation q ∧ Surjective q ∧ (∀ y, q.finrank y = d) ∧
      (∃ b, IsPullback b q e.hilbertUniversalProjection j ∧ b ≫ e.hilbertUniversalPoint = 𝟙 Z) ∧
      ∃ k : IsKernelPair q (i ≫ pullback.fst f f) (i ≫ pullback.snd f f),
        Nonempty (IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map q)
          (by simp only [← Functor.map_comp, k.w]) : Cofork
          (Scheme.fppfTopology.yoneda.map (i ≫ pullback.fst f f))
          (Scheme.fppfTopology.yoneda.map (i ≫ pullback.snd f f)))) := by
  obtain ⟨H, ⟨e⟩⟩ := (Hilbert.isRepresentable_hilbertFunctor_of_forall_subset_affineOpens f d
    neighborhoods).has_representation
  have := AlgebraicGeometry.isClosedImmersion_of_isProper_fst (i := i)
  obtain ⟨Q, q, j, h⟩ := e.exists_quotient_of_hilbertFunctor hrank hrel hd
  exact ⟨H, Q, q, j, e, h⟩

end

end TauCeti.AlgebraicGeometry.RelationFamily
