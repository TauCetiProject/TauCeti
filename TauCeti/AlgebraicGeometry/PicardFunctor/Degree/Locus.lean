/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint

/-!
# Degree loci of the Picard scheme

The pointwise degree of the universal relative Picard section determines the degree loci.
When this function is locally constant, the locus of degree `d` is open and closed and
represents the degree-`d` subfunctor of the Picard sheaf.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) [HasPicardScheme f]

/-- The degree of the relative Picard section represented by the identity morphism. -/
def picardSchemeDegree (p : (picardScheme f).left) : ℤ :=
  relativePicardFppfSheafDegree f ((picardSchemeRepresentableBy f).homEquiv (𝟙 _)) p

/-- The degree function of the Picard scheme is the degree of its universal section. -/
theorem picardSchemeDegree_eq :
    picardSchemeDegree f =
      relativePicardFppfSheafDegree f ((picardSchemeRepresentableBy f).homEquiv (𝟙 _)) :=
  (rfl)

/-- The section classified by a morphism to the Picard scheme has degree given by the
pullback of the degree function on the Picard scheme. -/
@[simp]
theorem relativePicardFppfSheafDegree_homEquiv [QuasiCompact f] [QuasiSeparated f]
    {T : Over S} (g : T ⟶ picardScheme f)
    (t : T.left) :
    dsimp% only [Functor.comp_obj]
      (relativePicardFppfSheafDegree f ((picardSchemeRepresentableBy f).homEquiv g) t) =
      picardSchemeDegree f (g.left t) := by
  have h := (picardSchemeRepresentableBy f).homEquiv_comp g (𝟙 _)
  rw [Category.comp_id] at h
  exact (congrArg (relativePicardFppfSheafDegree f · t) h).trans
    (relativePicardFppfSheafDegree_map f g.op _ _)

variable (h : IsLocallyConstant (picardSchemeDegree f)) (d : ℤ)

/-- The open locus where the universal Picard class has degree `d`. -/
def picardSchemeDegreeLocus : (picardScheme f).left.Opens :=
  ⟨{p | picardSchemeDegree f p = d}, h.isOpen_fiber d⟩

/-- The degree locus contains exactly the points of its specified degree. -/
@[simp]
theorem mem_picardSchemeDegreeLocus (p : (picardScheme f).left) :
    p ∈ picardSchemeDegreeLocus f h d ↔ picardSchemeDegree f p = d :=
  Iff.rfl

/-- The degree locus is closed as well as open. -/
theorem isClopen_picardSchemeDegreeLocus :
    IsClopen (picardSchemeDegreeLocus f h d : Set (picardScheme f).left) :=
  h.isClopen_fiber d

private abbrev locusOver : Over S :=
  Over.mk ((picardSchemeDegreeLocus f h d).ι ≫ (picardScheme f).hom)

private abbrev locusι : locusOver f h d ⟶ picardScheme f :=
  Over.homMk (picardSchemeDegreeLocus f h d).ι

private theorem mem_degreeSubfunctor_homEquiv_iff [QuasiCompact f] [QuasiSeparated f]
    {T : Over S} (g : T ⟶ picardScheme f) :
    (picardSchemeRepresentableBy f).homEquiv g ∈
      (relativePicardDegreeFppfSubfunctor f d).obj (op T) ↔
        Set.range g.left ⊆ {p | picardSchemeDegree f p = d} := by
  rw [mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq, Set.range_subset_iff]
  exact forall_congr' fun t ↦ by
    rw [relativePicardFppfSheafDegree_homEquiv, Set.mem_ofPred_eq]

variable [QuasiCompact f] [QuasiSeparated f]

private def liftToLocus {T : Over S} (s : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj
    (op T)) : T ⟶ locusOver f h d := by
  let g := (picardSchemeRepresentableBy f).homEquiv.symm s.val
  have hg : Set.range g.left ⊆ Set.range (picardSchemeDegreeLocus f h d).ι := by
    rw [(picardSchemeDegreeLocus f h d).range_ι]
    exact (mem_degreeSubfunctor_homEquiv_iff f d g).mp
      (by simpa only [g, Equiv.apply_symm_apply] using s.property)
  exact Over.homMk (IsOpenImmersion.lift (picardSchemeDegreeLocus f h d).ι g.left hg) (by
    -- The open subscheme is over the base by composing its inclusion with the structure map.
    change _ ≫ (picardSchemeDegreeLocus f h d).ι ≫ (picardScheme f).hom = _
    rw [IsOpenImmersion.lift_fac_assoc, Over.w])

private theorem liftToLocus_comp {T : Over S}
    (s : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op T)) :
    liftToLocus f h d s ≫ locusι f h d =
      (picardSchemeRepresentableBy f).homEquiv.symm s.val := by
  ext1
  exact IsOpenImmersion.lift_fac (picardSchemeDegreeLocus f h d).ι _ _

private def locusSection {T : Over S} (g : T ⟶ locusOver f h d) :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op T) :=
  ⟨(picardSchemeRepresentableBy f).homEquiv (g ≫ locusι f h d),
    (mem_degreeSubfunctor_homEquiv_iff f d _).2 (by
      have hrange :
          Set.range (picardSchemeDegreeLocus f h d).ι = {p | picardSchemeDegree f p = d} :=
        (picardSchemeDegreeLocus f h d).range_ι
      rw [← hrange]
      rintro _ ⟨t, rfl⟩
      exact ⟨g.left t, rfl⟩)⟩

private theorem locusSection_val {T : Over S} (g : T ⟶ locusOver f h d) :
    (locusSection f h d g).val = (picardSchemeRepresentableBy f).homEquiv (g ≫ locusι f h d) :=
  rfl

omit [QuasiCompact f] [QuasiSeparated f] in
private theorem cancel_locusι {T : Over S} {g g' : T ⟶ locusOver f h d}
    (heq : g ≫ locusι f h d = g' ≫ locusι f h d) : g = g' := by
  ext1
  exact (cancel_mono (picardSchemeDegreeLocus f h d).ι).1 (congrArg CommaMorphism.left heq)

/-- The open degree locus represents the degree-`d` subfunctor. -/
def picardSchemeDegreeLocusRepresentableBy :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy
      (Over.mk ((picardSchemeDegreeLocus f h d).ι ≫ (picardScheme f).hom)) where
  homEquiv :=
    { toFun := locusSection f h d
      invFun := liftToLocus f h d
      left_inv := fun g ↦ cancel_locusι f h d (by
        rw [liftToLocus_comp]
        exact (picardSchemeRepresentableBy f).homEquiv.symm_apply_apply (g ≫ locusι f h d))
      right_inv := fun s ↦ Subtype.ext (by
        exact congrArg (picardSchemeRepresentableBy f).homEquiv (liftToLocus_comp f h d s) |>.trans
          ((picardSchemeRepresentableBy f).homEquiv.apply_symm_apply s.val)) }
  homEquiv_comp g g' := by
    apply Subtype.ext
    -- On the underlying Picard sections, naturality is computed by composing with the inclusion.
    change (picardSchemeRepresentableBy f).homEquiv ((g ≫ g') ≫ locusι f h d) = _
    rw [Category.assoc]
    exact (picardSchemeRepresentableBy f).homEquiv_comp g (g' ≫ locusι f h d)

/-- The representation by the open degree locus is compatible with its inclusion in the
Picard scheme. -/
theorem picardSchemeDegreeLocusRepresentableBy_homEquiv_val
    {T : Over S} (g : T ⟶ Over.mk ((picardSchemeDegreeLocus f h d).ι ≫ (picardScheme f).hom)) :
    ((picardSchemeDegreeLocusRepresentableBy f h d).homEquiv g).val =
      (picardSchemeRepresentableBy f).homEquiv
        (g ≫ Over.homMk (picardSchemeDegreeLocus f h d).ι) :=
  locusSection_val f h d g

/-- A locally constant degree on the Picard scheme gives representability of every degree
component. -/
theorem hasPicardComponent_of_isLocallyConstant (h : IsLocallyConstant (picardSchemeDegree f)) :
    HasPicardComponent f d :=
  (picardSchemeDegreeLocusRepresentableBy f h d).isRepresentable

/-- The degree component is canonically isomorphic to its open locus on the Picard scheme. -/
def picardSchemeDegreeLocusIso [HasPicardComponent f d] :
    Over.mk ((picardSchemeDegreeLocus f h d).ι ≫ (picardScheme f).hom) ≅ picardComponent f d :=
  (picardSchemeDegreeLocusRepresentableBy f h d).uniqueUpToIso (picardComponentRepresentableBy f d)

/-- The representing isomorphism identifies the degree locus inclusion with the inclusion of
the degree component. -/
theorem picardSchemeDegreeLocusIso_hom_comp_picardComponentι [HasPicardComponent f d] :
    (picardSchemeDegreeLocusIso f h d).hom ≫ picardComponentι f d =
      Over.homMk (picardSchemeDegreeLocus f h d).ι := by
  let r := picardSchemeDegreeLocusRepresentableBy f h d
  let e := picardSchemeDegreeLocusIso f h d
  let c := picardComponentRepresentableBy f d
  have hc : c.homEquiv e.hom = r.homEquiv (𝟙 _) := by
    -- The uniqueness isomorphism classifies the section represented by the identity.
    change c.homEquiv (c.homEquiv.symm (r.homEquiv (𝟙 _))) = _
    exact c.homEquiv.apply_symm_apply _
  apply (picardSchemeRepresentableBy f).homEquiv.injective
  rw [picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  exact (congrArg Subtype.val hc).trans (by
    rw [picardSchemeDegreeLocusRepresentableBy_homEquiv_val, Category.id_comp])

omit [QuasiCompact f] [QuasiSeparated f] in
/-- The degree loci of a represented Picard sheaf are pairwise disjoint. -/
theorem pairwise_disjoint_picardSchemeDegreeLocus :
    Pairwise (fun a b : ℤ ↦ Disjoint
      (picardSchemeDegreeLocus f h a : Set (picardScheme f).left)
      (picardSchemeDegreeLocus f h b : Set (picardScheme f).left)) := by
  intro a b hab
  exact Disjoint.preimage _ (Set.disjoint_singleton.2 hab)

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Every point of the Picard scheme belongs to its degree locus. -/
theorem iUnion_picardSchemeDegreeLocus :
    ⋃ d : ℤ, (picardSchemeDegreeLocus f h d : Set (picardScheme f).left) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
  exact Set.mem_iUnion.mpr ⟨picardSchemeDegree f p, rfl⟩

end

end TauCeti.AlgebraicGeometry
