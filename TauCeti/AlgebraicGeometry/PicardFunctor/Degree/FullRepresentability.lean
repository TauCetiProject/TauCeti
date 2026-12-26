/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Decomposition
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Over
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.AlgebraicGeometry.PicardFunctor.Coproduct
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# The full Picard scheme of a curve

For a proper smooth family of curves over a locally Noetherian base whose degree components
are all representable, their disjoint union represents the full relative Picard fppf sheaf.
The pointwise degree gives the index of the image summand of any classifying map.

For smooth proper geometrically connected curves over a field, no rational point is needed.
The resulting scheme is smooth of relative dimension the genus. Its degree-zero locus is
the Jacobian, and composing with the Jacobian inclusion classifies the corresponding
degree-zero section as a section of the full Picard sheaf.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section General

variable {X S : Scheme.{u}} (f : X ⟶ S) [∀ d : ℤ, HasPicardComponent f d]

/-- The disjoint union of the represented degree components, over the original base. -/
abbrev picardComponentCoproduct : Over S := sigmaOver (fun d ↦ picardComponent f d)

/-- The inclusion of the degree-`d` component in the disjoint union. -/
abbrev picardComponentCoproductι (d : ℤ) : picardComponent f d ⟶ picardComponentCoproduct f :=
  sigmaOverι (fun n ↦ picardComponent f n) d

local notation "F" =>
  (ObjectProperty.FullSubcategory.obj (relativePicardFppfSheaf f) ⋙ forget AddCommGrpCat)
local notation "P" => picardComponentCoproduct f
local notation "C" => (fun d : ℤ ↦ picardComponent f d)
local notation "𝒰" => (fun d : ℤ ↦ Over.left (picardComponent f d))

private def componentSection (d : ℤ) : (F).obj (op (C d)) :=
  ((picardComponentRepresentableBy f d).homEquiv (𝟙 (C d))).val

private def componentCoproductMap : uliftYoneda.{u + 1}.obj P ⟶ F :=
  picardSectionSigmaOverMap f C (componentSection f)

private theorem componentCoproductMap_app_comp_ι {T : Over S} (d : ℤ) (g : T ⟶ C d) :
    (componentCoproductMap f).app (op T) ⟨g ≫ picardComponentCoproductι f d⟩ =
      ((picardComponentRepresentableBy f d).homEquiv g).val := by
  rw [componentCoproductMap, picardSectionSigmaOverMap_app_comp_sigmaOverι, componentSection]
  have h := congrArg Subtype.val
    ((picardComponentRepresentableBy f d).homEquiv_comp g (𝟙 (C d)))
  rw [Category.comp_id] at h
  exact h.symm

section PointwiseDegree

variable [QuasiCompact f] [QuasiSeparated f]

private theorem componentCoproductMap_degree {T : Over S} (g : T ⟶ P) (t : T.left) :
    relativePicardFppfSheafDegree f ((componentCoproductMap f).app (op T) ⟨g⟩) t =
      sigmaIndex 𝒰 (g.left t) := by
  rw [componentCoproductMap, picardSectionSigmaOverMap_app]
  apply relativePicardFppfSheafDegree_map_sigmaOver f C _ _ g t
  intro d
  rw [picardSectionSigmaOver_map_sigmaOverι]
  exact ((picardComponentRepresentableBy f d).homEquiv (𝟙 (C d))).property

private theorem componentCoproductMap_hom_ext {T : Over S} {g g' : T ⟶ P}
    (e : (componentCoproductMap f).app (op T) ⟨g⟩ =
      (componentCoproductMap f).app (op T) ⟨g'⟩) : g = g' := by
  refine sigmaOver_hom_ext C ?_ ?_
  · intro t
    let d := sigmaIndex 𝒰 (g.left t)
    have hdeg := congrArg (fun σ : (F).obj (op T) ↦ relativePicardFppfSheafDegree f σ t) e
    have hd : sigmaIndex 𝒰 (g'.left t) = d :=
      (componentCoproductMap_degree f g' t).symm.trans
        (hdeg.symm.trans (componentCoproductMap_degree f g t))
    have hm (x : (P).left) (h : sigmaIndex 𝒰 x = d) :
        x ∈ Set.range (sigmaOverι C d).left := by
      rw [sigmaOverι_left]
      exact (Set.ext_iff.mp (sigmaIndex_fiber 𝒰 d) x).mp h
    exact ⟨d, hm _ rfl, hm _ hd⟩
  · intro W j d a b ha hb
    have hn (v : T ⟶ P) : (componentCoproductMap f).app (op W) ⟨j ≫ v⟩ =
        (F).map j.op ((componentCoproductMap f).app (op T) ⟨v⟩) :=
      NatTrans.naturality_apply (componentCoproductMap f) j.op ⟨v⟩
    have h := (hn g).trans ((congrArg ((F).map j.op ·) e).trans (hn g').symm)
    rw [← ha, ← hb, componentCoproductMap_app_comp_ι, componentCoproductMap_app_comp_ι] at h
    exact (picardComponentRepresentableBy f d).homEquiv.injective (Subtype.ext h)

private theorem componentCoproductMap_injective (T : Over S) :
    Function.Injective ((componentCoproductMap f).app (op T)) := by
  intro g g' h
  exact congrArg ULift.up (componentCoproductMap_hom_ext f (g := g.down) (g' := g'.down) h)

end PointwiseDegree

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [IsLocallyNoetherian S]

private theorem componentCoproductMap_locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (componentCoproductMap f) := by
  apply isLocallySurjective_of_isLocallyConstant_relativePicardFppfSheafDegree f _
    (fun _ σ ↦ isLocallyConstant_relativePicardFppfSheafDegree f σ)
  intro d T σ hd
  let b := (picardComponentRepresentableBy f d).homEquiv.symm ⟨σ, hd⟩
  refine ⟨b ≫ picardComponentCoproductι f d, ?_⟩
  rw [componentCoproductMap_app_comp_ι, Equiv.apply_symm_apply]

/-- The disjoint union of the degree components represents the full relative Picard fppf sheaf
for a proper smooth family of curves over a locally Noetherian base, provided each degree
component is representable. -/
def picardComponentCoproductRepresentableBy : (F).RepresentableBy P :=
  GrothendieckTopology.representableByOfInjectiveOfIsLocallySurjective
    (isSheaf_forget_relativePicardFppfSheaf f) (componentCoproductMap f)
    (componentCoproductMap_injective f) (componentCoproductMap_locallySurjective f)

/-- A map through the degree-`d` summand classifies the section represented in that component. -/
theorem picardComponentCoproductRepresentableBy_homEquiv_comp_ι {T : Over S} (d : ℤ)
    (g : T ⟶ C d) :
    (picardComponentCoproductRepresentableBy f).homEquiv (g ≫ picardComponentCoproductι f d) =
      ((picardComponentRepresentableBy f d).homEquiv g).val := by
  rw [picardComponentCoproductRepresentableBy,
    GrothendieckTopology.representableByOfInjectiveOfIsLocallySurjective_homEquiv]
  exact componentCoproductMap_app_comp_ι f d g

/-- The classifying map sends each point to the summand indexed by the degree of its section. -/
theorem relativePicardFppfSheafDegree_picardComponentCoproductRepresentableBy_homEquiv
    {T : Over S} (g : T ⟶ P) (t : T.left) :
    relativePicardFppfSheafDegree f ((picardComponentCoproductRepresentableBy f).homEquiv g) t =
      sigmaIndex 𝒰 (g.left t) := by
  rw [picardComponentCoproductRepresentableBy,
    GrothendieckTopology.representableByOfInjectiveOfIsLocallySurjective_homEquiv]
  exact componentCoproductMap_degree f g t

/-- A represented section has degree `d` exactly when its classifying map factors through
the degree-`d` summand. -/
theorem picardComponentCoproductRepresentableBy_homEquiv_mem_iff
    {T : Over S} (g : T ⟶ P) (d : ℤ) :
    (picardComponentCoproductRepresentableBy f).homEquiv g ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op T) ↔
      ∃ b : T ⟶ C d, b ≫ picardComponentCoproductι f d = g := by
  constructor
  · intro hg
    apply exists_comp_sigmaOverι_of_range_subset C g d
    rintro _ ⟨t, rfl⟩
    have ht := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mp hg t
    rw [relativePicardFppfSheafDegree_picardComponentCoproductRepresentableBy_homEquiv] at ht
    rw [sigmaOverι_left]
    exact (Set.ext_iff.mp (sigmaIndex_fiber 𝒰 d) (g.left t)).mp ht
  · rintro ⟨b, rfl⟩
    rw [picardComponentCoproductRepresentableBy_homEquiv_comp_ι]
    exact ((picardComponentRepresentableBy f d).homEquiv b).property

/-- Identify the coproduct of degree components with the Picard scheme. -/
def picardComponentCoproductIso [HasPicardScheme f] : P ≅ picardScheme f :=
  picardSchemeIsoOfRepresentableBy f (picardComponentCoproductRepresentableBy f)

/-- The coproduct identification sends each coprojection to the corresponding inclusion into
the Picard scheme. -/
@[reassoc (attr := simp)]
theorem picardComponentCoproductι_comp_picardComponentCoproductIso_hom
    [HasPicardScheme f] (d : ℤ) :
    picardComponentCoproductι f d ≫ (picardComponentCoproductIso f).hom = picardComponentι f d := by
  apply (picardSchemeRepresentableBy f).homEquiv.injective
  rw [picardComponentCoproductIso,
    picardSchemeRepresentableBy_homEquiv_comp_isoOfRepresentableBy_hom]
  have h := picardSchemeRepresentableBy_homEquiv_comp_picardComponentι f d (𝟙 (C d))
  rw [Category.id_comp] at h
  rw [h, ← Category.id_comp (picardComponentCoproductι f d)]
  exact picardComponentCoproductRepresentableBy_homEquiv_comp_ι f d (𝟙 (C d))

end General

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- A smooth proper geometrically connected curve over a field has a Picard scheme, with no
assumption that the curve has a rational point. -/
instance (priority := low) hasPicardScheme_of_curve : HasPicardScheme f :=
  letI : ∀ d : ℤ, HasPicardComponent f d := hasPicardComponent_of_field f
  (picardComponentCoproductRepresentableBy f).isRepresentable

/-- The full Picard scheme of a smooth proper geometrically connected curve is smooth of
relative dimension the genus. -/
theorem smoothOfRelativeDimension_picardScheme_of_curve {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] :
    SmoothOfRelativeDimension (X.genus k) (picardScheme (X ↘ Spec (.of k))).hom := by
  let p := X ↘ Spec (.of k)
  let e := picardComponentCoproductIso p
  apply (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (X.genus k))
    e.hom.left _).mp
  rw [Over.w e.hom]
  rw [sigmaOver_hom]
  exact IsZariskiLocalAtSource.sigmaDesc (P := @SmoothOfRelativeDimension (X.genus k))
    fun d ↦ smoothOfRelativeDimension_picardComponent_of_field k X d

/-- The open and closed degree-zero locus of the full Picard scheme is the Jacobian. -/
def picardSchemeDegreeZeroLocusIsoJacobian :
    Over.mk ((picardSchemeDegreeLocus f (isLocallyConstant_picardSchemeDegree f) 0).ι ≫
      (picardScheme f).hom) ≅ (jacobian f).toOver :=
  picardSchemeDegreeLocusIso f (isLocallyConstant_picardSchemeDegree f) 0 ≪≫
    (eqToIso (jacobian_toOver f)).symm

/-- Under the identification with the Jacobian, the degree-zero locus inclusion is the
degree-zero component inclusion. -/
theorem picardSchemeDegreeZeroLocusIsoJacobian_hom_comp_picardComponentι :
    (picardSchemeDegreeZeroLocusIsoJacobian f).hom ≫
      eqToHom (jacobian_toOver f) ≫ picardComponentι f 0 =
        Over.homMk (picardSchemeDegreeLocus f (isLocallyConstant_picardSchemeDegree f) 0).ι := by
  rw [picardSchemeDegreeZeroLocusIsoJacobian, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    picardSchemeDegreeLocusIso_hom_comp_picardComponentι]

/-- On any test scheme, composition with the inclusion of the Jacobian classifies the image
of its degree-zero Picard section in the full Picard sheaf. -/
theorem picardSchemeRepresentableBy_homEquiv_comp_eqToHom_comp_picardComponentι
    {T : Over (Spec (.of k))}
    (g : T ⟶ (jacobian f).toOver) :
    (picardSchemeRepresentableBy f).homEquiv
        (g ≫ eqToHom (jacobian_toOver f) ≫ picardComponentι f 0) =
      (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        ((jacobianRepresentableBy f).homEquiv g) := by
  rw [← Category.assoc, picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    jacobianRepresentableBy_homEquiv,
    relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv]

end Curve

end

end TauCeti.AlgebraicGeometry
