/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Descent
public import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Fpqc descent of degree-zero Picard classes over a field

A smooth proper geometrically connected curve acquires a section over a
finite separable extension. The pointed fpqc sheaf condition and fppf
descent along that extension give the fpqc sheaf condition over the
ground field.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

private theorem isSheafFor_fpqc_of_overMap {S S' : Scheme.{u}}
    (g : S' ⟶ S) {F : (Over S)ᵒᵖ ⥤ Type v}
    (hF : Presieve.IsSheaf (Scheme.fpqcTopology.over S') ((Over.map g).op ⋙ F))
    {T : Over S} (R : Sieve T) (hR : R ∈ Scheme.fpqcTopology.over S T)
    (lift : T.left ⟶ S') (w : lift ≫ g = T.hom) :
    Presieve.IsSheafFor F R.arrows := by
  let e : (Over.map g).obj (Over.mk lift) ≅ T :=
    Over.isoMk (Iso.refl _) (by simpa using w.symm)
  let R' : Sieve (Over.mk lift) :=
    (Sieve.overEquiv (Over.mk lift)).symm (Sieve.overEquiv T R)
  have hR' := Scheme.fpqcTopology.overEquiv_symm_mem_over (Over.mk lift) _
    ((GrothendieckTopology.mem_over_iff Scheme.fpqcTopology R).mp hR)
  have h := (Presieve.isSheafFor_over_map_op_comp_iff g F R' e).mp (hF R' hR')
  have he : Sieve.pullback e.inv (Sieve.functorPushforward (Over.map g) R') = R := by
    apply (Sieve.overEquiv T).injective
    rw [Sieve.overEquiv_pullback]
    dsimp only [R']
    rw [Sieve.functorPushforward_over_map, OrderIso.apply_symm_apply]
    -- The inverse of the comparison is the identity on the underlying scheme.
    change Sieve.pullback (𝟙 T.left) (Sieve.overEquiv T R) = _
    exact Sieve.pullback_id
  rwa [he] at h

private theorem isSheaf_fpqc_of_fppf_of_overMap {S S' : Scheme.{u}} (g : S' ⟶ S)
    [Flat g] [Surjective g] [LocallyOfFinitePresentation g]
    (F : Sheaf (Scheme.fppfTopology.over S) (Type v))
    (hF : Presieve.IsSheaf (Scheme.fpqcTopology.over S') ((Over.map g).op ⋙ F.obj)) :
    Presieve.IsSheaf (Scheme.fpqcTopology.over S) F.obj := by
  intro T R hR
  let π := (Over.mapPullbackAdj g).counit.app T
  have hπ := g.generate_singleton_counit_mem_fppfTopology_over T
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp F.property
  refine Presieve.isSheafFor_trans F.obj _ R (h _ hπ)
    (fun _ a _ ↦ (h _ ((Scheme.fppfTopology.over S).pullback_stable a hπ)).isSeparatedFor) ?_
  intro V a ha
  obtain ⟨U, b, _, ⟨⟩, rfl⟩ := ha
  exact isSheafFor_fpqc_of_overMap g hF _
    ((Scheme.fpqcTopology.over S).pullback_stable (b ≫ π) hR)
    (b.left ≫ pullback.snd T.hom g) (by rw [Category.assoc, ← Over.w b]; rfl)

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- The degree-zero Picard fppf sheaf of a smooth proper geometrically
connected curve over any field satisfies fpqc descent. -/
theorem isSheaf_relativePicardDegreeZeroFppfSheaf_fpqc_of_field :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over (Spec (.of k)))
      (relativePicardDegreeZeroFppfSheaf f).obj := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨K, _, _, hfinite, _, s, hs⟩ :=
    X.exists_finiteDimensional_and_isSeparable_and_section (k := k)
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : Flat g := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective g := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : LocallyOfFinitePresentation g := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.FinitePresentation.of_finiteType.mp
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let t := s ≫ (pullbackSymmetry f g).hom
  have ht : t ≫ pullback.fst g f = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (pullbackSymmetry_hom_comp_fst f g)).trans hs)
  have hΓ (T : Over (Spec (.of K))) :
      Function.Surjective (pullback.fst T.hom (pullback.fst g f)).appTop := by
    have : IsIso (pullback.fst T.hom (pullback.fst g f)).appTop :=
      (pullback.fst g f).isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected
        T.hom ⊤
    exact (ConcreteCategory.bijective_of_isIso _).2
  let F := (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat
  let Fsh : Sheaf (Scheme.fppfTopology.over (Spec (.of k))) (Type (u + 1)) :=
    ⟨F, (isSheaf_iff_isSheaf_of_type _ _).mpr
      ((relativePicardDegreeZeroFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat))⟩
  have e : (relativePicardDegreeZeroFppfSheaf (pullback.fst g f)).obj ≅
      (Over.map g).op ⋙ (relativePicardDegreeZeroFppfSheaf f).obj :=
    (sheafToPresheaf _ _).mapIso (relativePicardDegreeZeroFppfSheafBaseChangeIso f g)
  have h := (Presheaf.isSheaf_of_iso_iff e).mp
    (isSheaf_relativePicardDegreeZeroFppfSheaf_fpqc_of_surjective_appTop _ t ht hΓ)
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  exact isSheaf_fpqc_of_fppf_of_overMap g Fsh
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mp h))

end TauCeti.AlgebraicGeometry
