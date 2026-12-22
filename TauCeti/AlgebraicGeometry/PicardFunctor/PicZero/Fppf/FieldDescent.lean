/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Descent
public import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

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
  let g := Spec.algebraMap k K
  have : Flat g := inferInstanceAs (Flat (Spec.algebraMap k K))
  have : Surjective g := inferInstanceAs (Surjective (Spec.algebraMap k K))
  have : Algebra.FinitePresentation k K := Algebra.FinitePresentation.of_finiteType.mp
    (inferInstance : Algebra.FiniteType k K)
  have : LocallyOfFinitePresentation g := inferInstanceAs
    (LocallyOfFinitePresentation (Spec.algebraMap k K))
  let t := s ≫ (pullbackSymmetry f g).hom
  have ht : t ≫ pullback.fst g f = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (pullbackSymmetry_hom_comp_fst f g)).trans hs)
  have hΓ (T : Over (Spec (.of K))) :
      Function.Surjective (pullback.fst T.hom (pullback.fst g f)).appTop := by
    have : IsIso (pullback.fst T.hom (pullback.fst g f)).appTop :=
      (pullback.fst g f).isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected
        T.hom ⊤
    exact (ConcreteCategory.bijective_of_isIso _).2
  let Fsh : Sheaf (Scheme.fppfTopology.over (Spec (.of k))) (Type (u + 1)) :=
    (sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj (relativePicardDegreeZeroFppfSheaf f)
  have h := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mp
    (isSheaf_relativePicardDegreeZeroFppfSheaf_fpqc_of_surjective_appTop _ t ht hΓ)
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  exact g.isSheaf_of_isSheaf_over_map_op_comp Scheme.fpqcTopology Fsh
    (Presieve.isSheaf_iso _ (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f g)
      ((isSheaf_iff_isSheaf_of_type _ _).mp h))

end TauCeti.AlgebraicGeometry
