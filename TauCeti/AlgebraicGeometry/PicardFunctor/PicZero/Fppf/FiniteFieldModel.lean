/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.FieldDescent
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Representability
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.SeparableClosure

/-!
# A finite separable field of definition for a degree-zero Picard representative

A finitely presented representative of the degree-zero Picard sheaf of a
smooth proper geometrically connected curve over a separable closure descends
to a finite separable intermediate field. This uses the fpqc sheaf condition
over the ground field, effectivity over a finite stage, and the base change
comparison for the degree-zero Picard fppf sheaf.
-/

public section

open CategoryTheory Limits Opposite
open TauCeti.IntermediateField

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

private noncomputable def picZeroBaseChangeIso {S : Scheme.{u}} (g : S ⟶ Spec (.of k)) :
    (relativePicardDegreeZeroFppfSheaf (pullback.fst g f)).obj ⋙ forget AddCommGrpCat ≅
      (Over.map g).op ⋙ (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.isoWhiskerRight ((sheafToPresheaf _ _).mapIso
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g)) (forget AddCommGrpCat)

/-- A finitely presented degree-zero Picard representative over the separable closure
comes from a representative over a finite separable intermediate field. -/
theorem exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_representableBy
    {J : Over (Spec (.of L))}
    (e : ((relativePicardDegreeZeroFppfSheaf
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)).obj ⋙
      forget AddCommGrpCat).RepresentableBy J)
    [LocallyOfFinitePresentation J.hom] [QuasiCompact J.hom] [QuasiSeparated J.hom] :
    ∃ (E : FiniteSubextension k L) (J₀ : Over (Spec (.of E.val))) (a : J.left ⟶ J₀.left),
      IsPullback a J.hom J₀.hom (Spec.algebraMap E.val L) ∧
        Nonempty (((relativePicardDegreeZeroFppfSheaf
          (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E.val))) f)).obj ⋙
          forget AddCommGrpCat).RepresentableBy J₀) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let P := (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat
  have hP : Presieve.IsSheaf (Scheme.fpqcTopology.over (Spec (.of k))) P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mp
        (isSheaf_relativePicardDegreeZeroFppfSheaf_fpqc_of_field f))
  have hE (E : FiniteSubextension k L) :
      Presieve.IsSheaf (Scheme.fpqcTopology.over (Spec (.of E.val)))
        ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k E.val)))).op ⋙ P) :=
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k E.val)))).op_comp_isSheaf_of_isSheaf_type
      _ hP
  obtain ⟨E, J₀, a, ha, ⟨e₀⟩⟩ :=
    exists_finiteSubextension_representableBy hE (e.ofIso (picZeroBaseChangeIso f p))
  exact ⟨E, J₀, a, ha, ⟨e₀.ofIso (picZeroBaseChangeIso f _).symm⟩⟩

/-- A projective degree-zero Picard representative over a separable closure admits a projective
representative over a finite separable intermediate field with the same scalar extension. -/
theorem exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_projective_representableBy
    {J : Over (Spec (.of L))}
    (e : ((relativePicardDegreeZeroFppfSheaf
      (pullback.fst (Spec.algebraMap k L) f)).obj ⋙
      forget AddCommGrpCat).RepresentableBy J)
    (hJ : let : J.left.Over (Spec (.of L)) := ⟨J.hom⟩; J.left.IsProjectiveOver L) :
    ∃ (F : FiniteSubextension k L) (J₁ : Over (Spec (.of F.val))) (b : J.left ⟶ J₁.left),
      IsPullback b J.hom J₁.hom (Spec.algebraMap F.val L) ∧
      (let : J₁.left.Over (Spec (.of F.val)) := ⟨J₁.hom⟩; J₁.left.IsProjectiveOver F.val) ∧
      Nonempty (((relativePicardDegreeZeroFppfSheaf
        (pullback.fst (Spec.algebraMap k F.val) f)).obj ⋙
        forget AddCommGrpCat).RepresentableBy J₁) := by
  let : J.left.Over (Spec (.of L)) := ⟨J.hom⟩
  have : J.left.IsProjectiveOver L := hJ
  have hproper : IsProper J.hom := Scheme.IsProjectiveOver.isProper L (X := J.left)
  have : LocallyOfFinitePresentation J.hom :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance
  obtain ⟨E, J₀, a, ha, ⟨e₀⟩⟩ :=
    exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_representableBy f e
  let : J₀.left.Over (Spec (.of E.val)) := ⟨J₀.hom⟩
  obtain ⟨G, hG, hproj⟩ := Scheme.exists_isProjectiveOver_intermediateField
    (k := E.val) (K := L) (X := J₀.left) (Y := J.left) ha
  have hE : Module.Finite k E.val := E.property
  have hF : Module.Finite k G := Module.Finite.trans E.val G
  let F : FiniteSubextension k L := ⟨G.restrictScalars k, hF⟩
  let q := Spec.algebraMap k E.val
  let r : Spec (.of F.val) ⟶ Spec (.of E.val) := Spec.algebraMap E.val G
  let p := Spec.algebraMap k F.val
  have hp : r ≫ q = p := Spec.algebraMap_comp_algebraMap k E.val G
  have hr : Spec.algebraMap F.val L ≫ r = Spec.algebraMap E.val L :=
    Spec.algebraMap_comp_algebraMap E.val G L
  let J₁ := (Over.pullback r).obj J₀
  let b : J.left ⟶ J₁.left := pullback.lift a (J.hom ≫ Spec.algebraMap F.val L) (by
    rw [ha.w, Category.assoc, hr])
  have square : IsPullback b J.hom J₁.hom (Spec.algebraMap F.val L) :=
    IsPullback.of_right (by rw [pullback.lift_fst, hr]; exact ha) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback J₀.hom r)
  let P := (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat
  let e₁ := (Over.mapPullbackAdj r).representableByComp (e₀.ofIso (picZeroBaseChangeIso f q))
  let towerIso := Functor.isoWhiskerRight
    (NatIso.op (Over.mapCongr p (r ≫ q) hp.symm ≪≫ Over.mapComp r q)) P
  exact ⟨F, J₁, b, square, hproj, ⟨e₁.ofIso (towerIso ≪≫ (picZeroBaseChangeIso f p).symm)⟩⟩

end TauCeti.AlgebraicGeometry
