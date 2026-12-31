/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.FieldDescent
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Representability
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading
import TauCeti.AlgebraicGeometry.Descent.Projective.Field
import TauCeti.CategoryTheory.Yoneda

/-!
# A finite field of definition for a degree-zero Picard representative

A quasi-compact, locally finite-type representative of the degree-zero Picard sheaf of a
smooth proper geometrically connected curve over an algebraic extension descends
to a finite intermediate field. This uses the fpqc sheaf condition
over the ground field, effectivity over a finite stage, and the base change
comparison for the degree-zero Picard fppf sheaf. If the representative is projective over the
algebraic extension, projectivity of its finite-stage representative follows by spreading
the projective embedding to a finite extension and descending projectivity.
-/

public section

open CategoryTheory Limits Opposite
open TauCeti.IntermediateField

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

variable {L : Type u} [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

/-- A quasi-compact, locally finite-type degree-zero Picard representative over an algebraic
extension comes from a representative over a finite intermediate field. The comparison
preserves classifying maps. -/
theorem exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_representableBy
    {J : Over (Spec (.of L))}
    (e : ((relativePicardDegreeZeroFppfSheaf
      (pullback.fst (Spec.algebraMap k L) f)).obj ⋙
      forget AddCommGrpCat).RepresentableBy J)
    [LocallyOfFiniteType J.hom] [QuasiCompact J.hom] :
    ∃ (E : FiniteSubextension k L) (J₀ : Over (Spec (.of E.val)))
      (e₀ : ((relativePicardDegreeZeroFppfSheaf
        (pullback.fst (Spec.algebraMap k E.val) f)).obj ⋙ forget AddCommGrpCat).RepresentableBy J₀)
      (i : J ≅ (Over.pullback (Spec.algebraMap E.val L)).obj J₀),
        ((Over.mapPullbackAdj (Spec.algebraMap E.val L)).representableByComp
          (e₀.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f
            (Spec.algebraMap k E.val)))).ofIsoObj i =
          (e.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f
            (Spec.algebraMap k L))).inTower
            (F := (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat)
            (Spec.algebraMap_comp_algebraMap k E.val L) := by
  let p := Spec.algebraMap k L
  let P := (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat
  have hP : Presieve.IsSheaf (Scheme.fpqcTopology.over (Spec (.of k))) P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).mp
        (isSheaf_relativePicardDegreeZeroFppfSheaf_fpqc_of_field f))
  have hE (E : FiniteSubextension k L) :
      Presieve.IsSheaf (Scheme.fpqcTopology.over (Spec (.of E.val)))
        ((Over.map (Spec.algebraMap k E.val)).op ⋙ P) :=
    (Over.map (Spec.algebraMap k E.val)).op_comp_isSheaf_of_isSheaf_type
      _ hP
  obtain ⟨E, J₀, e₀, _, _⟩ :=
    exists_finiteSubextension_representableBy hE
      (e.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f p))
  let e₁ := e₀.ofIso
    (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f (Spec.algebraMap k E.val)).symm
  let e' := (e.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f p)).inTower
    (F := P)
    (Spec.algebraMap_comp_algebraMap k E.val L)
  let e₁' := (Over.mapPullbackAdj (Spec.algebraMap E.val L)).representableByComp
    (e₁.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f (Spec.algebraMap k E.val)))
  exact ⟨E, J₀, e₁, e'.uniqueUpToIso e₁', e'.ofIsoObj_uniqueUpToIso e₁'⟩

/-- A projective degree-zero Picard representative over an algebraic extension admits a projective
representative over a finite intermediate field. The comparison preserves the classifying maps
after extension of scalars. -/
theorem exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_projective_representableBy
    {J : Over (Spec (.of L))}
    (e : ((relativePicardDegreeZeroFppfSheaf
      (pullback.fst (Spec.algebraMap k L) f)).obj ⋙
      forget AddCommGrpCat).RepresentableBy J)
    (hJ : let : J.left.Over (Spec (.of L)) := ⟨J.hom⟩; J.left.IsProjectiveOver L) :
    ∃ (F : FiniteSubextension k L) (J₁ : Over (Spec (.of F.val)))
      (e₁ : ((relativePicardDegreeZeroFppfSheaf
        (pullback.fst (Spec.algebraMap k F.val) f)).obj ⋙ forget AddCommGrpCat).RepresentableBy J₁)
      (i : J ≅ (Over.pullback (Spec.algebraMap F.val L)).obj J₁),
      (let : J₁.left.Over (Spec (.of F.val)) := ⟨J₁.hom⟩; J₁.left.IsProjectiveOver F.val) ∧
        ((Over.mapPullbackAdj (Spec.algebraMap F.val L)).representableByComp
          (e₁.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f
            (Spec.algebraMap k F.val)))).ofIsoObj i =
          (e.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f
            (Spec.algebraMap k L))).inTower
            (F := (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat)
            (Spec.algebraMap_comp_algebraMap k F.val L) := by
  let : J.left.Over (Spec (.of L)) := ⟨J.hom⟩
  have : J.left.IsProjectiveOver L := hJ
  have hproper : IsProper J.hom := Scheme.IsProjectiveOver.isProper L (X := J.left)
  obtain ⟨E, J₀, e₀, i, hi'⟩ :=
    exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_representableBy f e
  let s := Spec.algebraMap E.val L
  let a := i.hom.left ≫ pullback.fst J₀.hom s
  have hi : i.hom.left ≫ pullback.snd J₀.hom s = J.hom := Over.w i.hom
  have hw : a ≫ J₀.hom = J.hom ≫ s := by
    dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hi]
  have ha : IsPullback a J.hom J₀.hom s :=
    IsPullback.of_iso_pullback ⟨hw⟩ ((Over.forget _).mapIso i) rfl hi
  let : J₀.left.Over (Spec (.of E.val)) := ⟨J₀.hom⟩
  obtain ⟨F, _, _, _, Z, _, _, hρ, hproj⟩ := Scheme.exists_isProjectiveOver_finiteExtension
    (k := E.val) (K := L) (X := J₀.left) (Y := J.left) ha
  have : Z.IsProjectiveOver F := hproj
  exact ⟨E, J₀, e₀, i, Scheme.isProjectiveOver_of_isPullback_of_finite
    (k := E.val) (K := F) (X := J₀.left) (Y := Z) hρ, hi'⟩

end TauCeti.AlgebraicGeometry
