/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.Descent.Finite.Representable
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.PicardScheme
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.FiniteFieldModel
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Geometry
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange

/-!
# The Picard components of a curve over an arbitrary field

Let `f : X ⟶ Spec k` be a smooth proper geometrically connected curve over a field `k`, possibly
without a rational point. This file shows that every degree component `Picᵈ_{X/k}` of its relative
Picard fppf sheaf is representable (`TauCeti.AlgebraicGeometry.hasPicardComponent_of_field`), by a
scheme projective over `k` (`TauCeti.AlgebraicGeometry.isProjectiveOver_picardComponent_of_field`).
For `d = 0` this is the existence of the Jacobian of `X` over `k`. The field `k` is arbitrary: it
need not be perfect or infinite.

The proof descends representability from an algebraic closure `L` of `k`.

* Over `L`, the curve has a Picard scheme, and `Pic⁰` is proper, smooth and geometrically
  irreducible, so it is an abelian variety, hence projective.
* The projective representative over `L` comes from a projective representative over a finite
  subextension `F` of `L / k`.
* Along the finite extension `F / k`, representability of an fppf sheaf by a projective scheme
  descends, because the orbits of a descent datum are finite, so they lie in affine opens. This
  represents `Pic⁰_{X/k}`.
* The curve has a rational point over a finite extension `K / k`, so `Picᵈ_{X/k}` has a section over
  `K`. Translation by it identifies `Picᵈ` with `Pic⁰` over `K`, and `Picᵈ_{X/k}` is represented by
  the same descent, now along `K / k`.

A rational point of `X` over `k` is not needed. For the pointless real conic, every `Picᵈ` is
`Spec ℝ`. For a curve of genus one without a rational point, `Pic⁰` is an elliptic curve and
`Pic¹` is a torsor under it, isomorphic to the curve itself.

## References

* S. L. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 4.8 and Section 9.4.
* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Sections 1 and 4, for
  the descent of the Jacobian to the ground field.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7, for
  effective descent along finite locally free morphisms.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- Over an algebraically closed field, `Pic⁰` of a curve is represented by an abelian variety,
which is projective. -/
private theorem exists_projective_representableBy_of_isAlgClosed [IsAlgClosed k] :
    ∃ J : Over (Spec (.of k)),
      (let : J.left.Over (Spec (.of k)) := ⟨J.hom⟩; J.left.IsProjectiveOver k) ∧
        Nonempty (((relativePicardDegreeZeroFppfSheaf f).obj ⋙
          forget AddCommGrpCat).RepresentableBy J) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (X ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  let J := picardComponent (X ↘ Spec (.of k)) 0
  have : IsProper J.hom := isProper_picardComponent_of_field (X ↘ Spec (.of k)) 0
  have : Smooth J.hom :=
    have := smoothOfRelativeDimension_picardComponent_of_isSepClosed k X 0
    SmoothOfRelativeDimension.smooth (X.genus k) _
  have : GeometricallyIrreducible J.hom := geometricallyIrreducible_picZero_of_representableBy
    (X ↘ Spec (.of k)) (picardComponentZeroRepresentableBy (X ↘ Spec (.of k)))
  let A : AbelianVariety k :=
    { toOver := J, grpObj := inferInstance, isProper := ‹_›,
      geometricallyIntegral := inferInstance }
  exact ⟨J, A.isProjectiveOver, ⟨picardComponentZeroRepresentableBy (X ↘ Spec (.of k))⟩⟩

/-- Over any field, `Pic⁰` of a curve is represented by a projective scheme, by descent from an
algebraic closure through a finite subextension. -/
private theorem exists_projective_representableBy_zero :
    ∃ J : Over (Spec (.of k)),
      (let : J.left.Over (Spec (.of k)) := ⟨J.hom⟩; J.left.IsProjectiveOver k) ∧
        Nonempty ((relativePicardDegreeFppfSubfunctor f 0).toFunctor.RepresentableBy J) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_projective_representableBy_of_isAlgClosed
    (pullback.fst (Spec.algebraMap k (AlgebraicClosure k)) f)
  obtain ⟨⟨F, _⟩, J₁, e₁, _, hJ₁, _⟩ :=
    exists_finiteSubextension_relativePicardDegreeZeroFppfSheaf_projective_representableBy f e hJ
  have : Algebra.FinitePresentation k F := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let P : Sheaf (Scheme.fppfTopology.over (Spec (.of k))) (Type (u + 1)) :=
    (sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj (relativePicardDegreeZeroFppfSheaf f)
  have e₂ : ((Over.map (Spec.algebraMap k F)).op ⋙ P.obj).RepresentableBy J₁ :=
    e₁.ofIso (relativePicardDegreeZeroFppfSheafTypeBaseChangeIso f (Spec.algebraMap k F))
  obtain ⟨J₀, hJ₀, ⟨e₀⟩⟩ :=
    Scheme.exists_isProjectiveOver_representableBy_of_finite (R := k) (R' := F) P hJ₁ e₂
  exact ⟨J₀, hJ₀, ⟨e₀.ofIso (relativePicardDegreeZeroFppfSheafIso f)⟩⟩

/-- Over any field, `Picᵈ` of a curve is represented by a projective scheme: it becomes isomorphic
to `Pic⁰` over a finite extension where the curve has a rational point. -/
private theorem exists_projective_representableBy (d : ℤ) :
    ∃ J : Over (Spec (.of k)),
      (let : J.left.Over (Spec (.of k)) := ⟨J.hom⟩; J.left.IsProjectiveOver k) ∧
        Nonempty ((relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy J) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_projective_representableBy_zero f
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  obtain ⟨K, _, _, _, _, s, hs⟩ := X.exists_finiteDimensional_and_isSeparable_and_section (k := k)
  let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsp : (s ≫ pullback.fst (X ↘ Spec (.of k)) p) ≫ f = p := by
    rw [Category.assoc]
    exact (congrArg (s ≫ ·) pullback.condition).trans (by rw [reassoc_of% hs])
  let j : Over.mk p ⟶ Over.mk f := Over.homMk (s ≫ pullback.fst _ _) hsp
  -- `Picᵈ` has a section over `X`, and so over the rational point `s` of `X_K`.
  obtain ⟨c, hc⟩ := relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty f d
  let t := (relativePicardDegreeFppfSubfunctor f d).toFunctor.map j.op ⟨c, hc⟩
  let : J.left.Over (Spec (.of k)) := ⟨J.hom⟩
  have : J.left.IsProjectiveOver k := hJ
  let : ((Over.pullback p).obj J).left.Over (Spec (.of K)) := ⟨pullback.snd J.hom p⟩
  have hJK : ((Over.pullback p).obj J).left.IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isPullback (R := k) (S := K) (X := J.left)
      (Y := ((Over.pullback p).obj J).left) (IsPullback.of_hasPullback J.hom p)
  have : Algebra.FinitePresentation k K := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  -- Translation by that section carries the base change of `Pic⁰` to `Picᵈ` over `K`.
  have e' : ((Over.map p).op ⋙ (relativePicardDegreeFppfSheaf f d).obj).RepresentableBy
      ((Over.pullback p).obj J) := by
    rw [relativePicardDegreeFppfSheaf_obj]
    exact ((Over.mapPullbackAdj p).representableByComp e).ofIso
      (relativePicardDegreeTranslateOverMapIso f 0 d (zero_add d) (T := Over.mk p) t)
  simpa only [relativePicardDegreeFppfSheaf_obj] using
    Scheme.exists_isProjectiveOver_representableBy_of_finite (R := k) (R' := K)
      (relativePicardDegreeFppfSheaf f d) hJK e'

/-- **The Picard components of a curve over a field exist.** For a smooth proper geometrically
connected curve `f : X ⟶ Spec k` over any field `k`, with or without a rational point, every degree
component `Picᵈ_{X/k}` of the relative Picard fppf sheaf is representable. In particular
`Pic⁰_{X/k}`, the Jacobian of the curve, exists over `k`. -/
instance hasPicardComponent_of_field (d : ℤ) : HasPicardComponent f d :=
  have ⟨_, _, ⟨e⟩⟩ := exists_projective_representableBy f d
  e.isRepresentable

/-- **The Picard components of a curve over a field are projective.** For a smooth proper
geometrically connected curve over any field `k`, with or without a rational point, the scheme
`picardComponent f d` representing `Picᵈ_{X/k}` is projective over `k`. -/
theorem isProjectiveOver_picardComponent_of_field (d : ℤ) :
    let : (picardComponent f d).left.Over (Spec (.of k)) := ⟨(picardComponent f d).hom⟩
    (picardComponent f d).left.IsProjectiveOver k := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_projective_representableBy f d
  let i := (picardComponentRepresentableBy f d).uniqueUpToIso e
  let : (picardComponent f d).left.Over (Spec (.of k)) := ⟨(picardComponent f d).hom⟩
  let : J.left.Over (Spec (.of k)) := ⟨J.hom⟩
  have : J.left.IsProjectiveOver k := hJ
  have : i.hom.left.IsOver (Spec (.of k)) := ⟨Over.w i.hom⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k i.hom.left

end TauCeti.AlgebraicGeometry
