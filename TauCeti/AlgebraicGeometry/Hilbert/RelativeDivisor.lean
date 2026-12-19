/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Universal
public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.Hilbert.Curve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.QuasiFiniteSubscheme

/-!
# Hilbert families and relative divisors on smooth curves

For a proper smooth relative curve, the Hilbert functor of points identifies naturally with
the degree subfunctor of relative effective Cartier divisors. This identification keeps the
closed subscheme, including its scheme structure, on every test scheme. A representation
of the Hilbert functor therefore supplies the universal effective Cartier divisor on its
representing object. Over a field, the Hilbert functor of a proper smooth curve is representable
in every degree, so the degree-`d` relative effective Cartier divisors form a representable functor
(`TauCeti.AlgebraicGeometry.isRepresentable_relativeEffectiveCartierDegreeSubfunctor`).
The comparison also provides a representation on the chosen Hilbert scheme itself.

## References

* [The Stacks Project, Lemma 44.3.1](https://stacks.math.columbia.edu/tag/0B9D).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (d : ℕ)

private def hilbertRelativeEffectiveCartierEquiv (T : (Over S)ᵒᵖ) :
    (hilbertFunctor f d).obj T ≃ (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T
    where
  toFun I := by
    have hI := (mem_hilbertSubfunctor_obj_iff f d).mp I.property
    have := hI.isFinite
    have := hI.flat
    have := hI.locallyOfFinitePresentation
    have hCartier : I.val.IsRelativeEffectiveCartier (pullback.fst T.unop.hom f) :=
      Scheme.IdealSheafData.isRelativeEffectiveCartier_of_locallyQuasiFinite
        (pullback.fst T.unop.hom f)
    exact ⟨⟨I.val, (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mpr hCartier⟩,
      (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mpr (funext hI.finrank)⟩
  invFun D := by
    have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property
    exact ⟨D.val.val, (mem_hilbertSubfunctor_obj_iff f d).mpr
      (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
        ⟨hD.isFinite, hD.flat,
          (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mp D.property⟩)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- On a proper smooth relative curve, finite locally free closed subschemes of degree `d`
and relative effective Cartier divisors of degree `d` define naturally isomorphic functors. -/
def hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor :
    hilbertFunctor f d ≅ (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor :=
  NatIso.ofComponents (fun T ↦ (hilbertRelativeEffectiveCartierEquiv f d T).toIso) (by
    intro T T' a
    apply ConcreteCategory.hom_ext
    intro I
    exact Subtype.ext (Subtype.ext rfl))

/-- The comparison leaves the underlying ideal of each Hilbert family unchanged. -/
@[simp↓]
lemma hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val
    {T : (Over S)ᵒᵖ} (I : (hilbertFunctor f d).obj T) :
    ((hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d).hom.app T I).val.val =
      I.val :=
  (rfl)

/-- The inverse comparison leaves the underlying ideal of each relative divisor unchanged. -/
@[simp↓]
lemma hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_inv_app_val
    {T : (Over S)ᵒᵖ} (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    ((hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d).inv.app T D).val =
      D.val.val :=
  (rfl)

/-- Transporting a Hilbert representation along the comparison identifies its universal
closed subscheme with the universal relative effective Cartier divisor. -/
@[simp↓]
theorem
    universalIdeal_ofIso_hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor
    {H : Over S} (e : (hilbertFunctor f d).RepresentableBy H) :
    (e.ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)).universalIdeal
        (relativeEffectiveCartierDegreeIdealInclusion f d) =
      (e.homEquiv (𝟙 H)).val := by
  rw [Functor.RepresentableBy.universalIdeal_relativeEffectiveCartierDegreeIdealInclusion]
  exact hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d
    (e.homEquiv (𝟙 H))

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 g] [IsProper g]

/-- **The Hilbert scheme of points of a curve.** For a proper curve smooth of relative dimension
one over a field, the relative effective Cartier divisors of degree `d` form a representable functor
on all test schemes, in every degree. -/
instance isRepresentable_relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.IsRepresentable :=
  have := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor g d)

/-- The chosen degree-`d` Hilbert scheme of a smooth proper curve over a field represents
the relative effective Cartier divisors of degree `d`. This fixes the representing object
to be the Hilbert scheme, rather than a separately chosen representative of the divisor functor. -/
def relativeEffectiveCartierDegreeRepresentableBy {k : Type u} [Field k]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsProper g] [SmoothOfRelativeDimension 1 g]
    (d : ℕ) :
    letI := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.RepresentableBy
      (hilbertFunctor g d).reprX := by
  letI := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  exact (hilbertFunctor g d).representableBy.ofIso
    (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor g d)

/-- The divisor corresponding to a map to the Hilbert scheme is its corresponding Hilbert
family viewed as a relative effective Cartier divisor. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeRepresentableBy_homEquiv (d : ℕ)
    {T : Over (Spec (.of k))} :
    let := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    ∀ (x : T ⟶ (hilbertFunctor g d).reprX),
      (relativeEffectiveCartierDegreeRepresentableBy g d).homEquiv x =
        (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor g d).hom.app (op T)
          ((hilbertFunctor g d).representableBy.homEquiv x) :=
  fun _ ↦ rfl

/-- The ideal of the divisor corresponding to a map to the Hilbert scheme is the ideal of its
corresponding Hilbert family. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeRepresentableBy_homEquiv_val (d : ℕ)
    {T : Over (Spec (.of k))} :
    let := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
    ∀ (x : T ⟶ (hilbertFunctor g d).reprX),
      ((relativeEffectiveCartierDegreeRepresentableBy g d).homEquiv x).val.val =
        ((hilbertFunctor g d).representableBy.homEquiv x).val :=
  fun _ ↦ rfl
end Field

end TauCeti.AlgebraicGeometry
