/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Image
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectionFormula
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Pullback

/-!
# The projection formula for homomorphisms of abelian varieties

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `a₁, …, a_n`
line-bundle classes on `B`, with `n` at least the dimensions of `A` and `B`. This file proves
`deg f · (a₁ ⋯ a_n)_B = (f^* a₁ ⋯ f^* a_n)_A`
(`AbelianVariety.deg_mul_eulerIntersectionNumber`), also when `f` is not finite. For an isogeny
this is the projection formula for the finite flat morphism `f`, whose rank is `deg f`. Otherwise
`deg f = 0`, and the classes `f^* aᵢ` are pulled back from the image of `f`, whose dimension is
less than `n`, so their intersection number vanishes as well.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52),
  Lemma 10.12.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **The projection formula for homomorphisms of abelian varieties.** Let `f : A ⟶ B` be a
homomorphism of abelian varieties of dimension at most `|J|`. For every family `(aᵢ)_{i ∈ J}` of
line-bundle classes on `B`, `deg f · (∏ᵢ aᵢ)_B = (∏ᵢ f^* aᵢ)_A`. If `f` is not an isogeny, both
sides vanish. -/
theorem deg_mul_eulerIntersectionNumber {J : Type*} [Fintype J] (hA : A.dim ≤ Fintype.card J)
    (hB : B.dim ≤ Fintype.card J) (f : A ⟶ B) (a : J → LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    deg f * eulerIntersectionNumber K a =
      eulerIntersectionNumber K fun i ↦ pullback (Hom.toSchemeHom f) (a i) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : IsProper (B.toScheme ↘ Spec (.of K)) := B.isProper
  dsimp only
  by_cases hf : IsIsogeny f
  · -- An isogeny is finite and flat of rank `deg f`.
    have : IsFinite (Hom.toSchemeHom f) := hf.isFinite
    have : Flat (Hom.toSchemeHom f) := hf.flat
    have : (Hom.toSchemeHom f).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom f).w⟩
    rw [eulerIntersectionNumber_pullback_eq_finrank_mul K hB (Hom.toSchemeHom f) a B.zeroPoint,
      ← deg_eq_finrank hf]
  · -- Otherwise the classes `f^* aᵢ` come from the image of `f`, of dimension less than `|J|`.
    let _ : (image f).toScheme.Over (Spec (.of K)) := ⟨(image f).toOver.hom⟩
    have : IsProper ((image f).toScheme ↘ Spec (.of K)) := (image f).isProper
    have : (Hom.toSchemeHom (toImage f)).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom (toImage f)).w⟩
    have himage : (image f).dim < Fintype.card J := by
      rcases hA.lt_or_eq with hA | hA
      · exact (dim_le_of_surjective (toImage f)).trans_lt hA
      rcases hB.lt_or_eq with hB | hB
      · exact (Hom.toSchemeHom (imageι f)).isClosedEmbedding.isInducing.topologicalKrullDim_le
          |>.trans_lt hB
      · exact (dim_image_lt_of_not_isIsogeny (hA.trans hB.symm) hf).trans_eq hB
    rw [(deg_eq_zero_iff f).2 hf, Nat.cast_zero, zero_mul, ← toImage_imageι f]
    simp only [Hom.toSchemeHom_comp, ← pullback_comp]
    exact (eulerIntersectionNumber_pullback_eq_zero_of_lt K _
      ((topologicalKrullDim_subspace_le _ _).trans_lt himage) _).symm

end TauCeti.AlgebraicGeometry.AbelianVariety
