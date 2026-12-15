/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Multiplicities
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Smoothness along an effective Cartier divisor over a field

A smooth effective Cartier divisor of relative dimension `n` and a smooth complement of
relative dimension `n + 1` give a smooth ambient scheme of relative dimension `n + 1`.
Over an algebraic closure, regularity lifts from the divisor, and the dimension increases
by one at each closed point of the divisor. Faithfully flat descent then gives smoothness
of the same relative dimension over the original field.

The argument extends the regularity and dimension calculation in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Blowup/Smooth.lean` at commit
`fbf24d0498f093cb364f38006b99a5182db89c71`.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {I : X.IdealSheafData}

private theorem smoothOfRelativeDimension_succ_of_perfectField [PerfectField k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {n : ℕ}
    (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension n (I.subschemeι ≫ f)]
    [SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι I.support.compl ≫ f)] :
    SmoothOfRelativeDimension (n + 1) f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let U : X.Opens := I.support.compl
  have : Smooth (I.subschemeι ≫ f) := SmoothOfRelativeDimension.smooth n _
  have : Smooth (U.ι ≫ f) := SmoothOfRelativeDimension.smooth (n + 1) _
  -- Regular stalks feed the instance argument of `smooth_of_isRegularLocalRing_stalk`.
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := fun x ↦ by
    by_cases hx : x ∈ I.support
    · exact hI.isRegularLocalRing_stalk_of_mem_support
        (isRegularLocalRing_stalk_of_smooth (I.subschemeι ≫ f)) hx
    · let y : U.toScheme := ⟨x, hx⟩
      have := isRegularLocalRing_stalk_of_smooth (U.ι ≫ f) y
      exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι y).mpr this
  refine (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f (n + 1)).mpr
    ⟨f.smooth_of_isRegularLocalRing_stalk, fun x hx ↦ ?_⟩
  by_cases hxD : x ∈ I.support
  · have hxD' : x ∈ Set.range I.subschemeι := by
      rwa [I.range_subschemeι, SetLike.mem_coe]
    obtain ⟨z, rfl⟩ := hxD'
    have hz : IsClosed {z} := preimage_closedPoints_subset
      I.subschemeι.isClosedEmbedding.injective I.subschemeι.continuous hx
    have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (I.subschemeι ≫ f) n).mp inferInstance).2 z hz
    rw [← hI.ringKrullDim_stalk_subscheme_add_one z, hdim, Nat.cast_add, Nat.cast_one]
  · let y : U.toScheme := ⟨x, hxD⟩
    have hy : IsClosed {y} := preimage_closedPoints_subset
      U.ι.isOpenEmbedding.injective U.ι.continuous hx
    have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (U.ι ≫ f) (n + 1)).mp inferInstance).2 y hy
    exact (ringKrullDim_eq_of_ringEquiv
      (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv).trans hdim

/-- If an effective Cartier divisor is smooth of relative dimension `n` over a field and
its complement is smooth of relative dimension `n + 1`, then the ambient scheme is smooth
of relative dimension `n + 1`. -/
theorem IsEffectiveCartier.smoothOfRelativeDimension_succ
    (hI : I.IsEffectiveCartier) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {n : ℕ}
    [SmoothOfRelativeDimension n (I.subschemeι ≫ f)]
    [SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι I.support.compl ≫ f)] :
    SmoothOfRelativeDimension (n + 1) f := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let p := pullback.fst f g
  let q := pullback.snd f g
  let J := I.comap p
  have H := IsPullback.of_hasPullback f g
  have : Flat p := MorphismProperty.of_isPullback H.flip inferInstance
  have : SmoothOfRelativeDimension n (J.subschemeι ≫ q) := by
    rw [← I.comapPullbackFstIso_hom_snd f g]
    have hs : SmoothOfRelativeDimension (0 + n)
        ((I.comapPullbackFstIso f g).hom ≫ pullback.snd (I.subschemeι ≫ f) g) := inferInstance
    simpa only [Nat.zero_add] using hs
  let U : X.Opens := I.support.compl
  have hcompl : J.support.compl = p ⁻¹ᵁ U := I.compl_support_comap p
  have : SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι J.support.compl ≫ q) := by
    rw [hcompl]
    exact MorphismProperty.of_isPullback
      ((isPullback_morphismRestrict p U).paste_vert H)
      (inferInstanceAs (SmoothOfRelativeDimension (n + 1) (U.ι ≫ f)))
  have hq := smoothOfRelativeDimension_succ_of_perfectField q (n := n) (hI.comap p)
  exact MorphismProperty.of_isPullback_of_descendsAlong H.flip
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hq

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.EffectiveCartierDivisor

open _root_.AlgebraicGeometry Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Prescribed codimension-one multiplicities on a smooth scheme over a field give an effective
Cartier divisor. -/
theorem isEffectiveCartier_idealSheafOfMultiplicities_of_smooth [hSmooth : Smooth f]
    (D : CodimensionOnePoint X →₀ ℕ) :
    (idealSheafOfMultiplicities D).IsEffectiveCartier := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth f
  have : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x ↦ inferInstance
  have : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    fun x ↦ IsRegularLocalRing.uniqueFactorizationMonoid
  exact isEffectiveCartier_idealSheafOfMultiplicities D fun x _ ↦
    isEffectiveCartier_vanishingIdeal_closure_singleton x.property

end TauCeti.AlgebraicGeometry.EffectiveCartierDivisor
