/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Multiplicities
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FiberRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.QuotSMulTop

/-!
# Smoothness along an effective Cartier divisor

A smooth effective Cartier divisor of relative dimension `n` and a smooth complement of relative
dimension `n + 1` give a smooth ambient scheme of relative dimension `n + 1`, first over a field
and more generally over a locally Noetherian base for a relative effective Cartier divisor. Over an
algebraically closed field, regularity lifts from the divisor and the dimension increases by one at
each closed point of the divisor; faithfully flat descent then gives the general field case. Over a
locally Noetherian base, the local criterion for flatness along the divisor combined with smooth
fibres yields smoothness of relative dimension `n + 1`.

## Main results

Inside `AlgebraicGeometry.Scheme.IdealSheafData`:
* `IsEffectiveCartier.smoothOfRelativeDimension_succ` (field case) and
  `IsRelativeEffectiveCartier.smoothOfRelativeDimension_succ` (locally Noetherian base):
  smoothness from a smooth divisor and smooth complement.
* `IsEffectiveCartier.smoothOfRelativeDimension_subschemeι_comp` (field case) and
  `IsRelativeEffectiveCartier.smoothOfRelativeDimension_subschemeι_comp` (any base): a smooth
  divisor in a scheme smooth of relative dimension `n + 1` has relative dimension `n`.

Inside `TauCeti.AlgebraicGeometry.EffectiveCartierDivisor`:
* `isEffectiveCartier_idealSheafOfMultiplicities_of_smooth`: prescribed codimension-one
  multiplicities on a smooth scheme over a field give an effective Cartier divisor.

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

private theorem smoothOfRelativeDimension_cartier_baseChange {X S T : Scheme.{u}}
    (f : X ⟶ S) (g : T ⟶ S) (I : X.IdealSheafData) (n : ℕ)
    [SmoothOfRelativeDimension n (I.subschemeι ≫ f)]
    [SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι I.support.compl ≫ f)] :
    let J := I.comap (pullback.fst f g)
    SmoothOfRelativeDimension n (J.subschemeι ≫ pullback.snd f g) ∧
      SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι J.support.compl ≫ pullback.snd f g) := by
  let p := pullback.fst f g
  let q := pullback.snd f g
  let J := I.comap p
  have H := IsPullback.of_hasPullback f g
  have hD : SmoothOfRelativeDimension n (J.subschemeι ≫ q) := by
    rw [← I.comapPullbackFstIso_hom_snd f g]
    have hs : SmoothOfRelativeDimension (0 + n)
        ((I.comapPullbackFstIso f g).hom ≫ pullback.snd (I.subschemeι ≫ f) g) := inferInstance
    simpa only [Nat.zero_add] using hs
  have hU : SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι J.support.compl ≫ q) := by
    rw [I.compl_support_comap p]
    exact MorphismProperty.of_isPullback
      ((isPullback_morphismRestrict p I.support.compl).paste_vert H)
      (inferInstanceAs (SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι I.support.compl ≫ f)))
  exact ⟨hD, hU⟩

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
  have H := IsPullback.of_hasPullback f g
  have : Flat p := MorphismProperty.of_isPullback H.flip inferInstance
  have ⟨hD, hU⟩ := smoothOfRelativeDimension_cartier_baseChange f g I n
  have hq := smoothOfRelativeDimension_succ_of_perfectField (pullback.snd f g) (n := n) (hI.comap p)
  exact MorphismProperty.of_isPullback_of_descendsAlong H.flip
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hq

private theorem flat_stalkMap_subschemeι_of_relativeCartier {X S : Scheme.{u}}
    [IsLocallyNoetherian S] (f : X ⟶ S) [LocallyOfFiniteType f] {I : X.IdealSheafData}
    (hI : I.IsRelativeEffectiveCartier f) (z : I.subscheme) :
    (f.stalkMap (I.subschemeι z)).hom.Flat := by
  set x := I.subschemeι z
  let R := S.presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let B := I.subscheme.presheaf.stalk z
  set φ := (f.stalkMap x).hom
  let ψ : A →+* B := (I.subschemeι.stalkMap z).hom
  let : Algebra R A := φ.toAlgebra
  let : Algebra R B := (ψ.comp φ).toAlgebra
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : Flat (I.subschemeι ≫ f) := hI.flat
  have hflat : Module.Flat R B := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    exact Flat.stalkMap (I.subschemeι ≫ f) z
  have hx : x ∈ I.support := I.range_subschemeι.subset ⟨z, rfl⟩
  obtain ⟨a, ha, heq⟩ := hI.isEffectiveCartier.exists_stalkIdeal_eq_span_singleton x
  have hmax := IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top x).mp hx)
  let e : (A ⧸ Ideal.span {a}) ≃+* B :=
    (Ideal.quotEquivOfEq heq.symm).trans (I.stalkQuotientStalkIdealEquiv z)
  let eR : (A ⧸ Ideal.span {a}) ≃ₐ[R] B := .ofCommutes e fun r ↦ by
    simp only [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R A, e, ψ,
      Ideal.Quotient.algebraMap_eq, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.comp_apply]
    -- `x` abbreviates `I.subschemeι z`, so the remaining goal is the `_mk` lemma.
    exact I.stalkQuotientStalkIdealEquiv_mk z (φ r)
  have : Module.Flat R (A ⧸ Ideal.span {a}) := .of_linearEquiv eR.toLinearEquiv
  have : Module.Flat R (QuotSMulTop a A) :=
    .of_linearEquiv ((QuotSMulTop.equivQuotSpanSingleton a).restrictScalars R)
  rw [← RingHom.algebraMap_toAlgebra φ, RingHom.flat_algebraMap_iff]
  apply Module.Flat.of_flat_quotSMulTop_of_isSMulRegular _ ha
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact hmax (heq ▸ Ideal.mem_span_singleton_self a)

private theorem smoothOfRelativeDimension_cartier_fiber {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] {I : X.IdealSheafData}
    (hI : I.IsRelativeEffectiveCartier f) {n : ℕ}
    [SmoothOfRelativeDimension n (I.subschemeι ≫ f)]
    [SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι I.support.compl ≫ f)] (s : S) :
    SmoothOfRelativeDimension (n + 1) (f.fiberToSpecResidueField s) := by
  let g := S.fromSpecResidueField s
  let q := pullback.snd f g
  let J := I.comap (pullback.fst f g)
  have : LocallyOfFiniteType q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g) inferInstance
  have ⟨hD, hU⟩ := smoothOfRelativeDimension_cartier_baseChange f g I n
  have hJ : J.IsEffectiveCartier := (hI.comap g).isEffectiveCartier
  exact hJ.smoothOfRelativeDimension_succ (k := S.residueField s) (n := n) q

/-- Over a locally Noetherian base, a relative effective Cartier divisor smooth of relative
dimension `n` and a complement smooth of relative dimension `n + 1` give an ambient scheme
smooth of relative dimension `n + 1`. -/
theorem IsRelativeEffectiveCartier.smoothOfRelativeDimension_succ
    {X S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S) [LocallyOfFiniteType f]
    {I : X.IdealSheafData} (hI : I.IsRelativeEffectiveCartier f) {n : ℕ}
    [SmoothOfRelativeDimension n (I.subschemeι ≫ f)]
    [SmoothOfRelativeDimension (n + 1) (Scheme.Opens.ι I.support.compl ≫ f)] :
    SmoothOfRelativeDimension (n + 1) f := by
  have : Flat f := Flat.of_stalkMap f fun x ↦ by
    by_cases hx : x ∈ I.support
    · obtain ⟨z, rfl⟩ := I.range_subschemeι.symm.subset hx
      exact flat_stalkMap_subschemeι_of_relativeCartier f hI z
    · let j := (Scheme.Opens.ι I.support.compl)
      let z : I.support.compl := ⟨x, hx⟩
      have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth (n + 1) _
      exact j.flat_stalkMap_of_comp f z (Flat.stalkMap j z) (Flat.stalkMap (j ≫ f) z)
  have hF := smoothOfRelativeDimension_cartier_fiber f hI (n := n)
  have : Smooth f :=
    Smooth.of_smooth_fiberToSpecResidueField f fun s ↦ (hF s).smooth
  exact (smoothOfRelativeDimension_iff_forall_fiberToSpecResidueField f).mpr hF

/-- An effective Cartier divisor that is smooth over a field, in a scheme smooth of relative
dimension `n + 1`, is smooth of relative dimension `n`. -/
theorem IsEffectiveCartier.smoothOfRelativeDimension_subschemeι_comp
    (hI : I.IsEffectiveCartier) (f : X ⟶ Spec (.of k)) {n : ℕ}
    [SmoothOfRelativeDimension (n + 1) f] [Smooth (I.subschemeι ≫ f)] :
    SmoothOfRelativeDimension n (I.subschemeι ≫ f) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth (n + 1) f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ n).mpr
    ⟨inferInstance, fun z hz ↦ ?_⟩
  -- A closed point of the divisor is closed in `X`, where the local ring has dimension `n + 1`.
  have hx : IsClosed {I.subschemeι z} := by
    simpa using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f (n + 1)).mp ‹_›).2 _ hx
  rw [← hI.ringKrullDim_stalk_subscheme_add_one z] at hdim
  exact ENat.WithBot.add_one_cancel.mp (by exact_mod_cast hdim)

/-- A relative effective Cartier divisor that is smooth over the base, in a scheme smooth of
relative dimension `n + 1`, is smooth of relative dimension `n`. -/
theorem IsRelativeEffectiveCartier.smoothOfRelativeDimension_subschemeι_comp
    {X S : Scheme.{u}} {f : X ⟶ S} {I : X.IdealSheafData} (hI : I.IsRelativeEffectiveCartier f)
    {n : ℕ} [SmoothOfRelativeDimension (n + 1) f] [Smooth (I.subschemeι ≫ f)] :
    SmoothOfRelativeDimension n (I.subschemeι ≫ f) := by
  refine (smoothOfRelativeDimension_iff_forall_fiberToSpecResidueField _).mpr fun s ↦ ?_
  let g := S.fromSpecResidueField s
  let J := I.comap (pullback.fst f g)
  -- The fibre of `V(I)` over `s` is the divisor `V(J)` in the fibre of `X`.
  have e := I.comapPullbackFstIso_hom_snd f g
  have : Smooth (J.subschemeι ≫ pullback.snd f g) := by
    rw [← e]
    infer_instance
  have hJ := (hI.comap g).isEffectiveCartier.smoothOfRelativeDimension_subschemeι_comp
    (k := S.residueField s) (pullback.snd f g) (n := n)
  rw [← e] at hJ
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n)
    (I.comapPullbackFstIso f g).hom _).mp hJ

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
