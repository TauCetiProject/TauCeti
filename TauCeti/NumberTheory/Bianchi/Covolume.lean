/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume
public import TauCeti.NumberTheory.Bianchi.Component
import TauCeti.NumberTheory.Bianchi.GaussianDomain
import TauCeti.NumberTheory.Bianchi.Discrete
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# Hyperbolic covolumes of Bianchi components

The projective image of each component group at nonzero level is commensurable with
the classical Bianchi group. The two relative indices give the quotient volume in
terms of the classical covolume, even when neither group contains the other. At unit
level in the principal component this divides the classical covolume by two
(J. E. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over
complex quadratic fields*, §2.2, p. 283).

For the Gaussian field, bounding the folded domain by a cusp box proves finiteness
for every component without evaluating the classical covolume.
-/

public section

open MeasureTheory NumberField
open scoped nonZeroDivisors

namespace TauCeti

namespace Gamma0Component

variable {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
  {𝔫 : Ideal (𝓞 K)} {𝔞 : FractionalIdeal (𝓞 K)⁰ K}

/-- With one infinite place the projective component group is discrete, also when the
level or fractional ideal vanishes. -/
theorem discreteTopology_map_bianchiGLMap (hK : Fintype.card (InfinitePlace K) = 1)
    (𝔫 : Ideal (𝓞 K)) (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :
    DiscreteTopology ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)) := by
  have full (𝔟 : FractionalIdeal (𝓞 K)⁰ K) (h𝔟 : 𝔟 ≠ 0) :
      DiscreteTopology ((Gamma0Component ⊤ 𝔟).map (bianchiGLMap ι)) :=
    (commensurable_map_bianchiGLMap_bianchi ι top_ne_bot h𝔟).discreteTopology_iff.mpr
      (discreteTopology_bianchi ι hK)
  by_cases h𝔞 : 𝔞 = 0
  · -- Both off-diagonal entries vanish, so the integral group suffices.
    subst 𝔞
    refine DiscreteTopology.of_subset (full 1 one_ne_zero) (Subgroup.map_mono ?_)
    intro γ hγ
    obtain ⟨ha, hd, hb, hc, hdet⟩ := mem_iff.mp hγ
    simp only [inv_zero, zero_mul, FractionalIdeal.mem_zero_iff] at hb hc
    exact mem_iff.mpr ⟨ha, hd, by simp [hb], by simp [hc], hdet⟩
  exact DiscreteTopology.of_subset (full 𝔞 h𝔞)
    (Subgroup.map_mono (Gamma0Component_mono_left 𝔞 le_top))

/-- The covolume of a projective component group in terms of the classical Bianchi
covolume. The numerator counts the sheets over the classical quotient and the denominator
counts those over the component quotient, both from the common intersection. -/
theorem covolume_map_bianchiGLMap (hK : Fintype.card (InfinitePlace K) = 1)
    (h𝔫 : 𝔫 ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) :
    let G := (Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)
    covolume G (UpperHalfSpace ℂ) =
      G.relIndex (bianchi K ι) * covolume (bianchi K ι) (UpperHalfSpace ℂ) /
        (bianchi K ι).relIndex G := by
  have h := commensurable_map_bianchiGLMap_bianchi ι h𝔫 h𝔞
  have := discreteTopology_bianchi ι hK
  have := discreteTopology_map_bianchiGLMap ι hK 𝔫 𝔞
  refine (ENNReal.eq_div_iff (Nat.cast_ne_zero.mpr h.2.relIndex_ne_zero)
    (ENNReal.natCast_ne_top _)).mpr ?_
  exact h.relIndex_mul_covolume_eq (μ := (volume : Measure (UpperHalfSpace ℂ)))

/-- At unit level the principal component has half the classical covolume. -/
theorem covolume_map_bianchiGLMap_top_one (hK : Fintype.card (InfinitePlace K) = 1) :
    covolume ((Gamma0Component ⊤ (1 : FractionalIdeal (𝓞 K)⁰ K)).map (bianchiGLMap ι))
      (UpperHalfSpace ℂ) = covolume (bianchi K ι) (UpperHalfSpace ℂ) / 2 := by
  simp only [covolume_map_bianchiGLMap ι hK top_ne_bot one_ne_zero,
    Subgroup.relIndex_eq_one.mpr (bianchi_le_map_bianchiGLMap_top_one ι),
    relIndex_bianchi_map_bianchiGLMap_top_one ι hK, Nat.cast_one, one_mul, Nat.cast_ofNat]

end Gamma0Component

/-- The Picard group has finite hyperbolic covolume. -/
theorem isCofiniteKleinian_bianchi_of_four {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ) : (bianchi K ι).IsCofiniteKleinian := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have := discreteTopology_bianchi ι card_infinitePlace_eq_one_of_four
  exact (UpperHalfSpace.isFundamentalDomain_gaussianDomain ι).isCofiniteKleinian_of_volume_ne_top
    UpperHalfSpace.volume_gaussianDomain_lt_top.ne

/-- All Gaussian projective component groups of nonzero level are cofinite. -/
theorem Gamma0Component.isCofiniteKleinian_map_bianchiGLMap_of_four {K : Type*} [Field K]
    [CharZero K] [IsCyclotomicExtension {4} ℚ K] [IsFractionRing (𝓞 K) K] (ι : K →+* ℂ)
    {𝔫 : Ideal (𝓞 K)} {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔫 : 𝔫 ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) :
    ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)).IsCofiniteKleinian := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  exact (commensurable_map_bianchiGLMap_bianchi ι h𝔫 h𝔞).isCofiniteKleinian_iff.mpr
    (isCofiniteKleinian_bianchi_of_four ι)

end TauCeti
