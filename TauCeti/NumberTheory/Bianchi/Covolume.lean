/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume
public import TauCeti.NumberTheory.Bianchi.Component
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
import TauCeti.NumberTheory.Bianchi.GaussianDomain
import TauCeti.NumberTheory.Bianchi.Discrete
import TauCeti.NumberTheory.Bianchi.Index
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# Hyperbolic covolumes of Bianchi components

For a number field with one infinite place, at every nonzero level and nonzero fractional
ideal, the projective component group is commensurable with the classical Bianchi group.
The two relative indices give the quotient volume in terms of the classical covolume,
even when neither group contains the other. At unit level in the principal component
this divides the classical covolume by two
(J. E. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over
complex quadratic fields*, §2.2, p. 283).

For the Gaussian field, bounding the folded domain by a cusp box proves finiteness
for every nonzero level and nonzero fractional ideal. The Picard group `PSL(2, ℤ[i])` has
covolume `G / 3`, where `G` is Catalan's constant, the volume of its Gaussian fundamental
domain; by the index law its principal congruence subgroup of level `2 + i`, of index `60`, has
covolume `20 G`.
-/

public section

open MeasureTheory NumberField
open scoped nonZeroDivisors

namespace TauCeti

namespace Gamma0Component

variable {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
  {𝔫 : Ideal (𝓞 K)} {𝔞 : FractionalIdeal (𝓞 K)⁰ K}

/-- For a number field with one infinite place, at nonzero level and nonzero fractional ideal,
the projective component covolume is the classical Bianchi covolume times a ratio of indices.
The numerator counts the sheets over the classical quotient and the denominator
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

/-- Over a number field with one infinite place the principal component at unit level
has half the classical covolume. -/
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

/-- **The covolume of the Picard group** `PSL(2, ℤ[i])` is `G / 3`, where `G` is Catalan's
constant: it is the volume of the Gaussian domain, a fundamental domain. -/
theorem covolume_bianchi_of_four {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ) :
    covolume (bianchi K ι) (UpperHalfSpace ℂ) = ENNReal.ofReal (catalanConstant / 3) := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have := discreteTopology_bianchi ι card_infinitePlace_eq_one_of_four
  rw [(UpperHalfSpace.isFundamentalDomain_gaussianDomain ι).covolume_eq_volume,
    UpperHalfSpace.volume_gaussianDomain]

/-- **The covolume of `Γ(2 + i)`** is `20 G`, where `G` is Catalan's constant: the principal
congruence subgroup of level `2 + i` has index `60` in the Picard group `PSL(2, ℤ[i])`, of
covolume `G / 3`. Here `ζ` is a primitive fourth root of unity of `K`. -/
theorem covolume_bianchiGamma_span_two_add {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) (ι : K →+* ℂ) :
    covolume (bianchiGamma K ι (Ideal.span {2 + hζ.toInteger})) (UpperHalfSpace ℂ) =
      ENNReal.ofReal (20 * catalanConstant) := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have := discreteTopology_bianchi ι card_infinitePlace_eq_one_of_four
  have : HasFundamentalDomain (bianchi K ι) (UpperHalfSpace ℂ) :=
    ⟨⟨_, UpperHalfSpace.isFundamentalDomain_gaussianDomain ι⟩⟩
  have hle : bianchiGamma K ι (Ideal.span {2 + hζ.toInteger}) ≤ bianchi K ι :=
    bianchiGamma_top K ι ▸ bianchiGamma_mono K ι le_top
  have hidx := relIndex_bianchiGamma_span_two_add_bianchi hζ ι
  have : (bianchiGamma K ι (Ideal.span {2 + hζ.toInteger})).IsFiniteRelIndex (bianchi K ι) :=
    ⟨by rw [hidx]; norm_num⟩
  rw [covolume_eq_index_mul_covolume hle, ← Subgroup.relIndex, hidx, covolume_bianchi_of_four,
    show (20 : ℝ) * catalanConstant = 60 * (catalanConstant / 3) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]

/-- The Gaussian projective component group is cofinite for every nonzero level and
nonzero fractional ideal. -/
theorem Gamma0Component.isCofiniteKleinian_map_bianchiGLMap_of_four {K : Type*} [Field K]
    [CharZero K] [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ)
    {𝔫 : Ideal (𝓞 K)} {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔫 : 𝔫 ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) :
    let _ : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
    ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)).IsCofiniteKleinian := by
  intro _
  exact (commensurable_map_bianchiGLMap_bianchi ι h𝔫 h𝔞).isCofiniteKleinian_iff.mpr
    (isCofiniteKleinian_bianchi_of_four ι)

end TauCeti
