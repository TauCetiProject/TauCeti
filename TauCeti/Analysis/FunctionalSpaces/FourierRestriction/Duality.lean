/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Duality of Fourier restriction norm spaces

Let `(Ξ, m)` be a measure space of frequencies, `h : Ξ → ℝ` a dispersion relation and `w : Ξ → ℝ`
a weight that vanishes only on an `m`-null set. The weights of the Fourier restriction norm spaces
`X^{w,b}_h` and `X^{1/w,-b}_h` are reciprocal:

`w(ξ)² ⟨τ - h(ξ)⟩^{2b} · w(ξ)⁻² ⟨τ - h(ξ)⟩^{-2b} = 1`.

So the unweighted pairing `⟨G, F⟩ = ∫∫ ⟪G(τ, ξ), F(τ, ξ)⟫ dτ dm(ξ)` of `G ∈ X^{1/w,-b}_h` and
`F ∈ X^{w,b}_h` converges absolutely, it is bounded by `‖G‖ ‖F‖`, and it identifies `X^{1/w,-b}_h`
with the antilinear dual of `X^{w,b}_h`: every continuous linear functional on `X^{w,b}_h` is
`⟨G, ·⟩` for exactly one `G`, and its norm is `‖G‖`. For scalar-valued functions,
`⟪G, F⟫ = conj G · F`, so this is the pairing `∫∫ F · conj G dτ dm`.

On the space-time side, for `Ξ = ℝ`, `w = ⟨ξ⟩^s` and Plancherel's theorem, this is the duality of
`X^{s,b}_h` and `X^{-s,-b}_h` under the `L²` pairing of functions of `(t, x)`. It is what turns a
bound on `X^{w,b}_h` into a bound on `X^{1/w,-b}_h` by testing, as in the estimates for products
with time cut-offs at negative `b`.

The identification is the Riesz representation of the Hilbert space `X^{w,b}_h`, composed with
multiplication by the weight of `(1/w, -b)`, which is an isometry of `X^{1/w,-b}_h` onto
`X^{w,b}_h` (`TauCeti.weightL2MulIsometry`).

## Main definitions

* `TauCeti.FourierRestrictionSpace.dualEquiv`: the conjugate-linear isometric equivalence of
  `X^{1/w,-b}_h` with the continuous dual of `X^{w,b}_h`, `G ↦ (F ↦ ∫∫ ⟪G, F⟫ dτ dm)`.

## Main statements

* `TauCeti.FourierRestrictionSpace.dualEquiv_apply`: the functional of `G` is the unweighted
  pairing `F ↦ ∫∫ ⟪G, F⟫ dτ dm`.
* `TauCeti.FourierRestrictionSpace.integral_inner_dualEquiv_symm_apply`: every continuous linear
  functional on `X^{w,b}_h` is such a pairing.
* `TauCeti.FourierRestrictionSpace.integrable_inner`: the pairing converges absolutely.
* `TauCeti.FourierRestrictionSpace.norm_integral_inner_le`: `|∫∫ ⟪G, F⟫ dτ dm| ≤ ‖G‖ ‖F‖`.

## References

* C. E. Kenig, G. Ponce, L. Vega, *A bilinear estimate with applications to the KdV equation*,
  J. Amer. Math. Soc. 9 (1996), 573–603, Definition 1.1.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.6.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace FourierRestrictionSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : Measure Ξ}
  {h w : Ξ → ℝ} {b : ℝ}

/-- If `w` vanishes only on an `m`-null set, the weights of `(w⁻¹, -b)` and `(w, b)` multiply to
`1` almost everywhere. -/
private theorem ae_fourierRestrictionWeight_inv_neg_mul (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    ∀ᵐ p ∂(volume.prod m),
      fourierRestrictionWeight h w⁻¹ (-b) p * fourierRestrictionWeight h w b p = 1 := by
  filter_upwards [ae_fourierRestrictionWeight_pos h hw0 b] with p hp
  rw [fourierRestrictionWeight_inv_neg, Pi.inv_apply, inv_mul_cancel₀ hp.ne']

variable (𝕜) in
/-- Multiplication by the weight of `(w⁻¹, -b)`, an isometry of `X^{1/w,-b}_h` onto `X^{w,b}_h`.
The two casts rewrite the Fourier restriction measures as the weighted measures of
`TauCeti.weightL2MulIsometry`. -/
private def mulEquiv (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    FourierRestrictionSpace E m h w⁻¹ (-b) ≃ₗᵢ[𝕜] FourierRestrictionSpace E m h w b :=
  ((castLpₗᵢ (fourierRestrictionMeasure_def m h w⁻¹ (-b))).trans
    (weightL2MulIsometry 𝕜 (volume.prod m) (fourierRestrictionWeight h w b)
      (fourierRestrictionWeight h w⁻¹ (-b)) (ae_fourierRestrictionWeight_pos h hw0 b)
      (measurable_fourierRestrictionWeight hh hw b).aemeasurable
      (measurable_fourierRestrictionWeight hh hw.inv (-b)).aemeasurable
      (ae_fourierRestrictionWeight_inv_neg_mul hw0))).trans
    (castLpₗᵢ (fourierRestrictionMeasure_def m h w b).symm)

/-- The inner product of `mulEquiv G` with `F` in `X^{w,b}_h` is the unweighted pairing. -/
private theorem inner_mulEquiv (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    ⟪mulEquiv 𝕜 hh hw hw0 G, F⟫_𝕜 = ∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m) := by
  rw [mulEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_eq_flip,
    castLpₗᵢ_symm, LinearIsometryEquiv.trans_apply, inner_weightL2MulIsometry_left]
  simp only [coeFn_castLpₗᵢ]

/-- The unweighted pairing of `G ∈ X^{1/w,-b}_h` and `F ∈ X^{w,b}_h` converges absolutely. -/
theorem integrable_inner (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0)
    (G : FourierRestrictionSpace E m h w⁻¹ (-b)) (F : FourierRestrictionSpace E m h w b) :
    Integrable (fun p => ⟪G p, F p⟫_𝕜) (volume.prod m) := by
  simpa only [coeFn_castLpₗᵢ] using integrable_inner_of_mul_eq_one
    (ae_fourierRestrictionWeight_pos h hw0 b)
    (measurable_fourierRestrictionWeight hh hw b).aemeasurable
    (measurable_fourierRestrictionWeight hh hw.inv (-b)).aemeasurable
    (ae_fourierRestrictionWeight_inv_neg_mul hw0)
    (castLpₗᵢ (𝕜 := 𝕜) (fourierRestrictionMeasure_def m h w⁻¹ (-b)) G)
    (castLpₗᵢ (𝕜 := 𝕜) (fourierRestrictionMeasure_def m h w b) F)

/-- **The duality bound.** For `G ∈ X^{1/w,-b}_h` and `F ∈ X^{w,b}_h`,
`‖∫∫ ⟪G, F⟫ dτ dm‖ ≤ ‖G‖_{X^{1/w,-b}} ‖F‖_{X^{w,b}}`. -/
theorem norm_integral_inner_le (hh : Measurable h) (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0)
    (G : FourierRestrictionSpace E m h w⁻¹ (-b)) (F : FourierRestrictionSpace E m h w b) :
    ‖∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m)‖ ≤ ‖G‖ * ‖F‖ := by
  rw [← inner_mulEquiv hh hw hw0 G F, ← (mulEquiv 𝕜 hh hw hw0).norm_map G]
  exact norm_inner_le_norm _ _

variable (𝕜) in
/-- **Duality.** If the weight `w` vanishes only on an `m`-null set, the unweighted pairing
`G ↦ (F ↦ ∫∫ ⟪G(τ, ξ), F(τ, ξ)⟫ dτ dm(ξ))` is a conjugate-linear isometric equivalence of
`X^{1/w,-b}_h` with the continuous dual of `X^{w,b}_h`. So every continuous linear functional on
`X^{w,b}_h` is the pairing with exactly one `G ∈ X^{1/w,-b}_h`, and its norm is `‖G‖`. -/
def dualEquiv [CompleteSpace E] (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) :
    FourierRestrictionSpace E m h w⁻¹ (-b) ≃ₗᵢ⋆[𝕜]
      StrongDual 𝕜 (FourierRestrictionSpace E m h w b) :=
  (mulEquiv 𝕜 hh hw hw0).trans (InnerProductSpace.toDual 𝕜 _)

/-- The functional of `G ∈ X^{1/w,-b}_h` on `X^{w,b}_h` is the unweighted pairing
`F ↦ ∫∫ ⟪G(τ, ξ), F(τ, ξ)⟫ dτ dm(ξ)`. -/
@[simp]
theorem dualEquiv_apply [CompleteSpace E] (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0) (G : FourierRestrictionSpace E m h w⁻¹ (-b))
    (F : FourierRestrictionSpace E m h w b) :
    dualEquiv 𝕜 hh hw hw0 G F = ∫ p, ⟪G p, F p⟫_𝕜 ∂(volume.prod m) := by
  rw [dualEquiv, LinearIsometryEquiv.trans_apply, InnerProductSpace.toDual_apply_apply,
    inner_mulEquiv]

/-- **Riesz representation.** Every continuous linear functional `φ` on `X^{w,b}_h` is the
unweighted pairing with `(dualEquiv 𝕜 hh hw hw0).symm φ ∈ X^{1/w,-b}_h`. -/
theorem integral_inner_dualEquiv_symm_apply [CompleteSpace E] (hh : Measurable h)
    (hw : Measurable w) (hw0 : ∀ᵐ ξ ∂m, w ξ ≠ 0)
    (φ : StrongDual 𝕜 (FourierRestrictionSpace E m h w b))
    (F : FourierRestrictionSpace E m h w b) :
    ∫ p, ⟪(dualEquiv 𝕜 hh hw hw0).symm φ p, F p⟫_𝕜 ∂(volume.prod m) = φ F := by
  rw [← dualEquiv_apply hh hw hw0, LinearIsometryEquiv.apply_symm_apply]

end FourierRestrictionSpace

end TauCeti
