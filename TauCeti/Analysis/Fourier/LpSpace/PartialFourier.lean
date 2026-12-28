/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

/-!
# Partial inverse Fourier transform on product L²

Currying a function on a product turns the inverse Fourier transform in its
Euclidean variable into a pointwise isometry of L² sections. The section formula
holds for arbitrary L² inputs. Ordinary Fourier integrals can identify a proposed
inverse when almost every section of that inverse is integrable.
-/

public section

noncomputable section

open scoped FourierTransform ENNReal

namespace MeasureTheory.Lp

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "K" => Lp F 2 (μ.prod (volume : Measure E))

/-- The inverse Fourier transform in the second variable, leaving the first coordinate
unchanged. Its inverse is the forward transform in the same variable. -/
def partialFourierInvSnd : K ≃ₗᵢ[ℂ] K :=
  let curry := curryEquiv ℂ F μ (volume : Measure E) (p := 2) ENNReal.ofNat_ne_top
  curry.trans (((fourierTransformₗᵢ E F).symm.compLpₗᵢ 2 μ).trans curry.symm)

/-- Under the L² Fubini isometry the inverse transform acts section by section. -/
@[simp] theorem curryₗᵢ_partialFourierInvSnd (a : K) :
    curryₗᵢ ℂ F μ volume ENNReal.ofNat_ne_top (partialFourierInvSnd a) =
      (fourierTransformₗᵢ E F).symm.compLpₗᵢ 2 μ
        (curryₗᵢ ℂ F μ volume ENNReal.ofNat_ne_top a) := by
  simp [partialFourierInvSnd]

/-- Recovering the original function applies the forward Fourier transform to each section. -/
@[simp] theorem curryₗᵢ_partialFourierInvSnd_symm (a : K) :
    curryₗᵢ ℂ F μ volume ENNReal.ofNat_ne_top (partialFourierInvSnd.symm a) =
      (fourierTransformₗᵢ E F).compLpₗᵢ 2 μ
        (curryₗᵢ ℂ F μ volume ENNReal.ofNat_ne_top a) := by
  simp [partialFourierInvSnd]

/-- Identify the inverse partial transform by the ordinary Fourier integrals of
almost every section of a proposed inverse. -/
theorem partialFourierInvSnd_eq {a b : K} {u : α × E → F}
    (hb : ⇑b =ᵐ[μ.prod volume] u) (hi : ∀ᵐ q ∂μ, Integrable fun t ↦ u (q, t))
    (ha : ⇑a =ᵐ[μ.prod volume] fun z ↦ 𝓕 (fun t ↦ u (z.1, t)) z.2) :
    partialFourierInvSnd a = b := by
  apply (curryₗᵢ ℂ F μ (volume : Measure E) (p := 2) ENNReal.ofNat_ne_top).injective
  rw [curryₗᵢ_partialFourierInvSnd]
  apply Lp.ext
  refine ((fourierTransformₗᵢ E F).symm.coeFn_compLpₗᵢ _).trans ?_
  filter_upwards [ae_ae_curryₗᵢ_apply ℂ ENNReal.ofNat_ne_top a,
    ae_ae_curryₗᵢ_apply ℂ ENNReal.ofNat_ne_top b, Measure.ae_ae_of_ae_prod ha,
    Measure.ae_ae_of_ae_prod hb, hi] with q hca hcb hqa hqb hq
  rw [LinearIsometryEquiv.symm_apply_eq]
  have he : ⇑(curryₗᵢ ℂ F μ volume ENNReal.ofNat_ne_top b q) =ᵐ[volume]
      fun t ↦ u (q, t) := Filter.EventuallyEq.trans hcb hqb
  have hm := (Lp.memLp (curryₗᵢ ℂ F μ volume ENNReal.ofNat_ne_top b q)).ae_eq he
  rw [Lp.ext (he.trans hm.coeFn_toLp.symm)]
  exact Lp.ext ((Filter.EventuallyEq.trans hca hqa).trans (hq.coeFn_fourier_toLp hm).symm)

end MeasureTheory.Lp
