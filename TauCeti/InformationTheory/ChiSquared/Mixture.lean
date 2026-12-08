/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.InformationTheory.ChiSquared.Basic

import TauCeti.MeasureTheory.Measure.Mixture.Basic

/-!
# Chi-squared divergence of mixtures

One plus the chi-squared divergence of a mixture from a reference law is the double integral
of the pairwise overlaps of its component densities. For a probability mixing measure, this is
the expected overlap of two independent draws. The integrals allow infinite second moments.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- One plus the chi-squared divergence of a probability law obtained by mixing densities
is the double integral of their pairwise overlaps against the mixing measure. -/
theorem one_add_chiSqDiv_bind_withDensity {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (π : Measure A) (Q : Measure X) [SFinite π] [IsProbabilityMeasure Q]
    {f : A → X → ℝ≥0∞} (hf : AEMeasurable f.uncurry (π.prod Q))
    [IsProbabilityMeasure (π.bind fun a ↦ Q.withDensity (f a))] :
    1 + chiSqDiv (π.bind fun a ↦ Q.withDensity (f a)) Q =
      ∫⁻ a, ∫⁻ b, ∫⁻ x, f a x * f b x ∂Q ∂π ∂π := by
  let overlap (ab : A × A) (x : X) := f ab.1 x * f ab.2 x
  have hov : AEMeasurable overlap.uncurry ((π.prod π).prod Q) :=
    (hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id Q))).mul
    (hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id Q)))
  have hs : ∀ᵐ x ∂Q, AEMeasurable (fun a ↦ f a x) π := by
    have hswap : ∀ᵐ z ∂Q.prod π, f z.2 z.1 = hf.mk f.uncurry (z.2, z.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
    exact (hf.measurable_mk.comp (measurable_prodMk_right (y := x))).aemeasurable.congr
      (Filter.EventuallyEq.symm hx)
  rw [one_add_chiSqDiv_eq_lintegral_sq_of_withDensity_eq
    (Measure.bind_withDensity π Q hf).symm]
  calc
    ∫⁻ x, (∫⁻ a, f a x ∂π) ^ 2 ∂Q =
        ∫⁻ x, ∫⁻ ab, overlap ab x ∂(π.prod π) ∂Q := by
      refine lintegral_congr_ae (hs.mono fun x hx ↦ ?_)
      dsimp only [overlap]
      rw [pow_two, lintegral_prod_mul hx hx]
    _ = ∫⁻ ab, ∫⁻ x, overlap ab x ∂Q ∂(π.prod π) :=
      (lintegral_lintegral_swap hov).symm
    _ = _ := lintegral_prod _ hov.lintegral_prod_right

end TauCeti
