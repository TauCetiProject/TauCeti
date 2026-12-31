/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.Variation

import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination

/-!
# Densities of a path for its variation

Let `A` be a process whose path at `ω` is right-continuous and of locally bounded variation, on a
time axis with compact closed intervals, which may have gaps, and let `V` be its variation process
from some time `a`. Suppose that `dA = g dV` along this path, in the sense that
`A t - A s = ∫ u in (s, t], g u dV` for all `s ≤ t`. If `‖g‖ ≤ 1` almost everywhere for `dV`, then
`‖g‖ = 1` almost everywhere. The time axis need not have a least element.

For a real path on a time axis with a least element, let the density be a sign `K`, with values `1`
and `-1` almost everywhere. Then `{K = 1}` and its complement form a Hahn decomposition of the path:
the positive variation is the restriction of `dV` to `{K = 1}`, and the negative variation is its
restriction to the complement.

These are statements about one path, without measurability in `ω`. The existence of densities and
signs which are predictable processes is proved in
`TauCeti/Probability/Process/Predictable/Density.lean`.

## Main results

* `LocallyBoundedVariationOn.ae_norm_eq_one_of_setIntegral_Ioc_variationProcess`: a density bounded
  by one has norm one.
* `LocallyBoundedVariationOn.stieltjesMeasureOfMono_posVariationProcess_eq_restrict`,
  `LocallyBoundedVariationOn.stieltjesMeasureOfMono_negVariationProcess_eq_restrict`: the positive
  and the negative variation as restrictions of the variation.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

variable {ι Ω F : Type*} [LinearOrder ι] [TopologicalSpace ι] [CompactIccSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ι → Ω → F}

namespace LocallyBoundedVariationOn

variable {ω : Ω}

/-- **The density of a path for its variation has norm one.** Let `g` be a density of a
right-continuous path of locally bounded variation for its accumulated variation from a time `a`,
with `‖g‖ ≤ 1` almost everywhere. Then `‖g‖ = 1` almost everywhere. The time axis need not have a
least element. -/
theorem ae_norm_eq_one_of_setIntegral_Ioc_variationProcess {a : ι}
    (hA : LocallyBoundedVariationOn (A · ω) univ) (hc : IsRightContinuous (A · ω)) {g : ι → F}
    (hgm : AEStronglyMeasurable g (stieltjesMeasureOfMono (variationProcess A a · ω)))
    (hg : ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess A a · ω), ‖g t‖ ≤ 1)
    (hint : ∀ s t, s ≤ t → ∫ u in Ioc s t, g u ∂stieltjesMeasureOfMono (variationProcess A a · ω) =
      A t ω - A s ω) :
    ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess A a · ω), ‖g t‖ = 1 := by
  set V := (variationProcess A a · ω)
  set μ := stieltjesMeasureOfMono V
  have hV : Monotone V := hA.monotone_variationProcess a
  have hV_rc : IsRightContinuous V := hA.isRightContinuous_variationProcess hc a
  have key (s b : ι) : ∀ᵐ t ∂μ, t ∈ Ioc s b → ‖g t‖ = 1 := by
    rcases le_total b s with hbs | hsb
    · simp [Ioc_eq_empty_of_le hbs]
    have hfin : μ (Ioc s b) ≠ ∞ := stieltjesMeasureOfMono_Ioc_ne_top _ _ _
    have hgi : IntegrableOn g (Ioc s b) μ :=
      .of_bound hfin.lt_top hgm.restrict 1 (ae_restrict_of_ae hg)
    -- The variation of the path on `[s, b]` is at most the integral of `‖g‖`.
    have hle : V b - V s ≤ ∫ t in Ioc s b, ‖g t‖ ∂μ := by
      refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 ?_
      rw [← hA.eVariationOn_Icc_eq_ofReal_variationProcess_sub a s b]
      refine (eVariationOn.le_of_edist_le fun x hx y hy _ ↦ ?_).trans
        ((eVariationOn.mono _ Icc_subset_Iic_self).trans hgi.eVariationOn_integral_Ioc_le)
      rw [hint _ _ hx.1, hint _ _ hy.1, edist_sub_right]
    have hone : ∫ t in Ioc s b, ‖g t‖ ∂μ = ∫ _ in Ioc s b, (1 : ℝ) ∂μ := by
      refine le_antisymm (integral_mono_ae hgi.norm (integrableOn_const hfin)
        (ae_restrict_of_ae hg)) ?_
      rwa [setIntegral_const, hV.measureReal_stieltjesMeasureOfMono_Ioc hV_rc hsb, smul_eq_mul,
        mul_one]
    exact (ae_restrict_iff' measurableSet_Ioc).1 <| (integral_eq_iff_of_ae_le hgi.norm
      (integrableOn_const hfin) (ae_restrict_of_ae hg)).1 hone
  have : Nonempty ι := ⟨a⟩
  obtain ⟨x, y, -, hxy⟩ := exists_monotone_Ioc_iUnion_eq_compl_botSet (R := ι)
  filter_upwards [ae_all_iff.2 fun n ↦ key (x n) (y n),
    measure_eq_zero_iff_ae_notMem.1 (stieltjesMeasureOfMono_botSet V)] with t ht hbot
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hxy.ge hbot)
  exact ht n hn

variable [OrderBot ι]

/-- **The positive variation from a sign.** Let `K` be a sign, with values `1` and `-1` almost
everywhere, which is a density of a real right-continuous path `X` of locally bounded variation for
its accumulated variation. Then the positive variation of the path is the restriction of its
variation to `{K = 1}`. -/
theorem stieltjesMeasureOfMono_posVariationProcess_eq_restrict {X : ι → Ω → ℝ}
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : IsRightContinuous (X · ω)) {K : ι → ℝ}
    (hKm : AEStronglyMeasurable K (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)))
    (hK : ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω), K t = 1 ∨ K t = -1)
    (hint : ∀ s t, s ≤ t → ∫ u in Ioc s t, K u ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) =
      X t ω - X s ω) :
    stieltjesMeasureOfMono (posVariationProcess X · ω) =
      (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | K t = 1} := by
  have hV := hX.monotone_variationProcess ⊥
  have hD : NullMeasurableSet {t | K t = 1} (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) :=
    hKm.aemeasurable.nullMeasurable (measurableSet_singleton 1)
  refine (hX.monotone_posVariationProcess.eq_stieltjesMeasureOfMono_of_measure_Ioc
    (hX.isRightContinuous_posVariationProcess hc) (fun a b hab ↦ ?_) ?_).symm
  · set μ := stieltjesMeasureOfMono (variationProcess X ⊥ · ω)
    have hfin : μ (Ioc a b) ≠ ∞ := stieltjesMeasureOfMono_Ioc_ne_top _ _ _
    have hKi : IntegrableOn K (Ioc a b) μ := .of_bound hfin.lt_top hKm.restrict 1
      (ae_restrict_of_ae (hK.mono fun t ht ↦ by rcases ht with h | h <;> simp [h]))
    have h1 : μ.real ({t | K t = 1} ∩ Ioc a b) =
        posVariationProcess X b ω - posVariationProcess X a ω := calc
      μ.real ({t | K t = 1} ∩ Ioc a b)
        = ∫ t in Ioc a b, {t | K t = 1}.indicator 1 t ∂μ := by
          rw [integral_indicator₀ (hD.mono Measure.restrict_le_self),
            Measure.restrict_restrict₀ (hD.mono Measure.restrict_le_self)]
          simp
      _ = ∫ t in Ioc a b, 2⁻¹ * (1 + K t) ∂μ := by
          refine integral_congr_ae (ae_restrict_of_ae (hK.mono fun t ht ↦ ?_))
          rcases ht with h | h <;> simp [indicator_apply, h] <;> norm_num
      _ = 2⁻¹ * ((variationProcess X ⊥ b ω - variationProcess X ⊥ a ω) + (X b ω - X a ω)) := by
          rw [integral_const_mul, integral_add (integrableOn_const hfin) hKi, hint a b hab.le,
            setIntegral_const, hV.measureReal_stieltjesMeasureOfMono_Ioc
              (hX.isRightContinuous_variationProcess hc ⊥) hab.le, smul_eq_mul, mul_one]
      _ = _ := by simp only [posVariationProcess_apply]; ring
    rw [Measure.restrict_apply measurableSet_Ioc, inter_comm, ← h1, ofReal_measureReal
      (measure_ne_top_of_subset inter_subset_right hfin)]
  · exact Measure.restrict_le_self _ |>.trans (stieltjesMeasureOfMono_botSet _).le |>.antisymm
      zero_le

/-- **The negative variation from a sign.** Let `K` be a sign, with values `1` and `-1` almost
everywhere, which is a density of a real right-continuous path `X` of locally bounded variation for
its accumulated variation. Then the negative variation of the path is the restriction of its
variation to the complement of `{K = 1}`. -/
theorem stieltjesMeasureOfMono_negVariationProcess_eq_restrict {X : ι → Ω → ℝ}
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hc : IsRightContinuous (X · ω)) {K : ι → ℝ}
    (hKm : AEStronglyMeasurable K (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)))
    (hK : ∀ᵐ t ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω), K t = 1 ∨ K t = -1)
    (hint : ∀ s t, s ≤ t → ∫ u in Ioc s t, K u ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) =
      X t ω - X s ω) :
    stieltjesMeasureOfMono (negVariationProcess X · ω) =
      (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict {t | K t = 1}ᶜ := by
  have h := stieltjesMeasureOfMono_posVariationProcess_eq_restrict (X := -X) (ω := ω)
    (isometry_neg.lipschitzWith.comp_locallyBoundedVariationOn hX) hc.neg
    (K := -K) (by rw [variationProcess_neg]; exact hKm.neg)
    (by
      rw [variationProcess_neg]
      exact hK.mono fun t ht ↦ by rcases ht with h | h <;> simp [h])
    fun s t hst ↦ by
      simp only [variationProcess_neg, Pi.neg_apply, integral_neg, hint s t hst]
      ring
  rw [posVariationProcess_neg, variationProcess_neg] at h
  rw [h]
  refine Measure.restrict_congr_set (eventuallyEqSet_iff.2 (hK.mono fun t ht ↦ ?_))
  rcases ht with h | h <;> simp [h] <;> norm_num

end LocallyBoundedVariationOn
