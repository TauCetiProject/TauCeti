/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply

/-!
# The variation estimate for martingale transforms

For operator fields `z : Ω → E →L[𝕜] Y` and `v : ℤ → Ω → E →L[𝕜] Y` bounded by `L`, the transform
`T_n f = z (f a) + ∑_{a < j ≤ n} v j (f j - f (j - 1))` of `TauCeti.martingaleTransform` is
controlled on a window `[a, b]` by the variation of the path:

  `max_{a ≤ n ≤ b} ‖T_n f‖ ≤ L (‖f a‖ + ∑_{a < j ≤ b} ‖f j - f (j - 1)‖)`.

This needs no martingale property. It is the estimate used for the part of controlled variation
in a Davis decomposition `f = g + h`
(`TauCeti.MartingaleOnCover.exists_davis_decomposition_Icc`): the maximal function of the
transform of `f` is at most that of `g` plus `L` times the variation of `h`, and the latter has
`Lᵖ` seminorm at most `(p + 1)` times that of the maximal function of `f`. The good part `g` has
predictably bounded jumps and is handled by Burkholder's good-λ inequality.

The coefficient bounds are tested on each vector separately, with exceptional null sets that may
depend on the vector. They pass to the strongly measurable differences of the path by
`MeasureTheory.AEStronglyMeasurable.ae_norm_clm_apply_le_of_forall`.

## Main results

* `TauCeti.iSup_eNorm_martingaleTransform_le_mul`: the pathwise variation bound.
* `TauCeti.eLpNorm_iSup_eNorm_martingaleTransform_le_mul`: its `Lᵖ` form.
* `TauCeti.eLpNorm_iSup_eNorm_martingaleTransform_add_le`: the maximal function of the transform
  of `g + h` in `Lᵖ`, `1 ≤ p`, is at most that of `g` plus `L` times the variation of `h`.
* `TauCeti.aestronglyMeasurable_iSup_eNorm_martingaleTransform`: measurability of the maximal
  function of the transform over a window.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5, the proof of 3.5.4, pp. 232–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

section Field

variable {𝕜 : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {a b : ℤ} {f : ℤ → Ω → E}

/-- **Transforms of paths of bounded variation.** If the coefficients are bounded by `L` on the
starting value and on the differences in the window `(a, b]`, then throughout the window `[a, b]`
the transform is at most `L` times the variation of the path, including its starting value. -/
theorem iSup_eNorm_martingaleTransform_le_mul {L : ℝ≥0∞} {ω : Ω}
    (hz : ‖z ω (f a ω)‖ₑ ≤ L * ‖f a ω‖ₑ)
    (hv : ∀ j ∈ Ioc a b, ‖v j ω (f j ω - f (j - 1) ω)‖ₑ ≤ L * ‖f j ω - f (j - 1) ω‖ₑ) :
    ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ ≤
      L * (‖f a ω‖ₑ + ∑ j ∈ Ioc a b, ‖f j ω - f (j - 1) ω‖ₑ) := by
  refine iSup₂_le fun n hn ↦ ?_
  have hsub : Ioc a n ⊆ Ioc a b := Ioc_subset_Ioc_right (mem_Icc.1 hn).2
  rw [martingaleTransform_apply, mul_add, mul_sum]
  refine (eNorm_add_le _ _).trans (add_le_add hz ?_)
  exact (eNorm_sum_le _ _).trans ((sum_le_sum fun j hj ↦ hv j (hsub hj)).trans
    (sum_le_sum_of_subset hsub))

/-- The maximal function of the transform of `g + h` over a window is at most the sum of those of
`g` and of `h`. -/
private theorem iSup_eNorm_martingaleTransform_add_le {g h : ℤ → Ω → E} (ω : Ω) :
    ⨆ n ∈ Icc a b, ‖martingaleTransform z v a (g + h) n ω‖ₑ ≤
      (⨆ n ∈ Icc a b, ‖martingaleTransform z v a g n ω‖ₑ) +
        ⨆ n ∈ Icc a b, ‖martingaleTransform z v a h n ω‖ₑ := by
  refine iSup₂_le fun n hn ↦ ?_
  rw [martingaleTransform_add, Pi.add_apply]
  exact (eNorm_add_le _ _).trans (add_le_add
    (le_iSup₂ (f := fun n (_ : n ∈ Icc a b) ↦ ‖martingaleTransform z v a g n ω‖ₑ) n hn)
    (le_iSup₂ (f := fun n (_ : n ∈ Icc a b) ↦ ‖martingaleTransform z v a h n ω‖ₑ) n hn))

end Field

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y} {a b : ℤ} {f g h : ℤ → Ω → E}

/-- The maximal function of the transform over a window is almost everywhere strongly measurable
when the levels of the path in the window and the orbits of the coefficients are. -/
theorem aestronglyMeasurable_iSup_eNorm_martingaleTransform
    (hfa : AEStronglyMeasurable (f a) μ) (hf : ∀ j ∈ Ioc a b, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ j ∈ Ioc a b, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ) :
    AEStronglyMeasurable (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) μ := by
  have hf' := forall_mem_Ioc_sub_one (P := fun j ↦ AEStronglyMeasurable (f j) μ) hfa hf
  refine (AEMeasurable.iSup fun n ↦ AEMeasurable.iSup fun hn ↦ ?_).aestronglyMeasurable
  have hsub : Ioc a n ⊆ Ioc a b := Ioc_subset_Ioc_right (mem_Icc.1 hn).2
  rw [funext (martingaleTransform_apply z v a f n)]
  exact ((hfa.clm_apply_of_forall hz).add (Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦
    ((hf j (hsub hj)).sub (hf' j (hsub hj))).clm_apply_of_forall (hv j (hsub hj)))).eNorm

/-- **The variation estimate for martingale transforms.** Let the orbits `ω ↦ z ω x` and
`ω ↦ v j ω x`, `a < j ≤ b`, be almost everywhere strongly measurable and bounded by `L ‖x‖`
almost everywhere, with exceptional null sets that may depend on `x`. Then the maximal function
of the transform over the window `[a, b]` has `Lᵖ` seminorm at most `L` times that of the
variation `‖f a‖ + ∑_{a < j ≤ b} ‖f j - f (j - 1)‖` of the path. -/
theorem eLpNorm_iSup_eNorm_martingaleTransform_le_mul {p : ℝ≥0∞} {L : ℝ≥0}
    (hfa : AEStronglyMeasurable (f a) μ) (hf : ∀ j ∈ Ioc a b, AEStronglyMeasurable (f j) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ) (hzL : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ L * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hvL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) p μ ≤
      L * eLpNorm (fun ω ↦ ‖f a ω‖ₑ + ∑ j ∈ Ioc a b, ‖f j ω - f (j - 1) ω‖ₑ) p μ := by
  have hf' := forall_mem_Ioc_sub_one (P := fun j ↦ AEStronglyMeasurable (f j) μ) hfa hf
  have hdf (j : ℤ) (hj : j ∈ Ioc a b) : AEStronglyMeasurable (fun ω ↦ f j ω - f (j - 1) ω) μ :=
    (hf j hj).sub (hf' j hj)
  have hV : AEStronglyMeasurable
      (fun ω ↦ ‖f a ω‖ₑ + ∑ j ∈ Ioc a b, ‖f j ω - f (j - 1) ω‖ₑ) μ :=
    (hfa.eNorm.add (Finset.aemeasurable_fun_sum _ fun j hj ↦ (hdf j hj).eNorm)).aestronglyMeasurable
  rw [← eLpNorm_const_mul_ennreal hV]
  refine eLpNorm_mono_eNorm_ae (aestronglyMeasurable_iSup_eNorm_martingaleTransform hfa hf hz hv) ?_
  filter_upwards [hfa.ae_norm_clm_apply_le_of_forall (c := fun _ ↦ (L : ℝ)) hzL,
    (Filter.eventually_all_finset _).2 fun j hj ↦
      (hdf j hj).ae_norm_clm_apply_le_of_forall (c := fun _ ↦ (L : ℝ)) (hvL j hj)] with ω hzω hvω
  have hL {x : Y} {y : E} (h : ‖x‖ ≤ L * ‖y‖) : ‖x‖ₑ ≤ L * ‖y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul L.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  simp only [eNorm_eq_self]
  exact iSup_eNorm_martingaleTransform_le_mul (hL hzω) fun j hj ↦ hL (hvω j hj)

/-- **Transforms of a split path.** Under the coefficient bounds of
`TauCeti.eLpNorm_iSup_eNorm_martingaleTransform_le_mul`, for `1 ≤ p` the maximal function over the
window `[a, b]` of the transform of `g + h` has `Lᵖ` seminorm at most that of the transform of `g`
plus `L` times that of the variation `‖h a‖ + ∑_{a < j ≤ b} ‖h j - h (j - 1)‖` of `h`. -/
theorem eLpNorm_iSup_eNorm_martingaleTransform_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {L : ℝ≥0}
    (hga : AEStronglyMeasurable (g a) μ) (hg : ∀ j ∈ Ioc a b, AEStronglyMeasurable (g j) μ)
    (hha : AEStronglyMeasurable (h a) μ) (hh : ∀ j ∈ Ioc a b, AEStronglyMeasurable (h j) μ)
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ) (hzL : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ L * ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, AEStronglyMeasurable (fun ω ↦ v j ω x) μ)
    (hvL : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ L * ‖x‖) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a (g + h) n ω‖ₑ) p μ ≤
      eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a g n ω‖ₑ) p μ +
        L * eLpNorm (fun ω ↦ ‖h a ω‖ₑ + ∑ j ∈ Ioc a b, ‖h j ω - h (j - 1) ω‖ₑ) p μ := by
  calc _ ≤ eLpNorm ((fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a g n ω‖ₑ) +
          fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a h n ω‖ₑ) p μ :=
        eLpNorm_mono_eNorm_ae (aestronglyMeasurable_iSup_eNorm_martingaleTransform (f := g + h)
          (hga.add hha) (fun j hj ↦ (hg j hj).add (hh j hj)) hz hv) (Filter.Eventually.of_forall
            fun ω ↦ by
              simpa only [eNorm_eq_self, Pi.add_apply] using
                iSup_eNorm_martingaleTransform_add_le ω)
    _ ≤ _ := (eLpNorm_add_le hp).trans (add_le_add_right
        (eLpNorm_iSup_eNorm_martingaleTransform_le_mul hha hh hz hzL hv hvL) _)

end NormedField

end TauCeti
