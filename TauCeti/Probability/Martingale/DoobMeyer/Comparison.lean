/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Doleans
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.Stieltjes.Convex
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.MonotoneAE

/-!
# The comparison principle for predictable increasing processes

Let `A` and `B` be processes with nondecreasing right-continuous paths and integrable increments,
such that `B - A` is predictable, for instance because `A` and `B` are. If
`E[1_F (A t - A s)] ≤ E[1_F (B t - B s)]` for all times `s ≤ t` and all events `F` known at time
`s`, then almost surely `A t - A s ≤ B t - B s` for all `s ≤ t`: the inequality between expected
increments holds path by path. The hypothesis says that the Doléans measures of `A` and `B` are
ordered on the predictable σ-algebra, or that `B - A` is a submartingale if it is integrable. When
it is stated with the Doléans measures, only the increments of `A` have to be integrable.

Typically `A` is the predictable quadratic variation of a square-integrable martingale `Y`, for
which `E[1_F (A t - A s)] = E[1_F ‖Y t - Y s‖²]`. A predictable increasing process `B` which
controls the squared increments of `Y` in expectation then controls the increments of its quadratic
variation path by path. For instance, if `Y` is a stochastic integral `∫ V dM`, such bounds follow
from the Itô isometry.

The inner product of the space of values of `Y` is needed: it makes `E[1_F ‖Y t - Y s‖²]` the
increment of `E[1_F ‖Y‖²]`. In `ℝ²` with the `ℓ¹` norm the statement fails for the martingale with
`Y 0 = (1, 0)` and `Y 1 = (1, ε)`, where `ε = ±1` with probability `1/2`. There `‖Y‖²` increases
from `1` to `4`, but `‖Y 1 - Y 0‖² = 1`.

The time index is any linear order with a bottom element, a second-countable order topology and
compact closed intervals. It may have gaps, as `ℕ` does, and it may have a last element. The measure
is assumed s-finite in the results on Doléans measures, and the filtration σ-finite in the
submartingale and martingale forms. The filtration need not be right-continuous nor complete.

## Main results

* `MeasureTheory.IsStronglyPredictable.ae_monotone_sub_of_trim_doleansMeasureOfMono_le`: if the
  Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra, then `B - A` is
  almost surely nondecreasing. The converse holds as well
  (`MeasureTheory.IsStronglyPredictable.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le`).
* `MeasureTheory.Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub`: a predictable
  submartingale `B - A` is almost surely nondecreasing.
* `MeasureTheory.Submartingale.ae_abs_sub_le_of_isStronglyPredictable`: if `B + C` and `B - C` are
  submartingales, where `B` and `C` are predictable, `B` has nondecreasing right-continuous paths
  and `C` is the difference of two processes with such paths, one of them with integrable
  increments, then almost surely `|C t - C s| ≤ B t - B s` for all `s ≤ t`.
* `MeasureTheory.Martingale.ae_monotone_sub_of_setIntegral_norm_sub_sq_le`: let `Y` be a
  square-integrable martingale such that `‖Y‖² - A` is a martingale, where `A` and `K` have
  nondecreasing right-continuous paths, `K` has integrable increments and `K - A` is predictable. If
  `E[1_F ‖Y t - Y s‖²] ≤ E[1_F (K t - K s)]` for all `s ≤ t` and `F` known at time `s`, then `K - A`
  is almost surely nondecreasing. In
  `MeasureTheory.Martingale.ae_monotone_sub_of_setLIntegral_eNorm_sub_sq_le`, the right side of the
  assumption is the mass of `(s, t] × F` for the Doléans measure of `K`.

## Proof

Fix `a ≤ b` and let `N t = (A - B) t - (A - B) a`. Let `f ≥ 0` be a convex function of class `C¹`
which vanishes at `0`, is positive on `(0, ∞)` and has a bounded nonnegative derivative. By the
convexity inequality for Stieltjes measures
(`ConvexOn.ofReal_add_setLIntegral_deriv_stieltjesMeasureOfMono_le`),

`f (N b) + ∫_{(a, b]} f' (N s) dB(s) ≤ ∫_{(a, b]} f' (N s) dA(s)`.

The process `f' (N)` is bounded, nonnegative and predictable on `(a, b]`. The expectation of the
right side is therefore finite, and at most the one of the integral for `dB` if the Doléans measures
are ordered. Hence `f (N b) = 0` almost surely, that is, `N b ≤ 0`. Right-continuity then gives the
inequalities at all times simultaneously.

If `A` and `B` are both predictable, the usual proof writes `A - A ⊥` as the integral with respect
to `B` of a predictable density with values in `[0, 1]`. Here only `B - A` needs to be predictable,
and neither densities nor the uniqueness of the Doob–Meyer decomposition are used; the latter is a
consequence of the comparison principle, applied in both directions.

## Provenance

The proof for two fixed times is a one-sided version of the proof of the uniqueness of the
Doob–Meyer decomposition in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyerUniqueness.lean` by Rémy Degenne, declaration
`ae_eq_top_of_martingale_sub`. There the test function is even and bounded, and an exact increment
formula replaces the convexity inequality.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §13 and §18.
* J. Jacod, A. N. Shiryaev, *Limit theorems for stochastic processes*, Springer, 2003, Chapter I,
  §3.
-/

public section

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

variable [SecondCountableTopology ι] [CompactIccSpace ι]

section Doleans

variable [MeasurableSpace ι] [BorelSpace ι] [SFinite P]

omit [OrderBot ι] [SFinite P] in
/-- The convexity inequality for Stieltjes measures along the paths `u` and `v` of `A` and `B`, for
the increments of `u - v` from time `a` on. -/
private lemma ofReal_add_setLIntegral_deriv_sub_sub_le {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hf_C1 : ContDiff ℝ 1 f) (hf_mono : Monotone f) (hf_zero : f 0 = 0) (hf_nonneg : ∀ x, 0 ≤ f x)
    {u v : ι → ℝ} (hu : Monotone u) (hu_rc : IsRightContinuous u) (hv : Monotone v)
    (hv_rc : IsRightContinuous v) {a b : ι} (hab : a ≤ b) :
    ENNReal.ofReal (f ((u b - v b) - (u a - v a)))
        + ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f ((u t - v t) - (u a - v a)))
          ∂stieltjesMeasureOfMono v
      ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f ((u t - v t) - (u a - v a)))
          ∂stieltjesMeasureOfMono u := by
  have h := hf.ofReal_add_setLIntegral_deriv_stieltjesMeasureOfMono_le hf_C1 hf_mono hf_nonneg hu
    hu_rc (b := fun t ↦ v t - (v a - u a)) (fun _ _ hst ↦ sub_le_sub_right (hv hst) _)
    (hv_rc.sub .const) hab
  have h_arg (t : ι) : u t - (v t - (v a - u a)) = (u t - v t) - (u a - v a) := by ring
  simpa only [h_arg, sub_self, hf_zero, ENNReal.ofReal_zero, zero_add,
    stieltjesMeasureOfMono_sub_const] using h

/-- The comparison principle for two fixed times `a ≤ b`. -/
private lemma IsStronglyPredictable.ae_sub_le_sub_of_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod) {a b : ι} (hab : a ≤ b)
    (hA_int : Integrable (fun ω ↦ A b ω - A a ω) P) :
    ∀ᵐ ω ∂P, B a ω - A a ω ≤ B b ω - A b ω := by
  have hB (t : ι) : Measurable (B t) := ((hBA_pred.stronglyAdapted.stronglyMeasurable_iff_of_sub
    t).2 (hA t).stronglyMeasurable).measurable
  have hA_meas := measurable_stieltjesMeasureOfMono hA hA_mono hA_rc
  have hB_meas := measurable_stieltjesMeasureOfMono hB hB_mono hB_rc
  obtain ⟨f, hf_conv, hf_C1, hf_deriv, hf_zero, hf_deriv_zero, hf_nonneg, hf_pos⟩ :=
    exists_convexOn_contDiff_deriv_mem_Icc
  -- `N` is the increment of `A - B` from time `a` on, and the integrand is `f' (N)` on `(a, b]`
  let N (t : ι) (ω : Ω) : ℝ := (A - B) t ω - (A - B) a ω
  have hH : IsStronglyPredictable 𝓕 fun t ω ↦ (Ioc a b).indicator (fun s ↦ deriv f (N s ω)) t :=
    IsStronglyPredictable.indicator_Ioc_comp_sub
      (by simpa only [Pi.sub_def, Pi.sub_apply, neg_sub] using hBA_pred.neg)
      hf_C1.continuous_deriv_one hf_deriv_zero a b
  have hle := Measure.lintegral_lintegral_stieltjesMeasureOfMono_le_of_trim_le (P := P)
    (H := fun t ω ↦ ENNReal.ofReal ((Ioc a b).indicator (fun s ↦ deriv f (N s ω)) t))
    𝓕.predictable_le_prod h hA_meas hB_meas hH.stronglyMeasurable_uncurry.measurable.ennreal_ofReal
  have h_ind (ω : Ω) (t : ι) : ENNReal.ofReal ((Ioc a b).indicator (fun s ↦ deriv f (N s ω)) t)
      = (Ioc a b).indicator (fun s ↦ ENNReal.ofReal (deriv f (N s ω))) t := by
    by_cases ht : t ∈ Ioc a b <;> simp [ht]
  simp only [h_ind, lintegral_indicator measurableSet_Ioc] at hle
  -- the integral for `dA` has a finite expectation, because `f' ≤ 1`
  have hfin : ∫⁻ ω, ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f (N t ω))
      ∂stieltjesMeasureOfMono (A · ω) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ((Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hA hA_mono
      hA_rc hab).1 hA_int) ?_
    rw [Measure.doleansMeasureOfMono_prod hA_meas measurableSet_Ioc .univ, setLIntegral_univ]
    refine lintegral_mono fun ω ↦ ?_
    rw [← setLIntegral_one]
    exact lintegral_mono fun t ↦ ENNReal.ofReal_le_one.2 (hf_deriv _).2
  -- integrate the pathwise inequality
  have hpath (ω : Ω) : ENNReal.ofReal (f (N b ω))
        + ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f (N t ω)) ∂stieltjesMeasureOfMono (B · ω)
      ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (deriv f (N t ω)) ∂stieltjesMeasureOfMono (A · ω) :=
    ofReal_add_setLIntegral_deriv_sub_sub_le hf_conv hf_C1
      (monotone_of_deriv_nonneg hf_C1.differentiable_one fun x ↦ (hf_deriv x).1) hf_zero hf_nonneg
      (hA_mono ω) (hA_rc ω) (hB_mono ω) (hB_rc ω) hab
  have hf_meas : Measurable fun ω ↦ ENNReal.ofReal (f (N b ω)) :=
    (hf_C1.continuous.measurable.comp
      (((hA b).sub (hB b)).sub ((hA a).sub (hB a)))).ennreal_ofReal
  have hsum := lintegral_mono (μ := P) hpath
  rw [lintegral_add_left hf_meas] at hsum
  have hzero : ∫⁻ ω, ENNReal.ofReal (f (N b ω)) ∂P = 0 :=
    nonpos_iff_eq_zero.1 <| ENNReal.le_of_add_le_add_right
      (ne_top_of_le_ne_top hfin (le_add_self.trans hsum))
      ((hsum.trans hle).trans_eq (zero_add _).symm)
  filter_upwards [(lintegral_eq_zero_iff hf_meas).1 hzero] with ω hω
  have hN : N b ω ≤ 0 := not_lt.1 fun hpos ↦ (hf_pos _ hpos).not_ge (ENNReal.ofReal_eq_zero.1 hω)
  simp only [N, Pi.sub_apply] at hN
  linarith

/-- **Comparison principle for predictable increasing processes.** Let `A` and `B` have
nondecreasing right-continuous paths, where the increments `A t - A ⊥` are integrable, and suppose
that `B - A` is predictable. If the Doléans measure of `A` is at most the one of `B` on the
predictable σ-algebra, then almost surely the path of `B - A` is nondecreasing. -/
theorem IsStronglyPredictable.ae_monotone_sub_of_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω :=
  Probability.ae_monotone_of_ae_le_of_isRightContinuous
    (fun s t hst ↦ hBA_pred.ae_sub_le_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hB_mono
      hB_rc h hst ((hA_int t).sub_of_integrable_sub_right (hA_int s)))
    (ae_of_all _ fun ω ↦ (hB_rc ω).sub (hA_rc ω))

/-- Let `A` and `B` have nondecreasing right-continuous paths, where the increments `A t - A ⊥` are
integrable, and suppose that `B - A` is predictable. Then `B - A` is almost surely nondecreasing if
and only if the Doléans measure of `A` is at most the one of `B` on the predictable σ-algebra. -/
theorem IsStronglyPredictable.ae_monotone_sub_iff_trim_doleansMeasureOfMono_le
    (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    (∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω) ↔
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  have hB (t : ι) : Measurable (B t) := ((hBA_pred.stronglyAdapted.stronglyMeasurable_iff_of_sub
    t).2 (hA t).stronglyMeasurable).measurable
  exact ⟨fun h ↦ trim_mono _ (Measure.doleansMeasureOfMono_le_of_ae_monotone_sub hA_mono hA_rc hB
      hB_mono hB_rc h),
    hBA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hB_mono hB_rc⟩

end Doleans

/-- A predictable submartingale `B - A` for a σ-finite filtration, where `A` and `B` have
nondecreasing right-continuous paths, `B` is measurable at each time and the increments `B t - B ⊥`
are integrable, is almost surely nondecreasing. -/
theorem Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub [SigmaFiniteFiltration P 𝓕]
    (hBA : Submartingale (B - A) 𝓕 P) (hBA_pred : IsStronglyPredictable 𝓕 (B - A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  borelize ι
  have hA (t : ι) : Measurable (A t) := ((hBA.stronglyAdapted.stronglyMeasurable_iff_of_sub
    t).1 (hB t).stronglyMeasurable).measurable
  have hA_int (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P :=
    (hB_int t).sub_of_integrable_sub (hBA.integrable ⊥) (hBA.integrable t)
  exact hBA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hB_mono
    hB_rc (hBA.trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono hB_rc hB_int)

/-- **Domination of the increments of a predictable process of finite variation.** Let `B`, `C₁` and
`C₂` have nondecreasing right-continuous paths, let the increments `C₁ t - C₁ ⊥` be integrable, and
let `B` and `C₁ - C₂` be predictable. If `B + (C₁ - C₂)` and `B - (C₁ - C₂)` are submartingales,
then almost surely the increments of `B` dominate the absolute values of those of `C₁ - C₂`. -/
theorem Submartingale.ae_abs_sub_le_of_isStronglyPredictable [SigmaFiniteFiltration P 𝓕]
    {C₁ C₂ : ι → Ω → ℝ} (h_add : Submartingale (B + (C₁ - C₂)) 𝓕 P)
    (h_sub : Submartingale (B - (C₁ - C₂)) 𝓕 P) (hB : IsStronglyPredictable 𝓕 B)
    (hC : IsStronglyPredictable 𝓕 (C₁ - C₂))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hC₁ : ∀ t, Measurable (C₁ t)) (hC₁_mono : ∀ ω, Monotone (C₁ · ω))
    (hC₁_rc : ∀ ω, IsRightContinuous (C₁ · ω))
    (hC₁_int : ∀ t, Integrable (fun ω ↦ C₁ t ω - C₁ ⊥ ω) P)
    (hC₂_mono : ∀ ω, Monotone (C₂ · ω)) (hC₂_rc : ∀ ω, IsRightContinuous (C₂ · ω)) :
    ∀ᵐ ω ∂P, ∀ ⦃s t⦄, s ≤ t → |(C₁ - C₂) t ω - (C₁ - C₂) s ω| ≤ B t ω - B s ω := by
  borelize ι
  have hB_meas (t : ι) : Measurable (B t) := ((hB.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hC₂ (t : ι) : Measurable (C₂ t) := ((hC.stronglyAdapted.stronglyMeasurable_iff_of_sub
    t).1 (hC₁ t).stronglyMeasurable).measurable
  -- `B` and `C₁ - C₂` are the half sum and the half difference of the two submartingales
  have hB_int (t : ι) : Integrable (B t) P :=
    (((h_add.integrable t).add (h_sub.integrable t)).const_mul 2⁻¹).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hC_int (t : ι) : Integrable ((C₁ - C₂) t) P :=
    (((h_add.integrable t).sub (h_sub.integrable t)).const_mul 2⁻¹).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hC₂_int (t : ι) : Integrable (fun ω ↦ C₂ t ω - C₂ ⊥ ω) P :=
    (hC₁_int t).sub_of_integrable_sub (hC_int ⊥) (hC_int t)
  have h_int {X : ι → Ω → ℝ} (hX : ∀ t, Integrable (fun ω ↦ X t ω - X ⊥ ω) P) (t : ι) :
      Integrable (fun ω ↦ (B + X) t ω - (B + X) ⊥ ω) P :=
    (((hB_int t).sub (hB_int ⊥)).add (hX t)).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have h₁ : B + C₂ - C₁ = B - (C₁ - C₂) := by abel
  have h₂ : B + C₁ - C₂ = B + (C₁ - C₂) := by abel
  have hm₁ := Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕)
    (A := C₁) (B := B + C₂) (h₁ ▸ h_sub) (h₁ ▸ hB.sub hC) hC₁_mono hC₁_rc
    (fun t ↦ (hB_meas t).add (hC₂ t)) (fun ω ↦ (hB_mono ω).add (hC₂_mono ω))
    (fun ω ↦ (hB_rc ω).add (hC₂_rc ω)) (h_int hC₂_int)
  have hm₂ := Submartingale.ae_monotone_sub_of_isStronglyPredictable_sub (P := P) (𝓕 := 𝓕)
    (A := C₂) (B := B + C₁) (h₂ ▸ h_add) (h₂ ▸ hB.add hC) hC₂_mono hC₂_rc
    (fun t ↦ (hB_meas t).add (hC₁ t)) (fun ω ↦ (hB_mono ω).add (hC₁_mono ω))
    (fun ω ↦ (hB_rc ω).add (hC₁_rc ω)) (h_int hC₁_int)
  filter_upwards [hm₁, hm₂] with ω hω₁ hω₂ s t hst
  have h₁ := hω₁ hst
  have h₂ := hω₂ hst
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

/-- **Comparison principle for square-integrable martingales, for the Doléans measure.** Let `Y` be
a square-integrable martingale with values in a Hilbert space, for a σ-finite filtration. Let `A`
and `K` have nondecreasing right-continuous paths, with `‖Y‖² - A` a martingale, `K - A` predictable
and the increments `K t - K ⊥` integrable. If `E[1_F ‖Y t - Y s‖²]` is at most the mass of
`(s, t] × F` for the Doléans measure of `K`, for all times `s ≤ t` and all events `F` known at time
`s`, then `K - A` is almost surely nondecreasing. -/
theorem Martingale.ae_monotone_sub_of_setLIntegral_eNorm_sub_sq_le [MeasurableSpace ι]
    [BorelSpace ι] [SigmaFiniteFiltration P 𝓕]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : ι → Ω → E} {K : ι → Ω → ℝ} (hY : Martingale Y 𝓕 P) (hY_sq : ∀ t, MemLp (Y t) 2 P)
    (hYA : Martingale (fun t ω ↦ ‖Y t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hKA_pred : IsStronglyPredictable 𝓕 (K - A)) (hK_mono : ∀ ω, Monotone (K · ω))
    (hK_rc : ∀ ω, IsRightContinuous (K · ω))
    (hK_int : ∀ t, Integrable (fun ω ↦ K t ω - K ⊥ ω) P)
    (h : ∀ ⦃s t : ι⦄, s ≤ t → ∀ ⦃F : Set Ω⦄, MeasurableSet[𝓕 s] F →
      ∫⁻ ω in F, ‖Y t ω - Y s ω‖ₑ ^ 2 ∂P ≤ P.doleansMeasureOfMono K (Ioc s t ×ˢ F)) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ K t ω - A t ω := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA_int (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P :=
    ((hY_sq t).norm.integrable_sq.sub (hY_sq ⊥).norm.integrable_sq).sub_of_integrable_sub
      (hYA.integrable ⊥) (hYA.integrable t)
  have hA (t : ι) : Measurable (A t) := (hYA.stronglyMeasurable_of_sub
    (fun t ↦ ((hY.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hK (t : ι) : Measurable (K t) := ((hKA_pred.stronglyAdapted.stronglyMeasurable_iff_of_sub
    t).2 (hA t).stronglyMeasurable).measurable
  refine hKA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hK_mono
    hK_rc <| Measure.trim_doleansMeasureOfMono_le_of_forall_Ioc_prod
      (fun t ↦ (Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hK hK_mono hK_rc bot_le).1
        (hK_int t)) fun s t hst F hF ↦ ?_
  rw [hY.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hYA hA_mono hA_rc hst (hY_sq t) hF]
  exact h hst hF

/-- **Comparison principle for square-integrable martingales.** Let `Y` be a square-integrable
martingale with values in a Hilbert space, for a σ-finite filtration, and `A` a process with
nondecreasing right-continuous paths such that `‖Y‖² - A` is a martingale. Let `K` have
nondecreasing right-continuous paths and integrable increments `K t - K ⊥`, and suppose that `K - A`
is predictable. If
`E[1_F ‖Y t - Y s‖²] ≤ E[1_F (K t - K s)]` for all times `s ≤ t` and all events `F` known at time
`s`, then `K - A` is almost surely nondecreasing. -/
theorem Martingale.ae_monotone_sub_of_setIntegral_norm_sub_sq_le [SigmaFiniteFiltration P 𝓕]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y : ι → Ω → E} {K : ι → Ω → ℝ} (hY : Martingale Y 𝓕 P) (hY_sq : ∀ t, MemLp (Y t) 2 P)
    (hYA : Martingale (fun t ω ↦ ‖Y t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hKA_pred : IsStronglyPredictable 𝓕 (K - A)) (hK_mono : ∀ ω, Monotone (K · ω))
    (hK_rc : ∀ ω, IsRightContinuous (K · ω))
    (hK_int : ∀ t, Integrable (fun ω ↦ K t ω - K ⊥ ω) P)
    (h : ∀ ⦃s t : ι⦄, s ≤ t → ∀ ⦃F : Set Ω⦄, MeasurableSet[𝓕 s] F →
      ∫ ω in F, ‖Y t ω - Y s ω‖ ^ 2 ∂P ≤ ∫ ω in F, (K t ω - K s ω) ∂P) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ K t ω - A t ω := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  borelize ι
  have hA_int (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P :=
    ((hY_sq t).norm.integrable_sq.sub (hY_sq ⊥).norm.integrable_sq).sub_of_integrable_sub
      (hYA.integrable ⊥) (hYA.integrable t)
  have hA (t : ι) : Measurable (A t) := (hYA.stronglyMeasurable_of_sub
    (fun t ↦ ((hY.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hK (t : ι) : Measurable (K t) := ((hKA_pred.stronglyAdapted.stronglyMeasurable_iff_of_sub
    t).2 (hA t).stronglyMeasurable).measurable
  refine hKA_pred.ae_monotone_sub_of_trim_doleansMeasureOfMono_le hA hA_mono hA_rc hA_int hK_mono
    hK_rc <| (Measure.trim_doleansMeasureOfMono_le_iff_setIntegral_le hA hA_mono hA_rc hA_int hK
      hK_mono hK_rc hK_int).2 fun s t hst F hF ↦ ?_
  exact (hY.setIntegral_sub_eq_setIntegral_norm_sub_sq hYA hst (hY_sq t) hF).trans_le (h hst hF)

end MeasureTheory
