/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Concentration.EntropyMethod.Transportation
import TauCeti.Probability.Moments.Basic

/-!
# The transportation inequality `T₁` and the Bobkov–Götze theorem

A probability measure `μ` on a metric space satisfies the transportation inequality `T₁(C)` when
`W₁(ν, μ) ≤ √(2 C D(ν ‖ μ))` for every probability measure `ν`: the `1`-Wasserstein distance to
`μ` is controlled by the relative entropy. The Bobkov–Götze theorem identifies this with a
concentration property: `T₁(C)` holds exactly when every `1`-Lipschitz function is sub-Gaussian
about its mean with variance proxy `C`.

By Kantorovich–Rubinstein duality `T₁(C)` says that `E_ν f - E_μ f ≤ √(2 C D(ν ‖ μ))` for every
`1`-Lipschitz `f`, and by the transportation lemma
`TauCeti.hasSubgammaMGF_zero_iff_forall_klDiv` this is the one-sided sub-Gaussian bound for `f`;
applied to `f` and to `-f` it gives the two-sided bound. The implication from `T₁(C)` uses the
weak half of the duality only and holds on every extended pseudometric space with any measurable
structure. The converse uses the duality theorem `TauCeti.wassersteinEDist_one_eq_iSup`, which
needs both measures to have a finite first moment; for `ν` of finite relative entropy this follows
from the exponential integrability of the distance function under `μ`.

## Main definitions

* `TauCeti.SatisfiesT1`: the transportation inequality `T₁(C)`, stated as
  `W₁(ν, μ)² ≤ 2 C D(ν ‖ μ)` in `ℝ≥0∞` for the probability measures `ν` of finite relative
  entropy.

## Main results

* `TauCeti.satisfiesT1_iff`: the Bobkov–Götze theorem.
* `TauCeti.SatisfiesT1.hasSubgaussianMGF`: under `T₁(C)`, integrable `1`-Lipschitz functions are
  sub-Gaussian about their mean, on any extended pseudometric space.
* `TauCeti.satisfiesT1_iff_le_sqrt`: the square root form of `T₁(C)`.
* `TauCeti.integrable_of_integrable_exp_of_klDiv_ne_top`: a nonnegative function with an
  exponential moment under `μ` is integrable under every probability measure of finite relative
  entropy with respect to `μ`.

## References

* S. G. Bobkov and F. Götze, *Exponential integrability and transportation cost related to
  logarithmic Sobolev inequalities*, J. Funct. Anal. 163 (1999), 1–28.
* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University (2016),
  Theorem 4.8.
* M. Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society (2001),
  Proposition 6.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped NNReal ENNReal Topology

namespace TauCeti

section Integrability

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- **Finite relative entropy preserves integrability under an exponential moment.** If
`exp f` is integrable with respect to a probability measure `μ`, then a function `f` that is
almost everywhere nonnegative for a probability measure `ν` of finite relative entropy with
respect to `μ` is `ν`-integrable. By the Donsker–Varadhan inequality the truncations satisfy
`∫ min f n ∂ν ≤ D(ν ‖ μ) + log ∫ exp f ∂μ`. -/
theorem integrable_of_integrable_exp_of_klDiv_ne_top [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : 0 ≤ᵐ[ν] f)
    (hef : Integrable (fun x ↦ exp (f x)) μ) (hν : klDiv ν μ ≠ ∞) : Integrable f ν := by
  have hac : ν ≪ μ := (klDiv_ne_top_iff.1 hν).1
  have hfμ : AEMeasurable f μ := by
    simpa only [log_exp] using hef.aemeasurable.log
  have hfν : AEMeasurable f ν := hfμ.mono_ac hac
  set B := (klDiv ν μ).toReal + log (∫ x, exp (f x) ∂μ)
  have hin (n : ℕ) : Integrable (fun x ↦ min (f x) n) ν :=
    .of_mem_Icc 0 n (hfν.min aemeasurable_const) <| by
      filter_upwards [hf] with x hx using ⟨le_min hx n.cast_nonneg, min_le_right _ _⟩
  have hbound (n : ℕ) : ∫ x, min (f x) n ∂ν ≤ B := by
    have hen : Integrable (fun x ↦ exp (min (f x) n)) μ :=
      hef.mono' (hfμ.min aemeasurable_const).exp.aestronglyMeasurable <| ae_of_all _ fun x ↦ by
        rw [norm_of_nonneg (exp_nonneg _)]
        exact exp_le_exp.2 (min_le_left _ _)
    have h := (ENNReal.ofReal_le_iff_le_toReal hν).1
      (ofReal_integral_sub_log_integral_exp_le_klDiv (hin n) hen)
    have := log_le_log (integral_exp_pos hen)
      (integral_mono hen hef fun x ↦ exp_le_exp.2 (min_le_left _ _))
    linarith
  have hconv := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hin n).aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun x n m hnm ↦ ENNReal.ofReal_le_ofReal
      (min_le_min_left _ (Nat.cast_le.2 hnm)))
    (ae_of_all _ fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp <|
      tendsto_const_nhds.congr' <| by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (eventually_ge_atTop (f x))] with n hn using (min_eq_left hn).symm)
  have hb : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal B :=
    le_of_tendsto hconv (Eventually.of_forall fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hin n) (by
        filter_upwards [hf] with x hx using le_min hx n.cast_nonneg)]
      exact ENNReal.ofReal_le_ofReal (hbound n))
  exact ⟨hfν.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hf).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩

end Integrability

variable {X : Type*}

/-- A measure `μ` satisfies the **transportation inequality** `T₁(C)` when
`W₁(ν, μ)² ≤ 2 C D(ν ‖ μ)` for every probability measure `ν` of finite relative entropy with
respect to `μ`, with `W₁` the `1`-Wasserstein distance and all quantities in `ℝ≥0∞`.

For `C > 0` the restriction to finite relative entropy changes nothing, since the right side is
`∞` otherwise. For `C = 0` it keeps the inequality meaningful: in `ℝ≥0∞`, `2 * 0 * ∞ = 0`, so
without it `T₁(0)` would demand `W₁(ν, μ) = 0` for every `ν`, the singular ones included. -/
def SatisfiesT1 [PseudoEMetricSpace X] [MeasurableSpace X] (μ : Measure X) (C : ℝ≥0) : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
    wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ

/-- The transportation inequality `T₁(C)`, unfolded. -/
theorem satisfiesT1_def [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0} :
    SatisfiesT1 μ C ↔ ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ :=
  Iff.rfl

/-- The transportation inequality `T₁(C)` implies `T₁(C')` for `C ≤ C'`. -/
theorem SatisfiesT1.mono [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C C' : ℝ≥0}
    (h : SatisfiesT1 μ C) (hC : C ≤ C') : SatisfiesT1 μ C' := fun ν hν hfin ↦
  (h ν hν hfin).trans (by gcongr)

section
variable [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0}

/-- The transportation inequality `T₁(C)` in square root form:
`W₁(ν, μ) ≤ √(2 C D(ν ‖ μ))` for every probability measure `ν` of finite relative entropy. -/
theorem satisfiesT1_iff_le_sqrt :
    SatisfiesT1 μ C ↔ ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 1 ν μ ≤ ENNReal.ofReal √(2 * C * (klDiv ν μ).toReal) := by
  refine forall₃_congr fun ν _ hν ↦ ?_
  have h2 : 2 * (C : ℝ≥0∞) * klDiv ν μ = ENNReal.ofReal √(2 * C * (klDiv ν μ).toReal) ^ 2 := by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_toReal hν, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  rw [h2, ENNReal.pow_le_pow_left_iff two_ne_zero]

/-- Under `T₁(C)`, a change of measure of finite relative entropy increases the mean of a
`1`-Lipschitz function integrable under both measures by at most `√(2 C D(ν ‖ μ))`. This is the
weak half of Kantorovich–Rubinstein duality, and needs no measurability of the distance. -/
theorem SatisfiesT1.integral_sub_le_sqrt_klDiv (h : SatisfiesT1 μ C) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfμ : Integrable f μ) {ν : Measure X} [IsProbabilityMeasure ν]
    (hfν : Integrable f ν) (hν : klDiv ν μ ≠ ∞) :
    ∫ x, f x ∂ν - ∫ x, f x ∂μ ≤ √(2 * (C : ℝ) * (klDiv ν μ).toReal) := by
  have h1 := (ofReal_integral_sub_integral_le_wassersteinEDist_one hf hfν hfμ).trans
    (satisfiesT1_iff_le_sqrt.1 h ν inferInstance hν)
  exact (ENNReal.ofReal_le_ofReal_iff (sqrt_nonneg _)).1 h1

/-- Under `T₁(C)`, a `μ`-integrable `1`-Lipschitz function is sub-Gaussian on the right about its
mean, with variance proxy `C`. -/
theorem SatisfiesT1.hasSubgammaMGF [IsProbabilityMeasure μ] (h : SatisfiesT1 μ C) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfμ : Integrable f μ) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂μ) C 0 μ :=
  (hasSubgammaMGF_zero_iff_forall_klDiv hfμ).2 fun _ _ hν hfν ↦
    h.integral_sub_le_sqrt_klDiv hf hfμ hfν hν

/-- Under `T₁(C)`, a `μ`-integrable `1`-Lipschitz function is sub-Gaussian about its mean with
variance proxy `C`. This direction of the Bobkov–Götze theorem needs neither strong duality nor
any assumption on the space. -/
theorem SatisfiesT1.hasSubgaussianMGF [IsProbabilityMeasure μ] (h : SatisfiesT1 μ C) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfμ : Integrable f μ) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) C μ := by
  refine hasSubgaussianMGF_iff_hasSubgammaMGF.2 ⟨h.hasSubgammaMGF hf hfμ,
    (h.hasSubgammaMGF (f := fun x ↦ -f x) hf.neg hfμ.neg).congr (ae_of_all _ fun x ↦ ?_)⟩
  simp only [integral_neg, Pi.neg_apply]
  ring

end

/-- **The Bobkov–Götze theorem.** On a second-countable pseudometric space whose measurable
structure is standard Borel and contains the open sets, a probability measure `μ` with finite
first moment satisfies the transportation inequality `T₁(C)` exactly when every `1`-Lipschitz
function is sub-Gaussian about its mean with variance proxy `C`. -/
theorem satisfiesT1_iff [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 1 μ) (C : ℝ≥0) :
    SatisfiesT1 μ C ↔
      ∀ f : X → ℝ, LipschitzWith 1 f → HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) C μ := by
  refine ⟨fun h f hf ↦ h.hasSubgaussianMGF hf (hμ.integrable_of_lipschitzWith hf),
    fun h ↦ satisfiesT1_iff_le_sqrt.2 fun ν _ hν ↦ ?_⟩
  obtain ⟨x₀, -⟩ := hasFiniteMoment_def.1 hμ
  have hd : LipschitzWith 1 fun x ↦ dist x x₀ := LipschitzWith.dist_left x₀
  have hνm : HasFiniteMoment 1 ν := by
    have he : Integrable (fun x ↦ exp (dist x x₀)) μ :=
      (integrable_exp_mul_sub_const_iff (t := 1) (c := ∫ y, dist y x₀ ∂μ)).1
        ((h _ hd).integrable_exp_mul 1) |>.congr (ae_of_all _ fun x ↦ by simp only [one_mul])
    exact hasFiniteMoment_def.2 ⟨x₀, memLp_dist_iff_memLp_edist.1 (memLp_one_iff_integrable.2
      (integrable_of_integrable_exp_of_klDiv_ne_top (ae_of_all _ fun x ↦ dist_nonneg) he hν))⟩
  rw [wassersteinEDist_one_eq_iSup hνm hμ]
  exact iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal <|
    (h f hf).hasSubgammaMGF.integral_sub_le_sqrt_klDiv (hνm.integrable_of_lipschitzWith hf) hν

end TauCeti
