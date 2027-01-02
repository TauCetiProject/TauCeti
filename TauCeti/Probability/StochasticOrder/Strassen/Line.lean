/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.StochasticOrder.MeanPooling
import TauCeti.Probability.StochasticOrder.Strassen.Basic

/-!
# Strassen's theorem for the convex order on the line

For probability measures `μ, ν` on `ℝ`, where `ν` has finite first moment, `μ` is below `ν` in the
convex order exactly when `ν` arises from `μ` by a martingale transition: there is a Markov kernel
`κ` with `ν = κ ∘ₘ μ` such that, for `μ`-almost every `x`, the law `κ x` is integrable with mean `x`
(`TauCeti.convexOrderLE_iff_exists_martingale_kernel`).

If there is such a kernel, the order follows from Jensen's inequality for each `κ x`. For the
converse, `TauCeti.exists_dilation_of_convexOrder` gives the kernel for laws on a compact set. In
general, the laws are approximated by laws of bounded support:

* the mass of `μ` outside `[-n, n]` is pooled at its mean, which gives a law `μₙ ≤cx μ`;
* the mass of `ν` on each of the tails `(R, ∞)` and `(-∞, -R)` is pooled at its mean, which gives a
  law `νₙ ≤cx ν`. This does not change the stop-loss transform on `[-R, R]`, so `μₙ ≤cx νₙ` once
  `[-R, R]` carries `μₙ`.

The joint laws of the kernels for `μₙ, νₙ` have a weak limit point, which is a coupling of `μ` and
`ν`. The martingale property is `∫ (y - x) g(x) = 0` for every bounded continuous `g`. It passes to
the limit because the functions `(|x| - K)⁺` are convex, so that their integrals under `μₙ` and `νₙ`
are at most the one under `ν`, which tends to `0` as `K → ∞`. The conditional kernel of the
limit coupling is the kernel sought.

## Main results

* `TauCeti.convexOrderLE_iff_exists_martingale_kernel`: Strassen's theorem on the line.

## References

* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423–439, Theorem 8.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.A.4, p. 112.
* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 17.C.12, p. 719.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- If the convex order holds between laws carried by a compact set, there is a coupling `π` of
them with `∫ (y - x) g(x) dπ = 0` for every bounded continuous `g`. -/
private theorem ConvexOrderLE.exists_isCoupling_of_isCompact [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) {K : Set ℝ} (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0) :
    ∃ π : ProbabilityMeasure (ℝ × ℝ), IsCoupling π.toMeasure μ ν ∧
      ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure = 0 := by
  obtain ⟨κ, hκ, hν, -, hmean⟩ := exists_dilation_of_convexOrder hK μ ν hμK hνK
    fun ψ hψ hc ↦ h.integral_le hψ
      (integrable_of_continuousOn_of_measure_compl_eq_zero hK hμK hc.continuousOn)
      (integrable_of_continuousOn_of_measure_compl_eq_zero hK hνK hc.continuousOn)
  have hπ : IsCoupling (μ ⊗ₘ κ) μ ν := (isCoupling_compProd_iff μ κ).2 hν.symm
  refine ⟨⟨μ ⊗ₘ κ, inferInstance⟩, hπ, fun g ↦ ?_⟩
  rw [ProbabilityMeasure.coe_mk, (hπ.integral_mul_sub_compProd h.integrable_left
    h.integrable_right).2 g]
  refine integral_eq_zero_of_ae ?_
  have hκi := Measure.ae_integrable_of_integrable_comp (hν ▸ h.integrable_right)
  filter_upwards [hmean, hκi] with x hx hix
  rw [integral_sub (f := fun y ↦ y) hix (integrable_const x), hx]
  simp

/-- If the convex order holds between two probability measures, there is a coupling `π` of them
with `∫ (y - x) g(x) dπ = 0` for every bounded continuous `g`. -/
private theorem ConvexOrderLE.exists_isCoupling [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ConvexOrderLE μ ν) :
    ∃ π : ProbabilityMeasure (ℝ × ℝ), IsCoupling π.toMeasure μ ν ∧
      ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure = 0 := by
  choose S T hS hT hSx hTx hC hSp hTp hST hTν using h.exists_bounded_approx
  have hex (n : ℕ) : ∃ π : ProbabilityMeasure (ℝ × ℝ),
      IsCoupling π.toMeasure (μ.map (S n)) (ν.map (T n)) ∧
        ∀ g : ℝ →ᵇ ℝ, ∫ z, g z.1 * (z.2 - z.1) ∂π.toMeasure = 0 := by
    obtain ⟨C, hC⟩ := hC n
    refine (hST n).exists_isCoupling_of_isCompact (isCompact_Icc (a := -C) (b := C)) ?_ ?_
    · rw [Measure.map_apply (hS n) measurableSet_Icc.compl, preimage_compl,
        eq_univ_of_forall (s := S n ⁻¹' Icc (-C) C) fun x ↦ abs_le.1 (hC x).1,
        compl_univ, measure_empty]
    · rw [Measure.map_apply (hT n) measurableSet_Icc.compl, preimage_compl,
        eq_univ_of_forall (s := T n ⁻¹' Icc (-C) C) fun x ↦ abs_le.1 (hC x).2,
        compl_univ, measure_empty]
  choose πs hπs hg using hex
  -- The approximating maps are eventually the identity at each point, so the laws converge weakly.
  have hw {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {V : ℕ → ℝ → ℝ} (hV : ∀ n, Measurable (V n))
      (hVx : ∀ (n : ℕ) (x : ℝ), |x| ≤ n → V n x = x) :
      TendstoInDistribution V atTop id (fun _ ↦ ρ) ρ :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hV n).aemeasurable) aemeasurable_id
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
        exact (hVx n x (Nat.ceil_le.1 hn)).symm)
  have hμlim := (hw (ρ := μ) hS hSx).tendsto
  have hνlim := (hw (ρ := ν) hT hTx).tendsto
  simp only [Measure.map_id] at hμlim hνlim
  obtain ⟨l, π, hl, -, hlim, hπ⟩ := exists_isCoupling_tendsto_of_isTightMeasureSet (πs := πs)
    ⟨univ, univ_mem, by simpa using isTightMeasureSet_range_of_tendsto hμlim⟩
    ⟨univ, univ_mem, by simpa using isTightMeasureSet_range_of_tendsto hνlim⟩ hμlim hνlim
    (.of_forall hπs)
  have h₁ (n : ℕ) (K : ℝ) (hK : 0 ≤ K) := ((hπs n).measurePreserving_fst.lintegral_comp
    (f := fun x ↦ ENNReal.ofReal (max (|x| - K) 0)) (by fun_prop)).trans_le
      (((hST n).trans (hTν n)).lintegral_abs_sub_le hK)
  have h₂ (n : ℕ) (K : ℝ) (hK : 0 ≤ K) := ((hπs n).measurePreserving_snd.lintegral_comp
    (f := fun x ↦ ENNReal.ofReal (max (|x| - K) 0)) (by fun_prop)).trans_le
      ((hTν n).lintegral_abs_sub_le hK)
  refine ⟨π, hπ, fun g ↦ tendsto_nhds_unique
    (tendsto_integral_mul_sub_of_lintegral_max_abs_sub_le h.integrable_right hlim
      (fun n ↦ h₁ _) (fun n ↦ h₂ _) g) ?_⟩
  simp only [hg]
  exact tendsto_const_nhds

/-- **Strassen's theorem on the line.** Let `μ, ν` be probability measures on `ℝ`, and let `ν` have
finite first moment. Then `μ` is below `ν` in the convex order exactly when there is a Markov kernel
`κ` with `ν = κ ∘ₘ μ` such that, for `μ`-almost every `x`, the law `κ x` is integrable with mean
`x`. Either side implies that `μ` has finite first moment. -/
theorem convexOrderLE_iff_exists_martingale_kernel [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    ConvexOrderLE μ ν ↔ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ν = κ ∘ₘ μ ∧
      ∀ᵐ x ∂μ, Integrable id (κ x) ∧ ∫ y, y ∂κ x = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨π, hπ, hg⟩ := h.exists_isCoupling
    have hκν : π.toMeasure.condKernel ∘ₘ μ = ν := hπ.condKernel_comp
    have hκi := Measure.ae_integrable_of_integrable_comp (hκν ▸ hν)
    refine ⟨π.toMeasure.condKernel, inferInstance, hκν.symm, ?_⟩
    -- The barycentre of the conditional law less `x` integrates to `0` against test functions.
    obtain ⟨hi, heq⟩ := IsCoupling.integral_mul_sub_compProd
      ((isCoupling_compProd_iff μ _).2 hκν) h.integrable_left hν
    have hint : Integrable (fun x ↦ ∫ y, (y - x) ∂π.toMeasure.condKernel x) μ :=
      hi.integral_measure_compProd
    have h0 := hint.ae_eq_zero_of_forall_integral_smul_eq_zero fun g ↦ by
      simp only [smul_eq_mul, ← heq g, hπ.compProd_condKernel, hg]
    filter_upwards [h0, hκi] with x hx hix
    refine ⟨hix, ?_⟩
    rw [integral_sub (f := fun y ↦ y) hix (integrable_const x)] at hx
    simpa [sub_eq_zero] using hx
  · -- Jensen's inequality for each `κ x`, integrated against `μ`.
    rintro ⟨κ, hκ, rfl, h⟩
    refine convexOrderLE_def.2 ⟨(Measure.integrable_integral_bind κ.aemeasurable hν).congr
      (h.mono fun _ hx ↦ hx.2), hν, fun φ hφ hφμ hφν ↦ ?_⟩
    have hφκ := Measure.ae_integrable_of_integrable_comp hφν
    rw [Measure.integral_bind κ.aemeasurable hφν]
    refine integral_mono_ae hφμ (Measure.integrable_integral_bind κ.aemeasurable hφν) ?_
    filter_upwards [h, hφκ] with x ⟨hix, hx⟩ hφx
    simpa [hx] using hφ.map_integral_le (hφ.continuousOn isOpen_univ) isClosed_univ
      (by simp) hix hφx

end TauCeti
