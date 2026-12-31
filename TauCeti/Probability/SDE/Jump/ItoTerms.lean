/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.PointProcess.Poisson.Filtered
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Probability.PointProcess.Poisson.PredictableIntegrability
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The jump terms of Itô's formula converge absolutely

Let `N` be a Poisson random measure of intensity `ds ⊗ ν` relative to a filtration `ℱ`, with `ν`
σ-finite, and let `U` be a measurable set of marks. Let `X` be a strongly adapted càdlàg process
with values in a real normed space, whose jumps are `φ(s, z)` at the points `(s, z)` of `N` with
mark in `U`, and `γ(s, z)` at those with mark outside `U`. The jumps of the first kind may be
infinitely many in bounded time. They enter the equation of `X` through a compensated integral, for
which the energy `∫_{(0,t] × U} ‖φ‖² ds dν` has to be almost surely finite. The jumps of the second
kind are summed as they are, with `ν Uᶜ < ∞`. The integrands are strongly predictable where they are
used: `1_U φ` and `1_{Uᶜ} γ` are strongly measurable for the product of the predictable σ-algebra on
`ℝ≥0 × Ω` with the σ-algebra of the marks. In Itô's formula for `f(X)` with `f` of class `C²` the
jumps contribute the two integrals

`∫_{(0,t] × U} (f(X₋ + φ) - f(X₋) - Df(X₋) φ) dN` and
`∫_{(0,t] × Uᶜ} (f(X₋ + γ) - f(X₋)) dN`,

where `X₋` is the left-limit process. Both are integrals against `N` itself. The first one, of a
Taylor remainder, is the correction which belongs to the compensated jumps. This file proves that
both converge absolutely, almost surely for all times `t` at once. No moments of `X`, `φ` or `γ` are
assumed, and no growth of `f`.

For the first one, the path of `X₋` up to the time `t` stays in a compact set `K`, since `X` is
càdlàg. For base points in `K` the Taylor remainder, truncated at `1`, is at most
`C min (‖φ‖², 1)`. So it has a finite integral against `ds ⊗ ν`, and this suffices for a strongly
predictable integrand. Only the truncated energy `∫_{(0,t] × U} min (‖φ‖², 1) ds dν` has to be
finite, and the state space need not be finite-dimensional.

For the second one, almost every realization of `N` has finite mass on `(0, t] × Uᶜ`. Neither the
filtration nor the right-continuity of the paths matters here: it suffices that `X₋` and `1_{Uᶜ} γ`
are jointly measurable.

## Main results

The following are in the namespace `TauCeti.Probability.IsFilteredPoissonRandomMeasure`.

* `ae_forall_integrableOn_add_sub_sub_fderiv`: the first integrand is integrable, for a strongly
  predictable process with locally relatively compact paths in place of `X₋`.
* `ae_forall_integrableOn_leftLim_add_sub_sub_fderiv`: the first integrand is integrable.

The following is in the namespace `TauCeti.Probability.IsPoissonRandomMeasure`.

* `ae_forall_integrableOn_leftLim_add_sub`: the second integrand is integrable.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsFilteredPoissonRandomMeasure

variable {Ω E V F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  [SigmaFinite ν] {X Y : ℝ≥0 → Ω → V} {φ : ℝ≥0 → Ω → E → V} {f : V → F} {U : Set E}

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite. Let `Y`
be a strongly predictable process whose paths almost surely stay in a compact set in bounded time
(in a finite-dimensional space, this means that they are locally bounded). Let `U` be a measurable
set of marks and `φ` an integrand such that `1_U φ` is strongly measurable for the product of the
predictable σ-algebra with that of `E`, and `∫_{(0,t] × U} min (‖φ‖², 1) ds dν` is almost surely
finite for every `t`. Then, for `f` of class `C²`, almost surely the Taylor remainder
`f(Y + φ) - f(Y) - Df(Y) φ` is integrable over `(0, t] × U` against `N`, for all `t` at once. -/
theorem ae_forall_integrableOn_add_sub_sub_fderiv (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hY : IsStronglyPredictable ℱ Y)
    (hYK : ∀ᵐ ω ∂P, ∀ t, IsCompact (closure ((Y · ω) '' Ioc 0 t)))
    (hφ : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ U.indicator (φ p.1.1 p.1.2) p.2) (hU : MeasurableSet U)
    (hφE : ∀ t, ∀ᵐ ω ∂P,
      ∫⁻ p in Ioc 0 t ×ˢ U, min (‖φ p.1 ω p.2‖ₑ ^ 2) 1 ∂(nnvolume.prod ν) < ∞)
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p ↦ f (Y p.1 ω + φ p.1 ω p.2) - f (Y p.1 ω) - fderiv ℝ f (Y p.1 ω) (φ p.1 ω p.2))
      (Ioc 0 t ×ˢ U) (N ω) := by
  have hY' : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ Y p.1.1 p.1.2 :=
    hY.stronglyMeasurable_uncurry.comp_measurable measurable_fst
  have hr : StronglyMeasurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × E ↦
      U.indicator (fun z ↦ f (Y p.1.1 p.1.2 + φ p.1.1 p.1.2 z) - f (Y p.1.1 p.1.2) -
        fderiv ℝ f (Y p.1.1 p.1.2) (φ p.1.1 p.1.2 z)) p.2 := by
    have hc : Continuous fun q : V × V ↦ f (q.1 + q.2) - f q.1 - fderiv ℝ f q.1 q.2 := by
      have h1 := hf.continuous
      have h2 := hf.continuous_fderiv two_ne_zero
      fun_prop
    -- The remainder vanishes at the increment `0`, so it is that of the increment `1_U φ`.
    convert hc.comp_stronglyMeasurable (hY'.prodMk hφ) using 2 with p
    by_cases hp : p.2 ∈ U <;> simp [hp]
  have hφE' : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ p in Ioc 0 (n : ℝ≥0) ×ˢ U, min (‖φ p.1 ω p.2‖ₑ ^ 2) 1 ∂(nnvolume.prod ν) < ∞ :=
    ae_all_iff.2 fun n ↦ hφE n
  filter_upwards [hN.ae_forall_integrableOn_of_lintegral_min_lt_top (h := fun s ω z ↦
    f (Y s ω + φ s ω z) - f (Y s ω) - fderiv ℝ f (Y s ω) (φ s ω z)) hr hU, hYK, hφE']
    with ω hω hK hE t
  refine hω t ?_
  obtain ⟨C, hC⟩ := (hK t).exists_min_eNorm_add_sub_sub_fderiv_le fun x _ ↦ hf.contDiffAt
  obtain ⟨n, hn⟩ := exists_nat_ge t
  -- The truncated remainder is at most `C ‖φ‖²` and at most `1`.
  have hC' {x : V} (hx : x ∈ closure ((Y · ω) '' Ioc 0 t)) (v : V) :
      min ‖f (x + v) - f x - fderiv ℝ f x v‖ₑ 1 ≤ (max C 1 : ℝ≥0) * min (‖v‖ₑ ^ 2) 1 := by
    rcases le_total (‖v‖ₑ ^ 2) 1 with hv | hv
    · rw [min_eq_left hv]
      exact (hC x hx v).trans (by gcongr; exact le_max_left _ _)
    · rw [min_eq_right hv, mul_one]
      exact (min_le_right _ _).trans (by exact_mod_cast le_max_right C 1)
  calc _ ≤ ∫⁻ p in Ioc 0 t ×ˢ U, (max C 1 : ℝ≥0) * min (‖φ p.1 ω p.2‖ₑ ^ 2) 1 ∂(nnvolume.prod ν) :=
        setLIntegral_mono' (measurableSet_Ioc.prod hU) fun p hp ↦
          hC' (subset_closure (mem_image_of_mem _ hp.1)) _
    _ = (max C 1 : ℝ≥0) * ∫⁻ p in Ioc 0 t ×ˢ U, min (‖φ p.1 ω p.2‖ₑ ^ 2) 1 ∂(nnvolume.prod ν) :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ((lintegral_mono_set
        (prod_mono (Ioc_subset_Ioc_right hn) subset_rfl)).trans_lt (hE n))

/-- **The jump correction term of Itô's formula converges absolutely.** This is the Taylor remainder
which belongs to the compensated jumps, integrated against `N` itself. Let `N` be a Poisson random
measure relative to `ℱ` whose mark measure `ν` is σ-finite. Let `X` be a strongly adapted càdlàg
process with values in a real normed space. Let `U` be a measurable set of marks and `φ` an
integrand such that `1_U φ` is strongly measurable for the product of the predictable σ-algebra with
that of `E`, and `∫_{(0,t] × U} min (‖φ‖², 1) ds dν` is almost surely finite for every `t`. Then,
for `f` of class `C²`, almost surely `f(X₋ + φ) - f(X₋) - Df(X₋) φ` is integrable over `(0, t] × U`
against `N`, for all `t` at once. -/
theorem ae_forall_integrableOn_leftLim_add_sub_sub_fderiv
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hφ : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ U.indicator (φ p.1.1 p.1.2) p.2) (hU : MeasurableSet U)
    (hφE : ∀ t, ∀ᵐ ω ∂P,
      ∫⁻ p in Ioc 0 t ×ˢ U, min (‖φ p.1 ω p.2‖ₑ ^ 2) 1 ∂(nnvolume.prod ν) < ∞)
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p ↦ f (Function.leftLim (X · ω) p.1 + φ p.1 ω p.2) - f (Function.leftLim (X · ω) p.1) -
        fderiv ℝ f (Function.leftLim (X · ω) p.1) (φ p.1 ω p.2)) (Ioc 0 t ×ˢ U) (N ω) := by
  have hpred := hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc
  rw [leftLimProcess_eq_leftLim] at hpred
  refine hN.ae_forall_integrableOn_add_sub_sub_fderiv (Y := fun t ω ↦ Function.leftLim (X · ω) t)
    hpred (.of_forall fun ω t ↦ ?_) hφ hU hφE hf
  -- The left limits at the times in `(0, t]` lie in the compact closure of the path up to `t`.
  refine ((hXc ω).isCompact_closure_image (isCompact_Icc (a := 0) (b := t))).of_isClosed_subset
    isClosed_closure (closure_minimal (image_subset_iff.2 fun s hs ↦ ?_) isClosed_closure)
  rw [mem_preimage, ← congr_fun₂ (leftLimProcess_eq_leftLim X) s ω]
  exact leftLimProcess_mem_of_isClosed isClosed_closure (not_isMin_of_lt hs.1)
    ((hXc ω).tendsto_nhdsLT s) fun r hr ↦
      subset_closure (mem_image_of_mem _ ⟨zero_le, hr.le.trans hs.2⟩)

end TauCeti.Probability.IsFilteredPoissonRandomMeasure

namespace TauCeti.Probability.IsPoissonRandomMeasure

/-- **The uncompensated jump term of Itô's formula converges absolutely.** Let `N` be a Poisson
random measure of intensity `ds ⊗ ν`. Let `X` be a process whose value at each time is strongly
measurable and whose paths have left limits, `U` a measurable set of marks with `ν U < ∞`, and `γ`
an integrand such that `1_U γ` is jointly strongly measurable. Then, for `f` continuous, almost
surely `f(X₋ + γ) - f(X₋)` is integrable over `(0, t] × U` against `N`, for all `t` at once. No
filtration is involved: `X` need not be adapted and `γ` need not be predictable. -/
theorem ae_forall_integrableOn_leftLim_add_sub {Ω E V F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [SeminormedAddCommGroup V] [SeminormedAddCommGroup F] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {X : ℝ≥0 → Ω → V} {γ : ℝ≥0 → Ω → E → V} {f : V → F}
    {U : Set E} (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hX : ∀ t, StronglyMeasurable (X t)) (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (hγ : StronglyMeasurable fun p : (ℝ≥0 × Ω) × E ↦ U.indicator (γ p.1.1 p.1.2) p.2)
    (hU : MeasurableSet U) (hνU : ν U ≠ ∞) (hf : Continuous f) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn
      (fun p ↦ f (Function.leftLim (X · ω) p.1 + γ p.1 ω p.2) - f (Function.leftLim (X · ω) p.1))
      (Ioc 0 t ×ˢ U) (N ω) := by
  -- The left limits are jointly measurable: they are predictable for the constant filtration.
  have hadapt : StronglyAdapted (Filtration.const ℝ≥0 _ le_rfl) X := hX
  have hleft := (hadapt.isStronglyPredictable_leftLimProcess hlim).stronglyMeasurable_uncurry.mono
    (Filtration.predictable_le_prod _)
  rw [leftLimProcess_eq_leftLim] at hleft
  have hc : Continuous fun q : V × V ↦ f (q.1 + q.2) - f q.1 := by fun_prop
  refine hN.ae_forall_integrableOn_Ioc_prod_of_stronglyMeasurable
    (h := fun s ω z ↦ f (Function.leftLim (X · ω) s + γ s ω z) - f (Function.leftLim (X · ω) s))
    ?_ hU hνU
  convert hc.comp_stronglyMeasurable ((hleft.comp_measurable measurable_fst).prodMk hγ) using 2
    with p
  by_cases hp : p.2 ∈ U <;> simp [hp, Function.uncurry_def]

end TauCeti.Probability.IsPoissonRandomMeasure
