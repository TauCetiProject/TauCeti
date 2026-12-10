/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Simple functions in `Lᵖ`: fibre decompositions and approximation

A simple function `f` is the sum of its fibre pieces, the constants `c` restricted to the fibres
`f ⁻¹' {c}` (`MeasureTheory.SimpleFunc.eq_sum_restrict_const`). If each piece is represented by an
element `u c` of `Lᵖ`, then a combination `∑ c, a c • u c` with coefficients depending on the
value is the class of `x ↦ a (f x) • f x` (`MeasureTheory.Lp.coeFn_sum_smul_restrict_const`). This
is how an analytic family built from the fibres of a simple function, as in the complex
interpolation of the Lebesgue couple, is evaluated pointwise.

For `0 < p < ∞`, every function in `Lᵖ` is the limit in `Lᵖ` of a sequence of simple functions
lying in every `Lʳ` (`MeasureTheory.MemLp.exists_seq_simpleFunc_memLp_tendsto_eLpNorm_sub`): a
simple function in `Lᵖ` has level sets of finite measure. So data in `Lᵖ` can be approximated by
data in `L² ∩ Lᵖ`, to which Hilbert space methods apply, on a measure space of infinite measure.
For the same reason an integrable simple function lies in every `Lᵖ`
(`MeasureTheory.SimpleFunc.memLp_of_integrable`). Conversely, a strongly measurable function with
finite range is a simple function, hence integrable for a finite measure
(`MeasureTheory.StronglyMeasurable.integrable_of_finite_range`). A function in `Lᵖ`, `p < ∞`, that
is strongly measurable for a sub-σ-algebra is approximated in `Lᵖ` by simple functions of that
sub-σ-algebra (`MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt_of_stronglyMeasurable`).
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- A combination of `Lᵖ` representatives `u c` of the fibre pieces of `f`, with coefficients
`a c` depending on the value, is the class of the weighted function `x ↦ a (f x) • f x`. -/
theorem coeFn_sum_smul_restrict_const (f : SimpleFunc α E) (a : E → 𝕜) (u : E → Lp E p μ)
    (hu : ∀ c, ⇑(u c) =ᵐ[μ] (SimpleFunc.const α c).restrict (f ⁻¹' {c})) :
    ⇑(∑ c ∈ f.range, a c • u c) =ᵐ[μ] fun x => a (f x) • f x := by
  have h : ∀ᵐ x ∂μ, ∀ c ∈ f.range,
      (a c • u c) x = a c • (SimpleFunc.const α c).restrict (f ⁻¹' {c}) x :=
    (eventually_all_finset f.range).2 fun c _ => by
      filter_upwards [coeFn_smul (a c) (u c), hu c] with x h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
  filter_upwards [coeFn_finsetSum f.range (fun c => a c • u c), h] with x hx hx'
  rw [hx, Finset.sum_apply, ← SimpleFunc.sum_smul_restrict_const_apply f a x]
  exact Finset.sum_congr rfl hx'

end MeasureTheory.Lp

namespace MeasureTheory.SimpleFunc

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- An integrable simple function lies in `Lᵖ` for every exponent `p`, including `p = 0` and
`p = ∞`. -/
theorem memLp_of_integrable {f : SimpleFunc α E} (hf : Integrable f μ) (p : ℝ≥0∞) :
    MemLp f p μ :=
  memLp_of_finite_measure_preimage p (integrable_iff.1 hf)

end MeasureTheory.SimpleFunc

namespace MeasureTheory.StronglyMeasurable

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- A strongly measurable function with finite range is integrable for a finite measure: it is a
simple function. -/
theorem integrable_of_finite_range [IsFiniteMeasure μ] {f : α → E} (hf : StronglyMeasurable f)
    (hfr : (Set.range f).Finite) : Integrable f μ :=
  (SimpleFunc.mk f (fun _ ↦ hf.measurableSet_eq_fun stronglyMeasurable_const)
    hfr).integrable_of_isFiniteMeasure

end MeasureTheory.StronglyMeasurable

namespace MeasureTheory.MemLp

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E]

open scoped Topology in
/-- **Approximation by simple functions in every exponent.** For `0 < p < ∞`, a function `f ∈ Lᵖ`
is the limit in `Lᵖ` of simple functions `sₖ` that lie in `Lʳ` for every exponent `r`. -/
theorem exists_seq_simpleFunc_memLp_tendsto_eLpNorm_sub {f : α → E} (hf : MemLp f p μ)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    ∃ s : ℕ → SimpleFunc α E, (∀ k r, MemLp (s k) r μ) ∧
      Tendsto (fun k => eLpNorm (⇑(s k) - f) p μ) atTop (𝓝 0) := by
  choose s hs hsp using fun k : ℕ => hf.exists_simpleFunc_eLpNorm_sub_lt hp_top
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (k + 1)))
  refine ⟨s, fun k r => SimpleFunc.memLp_of_finite_measure_preimage r
    ((SimpleFunc.memLp_iff hp0 hp_top).1 (hsp k)), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (fun _ => zero_le)
    fun k => ?_
  rw [eLpNorm_sub_comm]
  exact (hs k).le

/-- **Approximation by simple functions of a sub-σ-algebra.** For `p < ∞`, a function `f ∈ Lᵖ(μ)`
that is strongly measurable for a sub-σ-algebra `m` is approximated within any `ε > 0` in
`Lᵖ(μ)` by simple functions measurable for `m`. -/
theorem exists_simpleFunc_eLpNorm_sub_lt_of_stronglyMeasurable {m : MeasurableSpace α}
    (hm : m ≤ mα) {f : α → E} (hf : MemLp f p μ) (hfm : StronglyMeasurable[m] f)
    (hp_top : p ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : @SimpleFunc α m E, eLpNorm (f - ⇑g) p μ < ε := by
  have hmem : MemLp f p (μ.trim hm) := by
    rw [memLp_iff, eLpNorm_trim hm hfm]
    exact hf
  -- The simple functions of `Lᵖ(μ.trim hm)` are those of the measurable space `m`.
  obtain ⟨g, hg⟩ : ∃ g : @SimpleFunc α m E, eLpNorm (f - ⇑g) p (μ.trim hm) < ε := by
    let := m
    obtain ⟨g, hg, -⟩ := hmem.exists_simpleFunc_eLpNorm_sub_lt hp_top hε
    exact ⟨g, hg⟩
  exact ⟨g, by rwa [eLpNorm_trim hm (hfm.sub (@SimpleFunc.stronglyMeasurable _ _ m _ g))] at hg⟩

end MeasureTheory.MemLp
