/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Hölder continuity of integrals depending on a parameter

Let `f x y` be a family of functions of `y` indexed by the points `x` of a metric space, such as
the integrand `k(x, y) φ(y)` of an integral operator. If its increments in `x` are dominated by

`‖f x y - f x' y‖ ≤ C dist(x, x')^β (g x y + g x' y)`,

where the integrals `∫ g x y dμ(y)` are at most `M`, then `x ↦ ∫ f x y dμ(y)` is `β`-Hölder with
constant `2 C M`. A weakly singular kernel satisfies such a bound with `g` a slightly more singular
power of the distance to the pole `x`: the term `g x y` absorbs the singularity at `x` and the term
`g x' y` the one at `x'`. This replaces the splitting of the domain of integration into the points
near `x` and `x'` and the points far from both.

The single functions `f x` need not be integrable. The increments are integrable, so either all
the `f x` are integrable or none is, and in the second case all the integrals are zero by
convention.

## Main results

* `TauCeti.holderOnWith_integral_of_eNorm_sub_le`: the statement above, on a set of parameters.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y V : Type*} [PseudoEMetricSpace X] [MeasurableSpace Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {μ : Measure Y}

/-- **Hölder continuity of an integral depending on a parameter.** Let `f x` and `g x ≥ 0` be
measurable functions for `x` in a set `S` of a (possibly extended) metric space, with
`‖f x y - f x' y‖ ≤ C dist(x, x')^β (g x y + g x' y)` for almost every `y` and
`∫ g x y dμ(y) ≤ M`. Then `x ↦ ∫ f x y dμ(y)` is `β`-Hölder on `S` with constant `2 C M`. -/
theorem holderOnWith_integral_of_eNorm_sub_le {S : Set X} {f : X → Y → V} {g : X → Y → ℝ≥0∞}
    {C M β : ℝ≥0} (hf : ∀ x ∈ S, AEStronglyMeasurable (f x) μ)
    (hg : ∀ x ∈ S, AEMeasurable (g x) μ)
    (hfg : ∀ x ∈ S, ∀ x' ∈ S, ∀ᵐ y ∂μ,
      ‖f x y - f x' y‖ₑ ≤ C * edist x x' ^ (β : ℝ) * (g x y + g x' y))
    (hM : ∀ x ∈ S, ∫⁻ y, g x y ∂μ ≤ M) :
    HolderOnWith (2 * C * M) β (fun x ↦ ∫ y, f x y ∂μ) S := by
  intro x hx x' hx'
  have hle : ∫⁻ y, ‖f x y - f x' y‖ₑ ∂μ ≤ (2 * C * M : ℝ≥0) * edist x x' ^ (β : ℝ) :=
    calc ∫⁻ y, ‖f x y - f x' y‖ₑ ∂μ
        ≤ ∫⁻ y, C * edist x x' ^ (β : ℝ) * (g x y + g x' y) ∂μ :=
          lintegral_mono_ae (hfg x hx x' hx')
      _ = C * edist x x' ^ (β : ℝ) * (∫⁻ y, g x y ∂μ + ∫⁻ y, g x' y ∂μ) := by
          rw [← lintegral_add_left' (hg x hx)]
          exact lintegral_const_mul'' _ ((hg x hx).add (hg x' hx'))
      _ ≤ C * edist x x' ^ (β : ℝ) * (M + M) := by gcongr <;> exact hM _ ‹_›
      _ = _ := by push_cast; ring
  rcases eq_or_ne ((2 * C * M : ℝ≥0) * edist x x' ^ (β : ℝ)) ∞ with htop | htop
  · exact le_top.trans_eq htop.symm
  have hint : Integrable (f x - f x') μ :=
    ⟨(hf x hx).sub (hf x' hx'), hle.trans_lt htop.lt_top⟩
  by_cases h : Integrable (f x) μ
  · have h' : Integrable (f x') μ := by simpa only [sub_sub_cancel] using h.sub hint
    rw [eDist_eq_eNorm_sub, ← integral_sub h h']
    exact (eNorm_integral_le_lintegral_eNorm _).trans hle
  · have h' : ¬ Integrable (f x') μ := fun h' ↦ h (by
      simpa only [sub_add_cancel] using hint.add h')
    simp [integral_undef h, integral_undef h']

end TauCeti
