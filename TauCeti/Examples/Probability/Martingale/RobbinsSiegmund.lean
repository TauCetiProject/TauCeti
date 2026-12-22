/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Martingale.RobbinsSiegmund

/-!
# Examples of the Robbins–Siegmund theorem

These examples test the conventions of the Robbins–Siegmund theorem
(`MeasureTheory.StronglyAdapted.ae_tendsto_of_robbinsSiegmund` and its integrable form
`TauCeti.robbinsSiegmund_integrable`) on the recursion
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n`.

* With `a = β = ζ = 0` the recursion says that `V` is a supermartingale, and the theorem is the
  almost everywhere convergence of nonnegative supermartingales.
* The deterministic process `V n = ∏_{i<n} (1 + a i)` with `β = ζ = 0` satisfies the recursion with
  equality, and converges to `∏' i, (1 + a i)` when `∑ a` does.
* The deterministic process `V n = 2 ^ n` satisfies the recursion with equality for `a n = 1`,
  and diverges: the summability of `a` cannot be dropped.
* For `a n = ξ / (n + 1) ^ 2` with `ξ ≥ 0` measurable with respect to `ℱ 0`, every path of `a` is
  summable, so the theorem applies with random factors. When `ξ` is essentially unbounded, no
  deterministic sequence dominates `a` almost everywhere, so the integrable form, whose `a` is
  deterministic, does not cover this case even after enlarging `a`.

## References

* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing methods in statistics*, Academic Press, 1971, 233–257,
  Theorem 1.
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace TauCeti.Examples

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀}

/-- With `a = β = ζ = 0`, the Robbins–Siegmund theorem says that a nonnegative supermartingale
converges almost everywhere to a real limit. -/
example [IsFiniteMeasure P] {V : ℕ → Ω → ℝ} (hV : Supermartingale V ℱ P)
    (hV0 : ∀ n ω, 0 ≤ V n ω) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (V · ω) atTop (𝓝 l) :=
  hV.stronglyAdapted.ae_tendsto_of_robbinsSiegmund_integrable (a := fun _ ↦ 0)
    (β := fun _ _ ↦ 0) (ζ := fun _ _ ↦ 0) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ stronglyMeasurable_const) hV0 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hV.integrable
    (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ le_rfl) summable_zero (by simp) fun n ↦ by
      simpa using hV.condExp_ae_le n.le_succ

/-- The deterministic process `V n = ∏_{i<n} (1 + a i)` satisfies the Robbins–Siegmund recursion
with `β = ζ = 0` with equality. -/
example [IsFiniteMeasure P] (a : ℕ → ℝ) (n : ℕ) :
    P[fun _ ↦ ∏ i ∈ range (n + 1), (1 + a i) | ℱ n] =
      fun _ ↦ (1 + a n) * ∏ i ∈ range n, (1 + a i) + 0 - 0 := by
  rw [condExp_const (ℱ.le n), prod_range_succ]
  simp [mul_comm]

/-- When `∑ a` converges, the deterministic process `V n = ∏_{i<n} (1 + a i)` converges to the
infinite product `∏' i, (1 + a i)`, as the Robbins–Siegmund theorem predicts. -/
example {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun n ↦ ∏ i ∈ range n, (1 + a i)) atTop (𝓝 (∏' i, (1 + a i))) :=
  (Real.multipliable_one_add_of_summable ha).tendsto_prod_tprod_nat

/-- The deterministic process `V n = 2 ^ n` satisfies the Robbins–Siegmund recursion with `a n = 1`
and `β = ζ = 0` with equality. -/
example [IsFiniteMeasure P] (n : ℕ) :
    P[fun _ ↦ (2 : ℝ) ^ (n + 1) | ℱ n] = fun _ ↦ (1 + 1) * (2 : ℝ) ^ n + 0 - 0 := by
  rw [condExp_const (ℱ.le n), pow_succ]
  ring_nf

/-- The factors `a n = 1` are not summable. -/
example : ¬Summable fun _ : ℕ ↦ (1 : ℝ) := by
  rw [summable_const_iff]
  exact one_ne_zero

/-- The process `V n = 2 ^ n` diverges: without the summability of `a`, the conclusion of the
Robbins–Siegmund theorem fails. -/
example : ¬∃ l, Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop (𝓝 l) := fun ⟨l, hl⟩ ↦
  not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) l hl

section RandomFactor

variable {V β ζ : ℕ → Ω → ℝ} {ξ : Ω → ℝ}

/-- The random factors `a n = ξ / (n + 1) ^ 2`, with `ξ ≥ 0` measurable with respect to `ℱ 0`, are
covered by the Robbins–Siegmund theorem: they form a nonnegative adapted process whose every path
is summable, so `V` converges almost everywhere on the paths where `∑ β` does. -/
example [IsFiniteMeasure P] (hξ : StronglyMeasurable[ℱ 0] ξ) (hξ0 : ∀ ω, 0 ≤ ξ ω)
    (hV : StronglyAdapted ℱ V) (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω)
    (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P]
      fun ω ↦ (1 + ξ ω / ((n : ℝ) + 1) ^ 2) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (β · ω) → ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  have ha : StronglyAdapted ℱ fun n ω ↦ ξ ω / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have h : StronglyMeasurable[ℱ n] ξ := hξ.mono (ℱ.mono (Nat.zero_le n))
    exact (h.measurable.div_const _).stronglyMeasurable
  filter_upwards [hV.ae_tendsto_of_robbinsSiegmund ha hβ hζ hV0
    (fun n ω ↦ div_nonneg (hξ0 ω) (by positivity)) hβ0 hζ0 hVi hrec] with ω h hβω
  refine h ?_ hβω
  have hs := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 one_lt_two)
  exact (hs.mul_left (ξ ω)).congr fun n ↦ by push_cast; exact mul_one_div _ _

/-- If `ξ` is essentially unbounded, no deterministic sequence dominates the random factors
`a n = ξ / (n + 1) ^ 2` almost everywhere, so the integrable form of the Robbins–Siegmund theorem,
whose factors are deterministic, does not apply to them, even after enlarging them. -/
example (hξ : ∀ M : ℝ, P {ω | M < ξ ω} ≠ 0) :
    ¬∃ c : ℕ → ℝ, ∀ n : ℕ, (fun ω ↦ ξ ω / ((n : ℝ) + 1) ^ 2) ≤ᵐ[P] fun _ ↦ c n := by
  rintro ⟨c, hc⟩
  have h0 : ∀ᵐ ω ∂P, ¬c 0 < ξ ω := by
    filter_upwards [hc 0] with ω hω
    simpa using hω
  exact hξ (c 0) (by simpa using ae_iff.1 h0)

end RandomFactor

end TauCeti.Examples
