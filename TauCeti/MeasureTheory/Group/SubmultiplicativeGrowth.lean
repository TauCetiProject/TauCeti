/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Growth of submultiplicative functions

Let `f` be a real function on a group with `f (x * y) ≤ K * f x * f y` for a constant `K`. If the
group is locally compact and `f` is Borel measurable, then `f` is bounded above near the identity:
some level set `{|f| ≤ n}` has positive Haar measure in a compact neighbourhood of the identity, and
Steinhaus's theorem applies to it.

On a real normed space, a submultiplicative `f ≥ 0` that is bounded near `0` grows at most
exponentially, `f x ≤ C * exp (c * ‖x‖)`, because `x` is a sum of about `‖x‖ / r` vectors of norm
less than `r`. In finite dimension this applies to every Borel measurable `f`.

Measurability cannot be dropped: if `L : ℝ → ℝ` is additive and not linear, `f = exp ∘ L`
satisfies `f (x + y) = f x * f y` and is unbounded on every interval.

## Main results

* `Measurable.exists_eventually_le_of_le_mul`: a measurable submultiplicative function on a locally
  compact group is bounded above near the identity.
* `TauCeti.exists_forall_le_mul_exp_of_add_le_mul`: a nonnegative submultiplicative function on a
  real normed space that is bounded near `0` grows at most exponentially.
* `Measurable.exists_forall_le_mul_exp_of_add_le_mul`: on a finite-dimensional real normed space
  measurability suffices.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Lemma 25.5, for locally bounded
  submultiplicative functions.
-/

public section

open MeasureTheory Set Topology
open scoped Pointwise

namespace TauCeti

/-- A Borel measurable real function `f` on a locally compact group with
`f (x * y) ≤ K * f x * f y` is bounded above on a neighbourhood of the identity. -/
@[to_additive Measurable.exists_eventually_le_of_add_le_mul
  /-- A Borel measurable real function `f` on a locally compact additive group with
  `f (x + y) ≤ K * f x * f y` is bounded above on a neighbourhood of `0`. -/]
theorem _root_.Measurable.exists_eventually_le_of_le_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℝ} {K : ℝ} (hfm : Measurable f)
    (hf : ∀ x y, f (x * y) ≤ K * f x * f y) : ∃ C, ∀ᶠ x in 𝓝 (1 : G), f x ≤ C := by
  obtain ⟨S, hS, hSc, hScl⟩ := exists_mem_nhds_isCompact_isClosed (1 : G)
  -- The sets `{x ∈ S | |f x| ≤ n, |f x⁻¹| ≤ n}` exhaust `S`, so one has positive Haar measure.
  let E : ℕ → Set G := fun n ↦ S ∩ ({x | |f x| ≤ n} ∩ {x | |f x⁻¹| ≤ n})
  have hfa : Measurable fun x ↦ |f x| := continuous_abs.measurable.comp hfm
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    hScl.measurableSet.inter ((measurableSet_le hfa measurable_const).inter
      (measurableSet_le (hfa.comp measurable_inv) measurable_const))
  have hE : ⋃ n, E n = S := by
    refine Subset.antisymm (iUnion_subset fun n ↦ inter_subset_left) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max |f x| |f x⁻¹|)
    exact mem_iUnion.2 ⟨n, hx, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (μ := Measure.haar) (s := E) (by rw [hE]; exact (Measure.measure_pos_of_mem_nhds _ hS).ne')
  refine ⟨|K| * n * n, Filter.mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos_ne_top
    Measure.haar (E n) (hEm n) hn
    ((measure_mono inter_subset_left).trans_lt hSc.measure_lt_top).ne) ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  calc f (x / y) ≤ K * f x * f y⁻¹ := div_eq_mul_inv x y ▸ hf x y⁻¹
    _ ≤ |K| * |f x| * |f y⁻¹| := by rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    _ ≤ |K| * n * n := by
      gcongr
      exacts [hx.2.1, hy.2.2]

/-- **Submultiplicative functions grow at most exponentially.** A function `f ≥ 0` on a real normed
space with `f (x + y) ≤ K * f x * f y` that is bounded on a neighbourhood of `0` satisfies
`f x ≤ C * exp (c * ‖x‖)` for some constants `C` and `c ≥ 0`. -/
theorem exists_forall_le_mul_exp_of_add_le_mul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {K : ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x y, f (x + y) ≤ K * f x * f y) (hb : ∃ C, ∀ᶠ x in 𝓝 (0 : E), f x ≤ C) :
    ∃ C c, 0 ≤ c ∧ ∀ x, f x ≤ C * Real.exp (c * ‖x‖) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  have hC0 : 0 ≤ C := (hf0 0).trans (hball 0 (Metric.mem_ball_self hr))
  set M := max 1 (|K| * C)
  have hM1 : 1 ≤ M := le_max_left _ _
  -- Adding a vector of norm less than `r` multiplies the bound by at most `M`.
  have hstep (y : E) (hy : ‖y‖ < r) (n : ℕ) : f ((n + 1) • y) ≤ C * M ^ n := by
    have hyC : f y ≤ C := hball y (by simpa using hy)
    induction n with
    | zero => simpa using hyC
    | succ n ih =>
      have hy0 := hf0 y
      have hn0 := hf0 ((n + 1) • y)
      calc f ((n + 1 + 1) • y) ≤ K * f ((n + 1) • y) * f y := succ_nsmul y (n + 1) ▸ hf _ y
        _ ≤ |K| * (C * M ^ n) * C := by gcongr; exact le_abs_self K
        _ = C * (M ^ n * (|K| * C)) := by ring
        _ ≤ C * M ^ (n + 1) := by rw [pow_succ]; gcongr; exact le_max_right _ _
  refine ⟨C, Real.log M / r, div_nonneg (Real.log_nonneg hM1) hr.le, fun x ↦ ?_⟩
  -- `x` is `n + 1` times a vector of norm less than `r`, with `n = ⌊‖x‖ / r⌋`.
  set n := ⌊‖x‖ / r⌋₊
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hx : f x ≤ C * M ^ n := by
    have hsmul : (n + 1) • ((n + 1 : ℝ)⁻¹ • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_succ, mul_inv_cancel₀ hn.ne', one_smul]
    rw [← hsmul]
    refine hstep _ ?_ n
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hn, ← div_lt_iff₀ hr]
    exact Nat.lt_floor_add_one _
  have hMn : M ^ n = Real.exp (Real.log M * n) := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hM1)]
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [hMn, Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Real.log_nonneg hM1)

/-- **Measurable submultiplicative functions grow at most exponentially.** A Borel measurable
`f ≥ 0` on a finite-dimensional real normed space with `f (x + y) ≤ K * f x * f y` satisfies
`f x ≤ C * exp (c * ‖x‖)` for some constants `C` and `c ≥ 0`. -/
theorem _root_.Measurable.exists_forall_le_mul_exp_of_add_le_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {f : E → ℝ} {K : ℝ}
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x + y) ≤ K * f x * f y) :
    ∃ C c, 0 ≤ c ∧ ∀ x, f x ≤ C * Real.exp (c * ‖x‖) :=
  have := FiniteDimensional.proper ℝ E
  TauCeti.exists_forall_le_mul_exp_of_add_le_mul hf0 hf (hfm.exists_eventually_le_of_add_le_mul hf)

end TauCeti
