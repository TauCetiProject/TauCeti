/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.Kernel.Composition.TotalVariation

/-!
# Small sets, uniform ergodicity and Doeblin's bound

Let `κ` be a Markov kernel on a measurable space `α`, not assumed countable, with an invariant
probability measure `π`. A set `C` is `(n, M)`-**small** if the measure `M` lies below the law
`(κ ^ n) x` of the chain after `n` steps from every `x ∈ C`.

**Doeblin's bound** says that if a set `E` is closed for `κ`, has full `π`-measure and is
`(n, M)`-small, then the law of the chain from every `x ∈ E` converges to `π` at a geometric rate:
`tvDist ((κ ^ m) x) π ≤ 2 (1 - M(α)) ^ ⌊m / n⌋`. The rounding cannot be dropped, see
`TauCeti.Examples.Probability.MarkovChain.SmallSet`.

The proof is a contraction: `n` steps of the chain shrink the total variation distance between two
probability measures carried by `E` by the factor `1 - M(α)`
(`MeasureTheory.Measure.tvDist_comp_le_mul_of_ae_le`).

For a finite state space, a set `E` of all states and a multiple `M = ε π` of `π`, this is
`ProbabilityTheory.Kernel.tvToStationary_le_of_minorization`, stated there for half of the distance.

Total variation distances are Mathlib's `MeasureTheory.Measure.tvDist`, which is `2` for mutually
singular probability measures.

## Main definitions

* `ProbabilityTheory.Kernel.IsSmallSet`: small sets.
* `ProbabilityTheory.Kernel.IsUniformlyErgodicOn`: geometric convergence to `π` in total variation,
  uniformly over the starting points in a set.
* `ProbabilityTheory.Kernel.IsVUniformlyErgodicOn`: geometric convergence of the means of all
  functions bounded by `V`, with a constant proportional to `V x` at the starting point `x`.

## Main results

* `ProbabilityTheory.Kernel.IsSmallSet.tvDist_pow_add_le`: `n` steps contract the distance to `π`.
* `ProbabilityTheory.Kernel.IsSmallSet.tvDist_pow_le`: Doeblin's bound.
* `ProbabilityTheory.Kernel.IsSmallSet.isUniformlyErgodicOn`: if `M` is not zero, the chain is
  uniformly ergodic on `E`.
* `ProbabilityTheory.Kernel.isVUniformlyErgodicOn_one_iff`: for `V = 1` the two notions of
  ergodicity agree.

## References

* G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*,
  Probab. Surveys 1 (2004), 20–71; arXiv:math/0404033, §3.3, Theorem 8, for the whole state space
  and half of the distance used here.
* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman and Hall/CRC, 2004, §7.2, Proposition 7.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

open MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} {π : Measure α} {n : ℕ} {M M' : Measure α}
  {C D E : Set α} {V : α → ℝ≥0∞}

/-- A set `C` is `(n, M)`-**small** for the kernel `κ` if `M ≤ (κ ^ n) x` for every `x ∈ C`. -/
def IsSmallSet (κ : Kernel α α) (n : ℕ) (M : Measure α) (C : Set α) : Prop :=
  ∀ x ∈ C, M ≤ (κ ^ n) x

/-- A set is small if `M` lies below the law after `n` steps from each of its points. -/
theorem isSmallSet_iff : κ.IsSmallSet n M C ↔ ∀ x ∈ C, M ≤ (κ ^ n) x := Iff.rfl

/-- A subset of a small set is small, for every smaller measure. -/
theorem IsSmallSet.mono (h : κ.IsSmallSet n M C) (hD : D ⊆ C) (hM : M' ≤ M) :
    κ.IsSmallSet n M' D :=
  fun x hx ↦ hM.trans (h x (hD hx))

/-- The kernel `κ` is **uniformly ergodic** on the set `E` of starting points, with limit `π`, if
the total variation distance between `(κ ^ m) x` and `π` is at most `C r ^ m` for all `x ∈ E` and
all `m`, for some constants `C` and `0 ≤ r < 1`. -/
def IsUniformlyErgodicOn (κ : Kernel α α) (π : Measure α) (E : Set α) : Prop :=
  ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ E, ∀ m : ℕ, tvDist ((κ ^ m) x) π ≤ C * r ^ m

/-- Uniform ergodicity is a geometric bound on the total variation distance to `π`, with the same
constants for all starting points in `E`. -/
theorem isUniformlyErgodicOn_iff : κ.IsUniformlyErgodicOn π E ↔
    ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ E, ∀ m : ℕ, tvDist ((κ ^ m) x) π ≤ C * r ^ m := Iff.rfl

/-- The kernel `κ` is **`V`-uniformly ergodic** on the set `E` of starting points, with limit `π`,
if for every `x ∈ E` each measurable `g` with `|g| ≤ V` is integrable for `π` and for all laws
`(κ ^ m) x`, and its means under `(κ ^ m) x` and `π` differ by at most `C V(x) r ^ m`, for some
constants `C` and `0 ≤ r < 1` that do not depend on `g`, `x` and `m`. At a point where `V x = ∞` the
bound is read as `0`, so there the means have to agree. If `E` is empty nothing is asked, not even
integrability for `π`. -/
def IsVUniformlyErgodicOn (κ : Kernel α α) (π : Measure α) (E : Set α) (V : α → ℝ≥0∞) : Prop :=
  ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ E, ∀ m : ℕ, ∀ g : α → ℝ, Measurable g → (∀ y, ‖g y‖ₑ ≤ V y) →
    Integrable g ((κ ^ m) x) ∧ Integrable g π ∧
      |∫ y, g y ∂(κ ^ m) x - ∫ y, g y ∂π| ≤ C * (V x).toReal * r ^ m

/-- `V`-uniform ergodicity is a geometric bound on the error of the means of the functions bounded
by `V`, with the same constants for all these functions and all starting points in `E`. -/
theorem isVUniformlyErgodicOn_iff : κ.IsVUniformlyErgodicOn π E V ↔
    ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ E, ∀ m : ℕ, ∀ g : α → ℝ, Measurable g → (∀ y, ‖g y‖ₑ ≤ V y) →
      Integrable g ((κ ^ m) x) ∧ Integrable g π ∧
        |∫ y, g y ∂(κ ^ m) x - ∫ y, g y ∂π| ≤ C * (V x).toReal * r ^ m := Iff.rfl

/-- Uniform ergodicity passes to subsets of the set of starting points. -/
theorem IsUniformlyErgodicOn.mono (h : κ.IsUniformlyErgodicOn π E) (hD : D ⊆ E) :
    κ.IsUniformlyErgodicOn π D :=
  let ⟨C, r, h0, h1, h⟩ := h
  ⟨C, r, h0, h1, fun x hx ↦ h x (hD hx)⟩

/-- `V`-uniform ergodicity passes to subsets of the set of starting points. -/
theorem IsVUniformlyErgodicOn.mono (h : κ.IsVUniformlyErgodicOn π E V) (hD : D ⊆ E) :
    κ.IsVUniformlyErgodicOn π D V :=
  let ⟨C, r, h0, h1, h⟩ := h
  ⟨C, r, h0, h1, fun x hx ↦ h x (hD hx)⟩

/-- Uniform ergodicity implies convergence in total variation from every starting point. -/
theorem IsUniformlyErgodicOn.tendsto_tvDist (h : κ.IsUniformlyErgodicOn π E) {x : α} (hx : x ∈ E) :
    Filter.Tendsto (fun m : ℕ ↦ tvDist ((κ ^ m) x) π) Filter.atTop (nhds 0) := by
  obtain ⟨C, r, h0, h1, h⟩ := h
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (h x hx) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C

/-- `V`-uniform ergodicity implies that from every starting point the means of each measurable
function bounded by `V` converge to its mean under the limit. -/
theorem IsVUniformlyErgodicOn.tendsto_integral (h : κ.IsVUniformlyErgodicOn π E V) {x : α}
    (hx : x ∈ E) {g : α → ℝ} (hg : Measurable g) (hgV : ∀ y, ‖g y‖ₑ ≤ V y) :
    Filter.Tendsto (fun m : ℕ ↦ ∫ y, g y ∂(κ ^ m) x) Filter.atTop (nhds (∫ y, g y ∂π)) := by
  obtain ⟨C, r, h0, h1, h⟩ := h
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (h x hx m g hg hgV).2.2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (C * (V x).toReal)

/-- For the constant function `V = 1`, `V`-uniform ergodicity is uniform ergodicity. -/
theorem isVUniformlyErgodicOn_one_iff [IsFiniteKernel κ] [IsFiniteMeasure π] :
    κ.IsVUniformlyErgodicOn π E 1 ↔ κ.IsUniformlyErgodicOn π E := by
  constructor
  · rintro ⟨C, r, h0, h1, h⟩
    refine ⟨2 * C, r, h0, h1, fun x hx m ↦ ?_⟩
    rw [mul_assoc]
    have hg (A : Set α) (y : α) : ‖A.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ ≤ (1 : α → ℝ≥0∞) y := by
      by_cases hy : y ∈ A <;> simp [hy]
    have h (A : Set α) (hA : MeasurableSet A) :
        |((κ ^ m) x).real A - π.real A| ≤ C * r ^ m := by
      have h := (h x hx m _ (measurable_const.indicator hA) (hg A)).2.2
      simpa only [integral_indicator_const _ hA, smul_eq_mul, mul_one, Pi.one_apply,
        ENNReal.toReal_one] using h
    rw [two_mul]
    exact tvDist_le_of_forall_le_add (fun A hA ↦ by linarith [(abs_le.1 (h A hA)).2])
      fun A hA ↦ by linarith [(abs_le.1 (h A hA)).1]
  · rintro ⟨C, r, h0, h1, h⟩
    refine ⟨C, r, h0, h1, fun x hx m g hg hg1 ↦ ?_⟩
    have hb (y : α) : ‖g y‖ ≤ 1 := by
      simpa using eNorm_le_iff_norm_le.1 ((hg1 y).trans_eq (by simp : _ = ‖(1 : ℝ)‖ₑ))
    refine ⟨.of_bound hg.aestronglyMeasurable 1 (.of_forall hb),
      .of_bound hg.aestronglyMeasurable 1 (.of_forall hb), ?_⟩
    have := norm_integral_sub_integral_le_mul_tvDist (μ := (κ ^ m) x) (ν := π)
      hg.aestronglyMeasurable hg.aestronglyMeasurable (.of_forall hb) (.of_forall hb)
    simpa using this.trans (by simpa using h x hx m)

variable [IsMarkovKernel κ]

/-- A small set with a point has a minorant of mass at most `1`. -/
theorem IsSmallSet.measureReal_univ_le_one (hM : κ.IsSmallSet n M E) {x : α} (hx : x ∈ E) :
    M.real univ ≤ 1 :=
  (ENNReal.toReal_mono (measure_ne_top _ _) (hM x hx univ)).trans_eq
    (probReal_univ (μ := (κ ^ n) x))

variable [IsProbabilityMeasure π]

/-- **The contraction in Doeblin's bound**: if a measurable set `E` of full measure for the
invariant probability measure `π` is closed for `κ` and `(n, M)`-small, then `n` further steps from
a point of `E` shrink the total variation distance to `π` by the factor `1 - M(α)`. -/
theorem IsSmallSet.tvDist_pow_add_le (hM : κ.IsSmallSet n M E) (hπ : κ.Invariant π)
    (hE : MeasurableSet E) (hπE : π Eᶜ = 0) (hκE : κ.IsClosedSet E) {x : α} (hx : x ∈ E)
    (m : ℕ) : tvDist ((κ ^ (n + m)) x) π ≤ (1 - M.real univ) * tvDist ((κ ^ m) x) π := by
  have hae {ρ : Measure α} (hρ : ρ Eᶜ = 0) : ∀ᵐ y ∂ρ, M ≤ (κ ^ n) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with y hy using hM y (not_not.1 hy)
  have h := tvDist_comp_le_mul_of_ae_le (κ := κ ^ n) (by simp)
    (hae (κ.pow_apply_compl_eq_zero hE hκE m hx)) (hae hπE)
  rwa [hπ.pow_comp n, ← comp_apply, ← pow_add] at h

/-- **Doeblin's bound**: let `E` be a measurable set of full `π`-measure for the invariant
probability measure `π` of a Markov kernel `κ`, and suppose that `E` is closed for `κ`. If `E` is
`(n, M)`-small, then after `m` steps from any point of `E` the total variation distance to `π` is at
most `2 (1 - M(α)) ^ ⌊m / n⌋`. For `n = 0` this is the trivial bound `2`, as `m / 0 = 0`. -/
theorem IsSmallSet.tvDist_pow_le (hM : κ.IsSmallSet n M E) (hπ : κ.Invariant π)
    (hE : MeasurableSet E) (hπE : π Eᶜ = 0) (hκE : κ.IsClosedSet E) {x : α} (hx : x ∈ E)
    (m : ℕ) : tvDist ((κ ^ m) x) π ≤ 2 * (1 - M.real univ) ^ (m / n) := by
  have hM1 : 0 ≤ 1 - M.real univ := sub_nonneg.2 (hM.measureReal_univ_le_one hx)
  have key (r k : ℕ) : tvDist ((κ ^ (r + n * k)) x) π ≤ 2 * (1 - M.real univ) ^ k := by
    induction k with
    | zero => linarith [tvDist_div_two_le_one (μ := (κ ^ (r + n * 0)) x) (ν := π)]
    | succ k ih =>
      have h := hM.tvDist_pow_add_le hπ hE hπE hκE hx (r + n * k)
      rw [show r + n * (k + 1) = n + (r + n * k) by ring, pow_succ]
      nlinarith
  simpa only [Nat.mod_add_div] using key (m % n) (m / n)

/-- **Doeblin's condition implies uniform ergodicity**: in `IsSmallSet.tvDist_pow_le`, if `M` is not
zero, the chain is uniformly ergodic on `E`. For `n = 0` the condition forces the chain to stay in
its stationary law from every point of `E`. -/
theorem IsSmallSet.isUniformlyErgodicOn (hM : κ.IsSmallSet n M E) (hM0 : M ≠ 0)
    (hπ : κ.Invariant π) (hE : MeasurableSet E) (hπE : π Eᶜ = 0) (hκE : κ.IsClosedSet E) :
    κ.IsUniformlyErgodicOn π E := by
  obtain ⟨x, hx⟩ : E.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by simp [h] at hπE
  have : IsFiniteMeasure M := isFiniteMeasure_of_le _ (hM x hx)
  have hpos : 0 < M.real univ := by
    have : NeZero M := ⟨hM0⟩
    exact measureReal_univ_pos
  have h0 : 0 ≤ 1 - M.real univ := sub_nonneg.2 (hM.measureReal_univ_le_one hx)
  rcases eq_or_ne n 0 with rfl | hn
  · -- Zero steps shrink the distance of `(κ ^ m) x` and `π` by a factor below `1`, so it is `0`.
    refine ⟨0, 0, le_rfl, zero_lt_one, fun x hx m ↦ ?_⟩
    have h := hM.tvDist_pow_add_le hπ hE hπE hκE hx m
    rw [zero_add] at h
    nlinarith
  -- The factor may be `0`, so the geometric rate is taken for `max (1 - M(α)) (1 / 2)`.
  obtain ⟨r, hr0, hr1, hr⟩ := Real.exists_pow_div_le_inv_mul_pow
    (lt_max_of_lt_right one_half_pos : 0 < max (1 - M.real univ) (1 / 2))
    (max_lt (sub_lt_self 1 hpos) one_half_lt_one) hn
  refine ⟨2 * (max (1 - M.real univ) (1 / 2))⁻¹, r, hr0.le, hr1, fun x hx m ↦ ?_⟩
  rw [mul_assoc]
  refine (hM.tvDist_pow_le hπ hE hπE hκE hx m).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (pow_le_pow_left₀ h0 (le_max_left _ _) _).trans (hr m)

end ProbabilityTheory.Kernel
