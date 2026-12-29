/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Basic
public import TauCeti.Probability.RandomWalk.Group.Speed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.StartsWith
import TauCeti.MeasureTheory.Group.Convolution.Countable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Logic.Equiv.Set
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.RandomWalk.Group.Measure

/-!
# The word length of the simple random walk on a free group

For a finite type `α` with `k = |α| ≥ 1`, the simple random walk on `FreeGroup α` multiplies its
position on the right by independent steps of law `TauCeti.freeWalkStep α`, the measure with mass
`1 / (2k)` on each free generator and on each inverse. Started at `1`, its position `Xₙ` at time
`n` has law the convolution power `μ^{*n}`, and `pₙ = μ^{*n} {1}` is its return probability. Every
step changes the parity of the word length, so the walk returns to `1` only at even times.

The reduced word length `|Xₙ|` is itself a Markov chain on `ℕ`: from a reduced word `x ≠ 1` with
last letter `s`, a step lengthens the word unless it is `s⁻¹`, and every step leaves `1`. Hence
`E[|X_{n+1}| - |Xₙ| | Xₙ] = (k - 1)/k + (1/k) 1{Xₙ = 1}`, and summing,

```text
E|Xₙ| = n (k - 1)/k + (1/k) ∑_{j < n} p_j.
```

The function `r^{|x|}` with `r = 1/√(2k - 1)` is a supermartingale up to the factor
`ρ₀ = √(2k - 1)/k`: its mean after one step from `x` is `ρ₀ r^{|x|}` for `x ≠ 1`, and `r ≤ ρ₀` at
`x = 1`. Since `r^{|x|} ≥ 1{x = 1}`, this gives `pₙ ≤ ρ₀ⁿ`, the upper bound in Kesten's value
`√(2k - 1)/k` of the spectral radius of the free group. For `k ≥ 2`, `ρ₀ < 1`, so the return
probabilities are summable and `E|Xₙ|/n → (k - 1)/k`: the walk escapes to infinity at linear speed.

The second moment satisfies `E|X_{n+1}|² = E|Xₙ|² + 2 ((k - 1)/k) E|Xₙ| + 1`. In rank one this gives
`E|Xₙ|² = n`, so `E|Xₙ| ≤ √n` and the speed is `0`, which is again `(k - 1)/k`.

In rank `k = 0` the group is trivial and `TauCeti.freeWalkStep α` is by convention the zero measure,
so `μ^{*n}` is zero for `n ≥ 1` and there is no walk. The formulas above for `E|Xₙ|` and its growth
rate and the bound on `pₙ` still hold for these measures, with `(k - 1)/k` read as `0`; the
recursion for the second moment needs `k ≥ 1`.

## Main definitions

* `TauCeti.freeWalkStep α`: the step law of the simple random walk on `FreeGroup α`, as a measure.

## Main results

* `TauCeti.freeWalkStep_eq_uniformOfFinset`: the step law is the uniform measure on the sphere of
  radius one.
* `TauCeti.integral_freeWalkStep`: integrating against the step law averages over the letters.
* `Equiv.measurePreserving_freeWalkStep`: a permutation of the free group that preserves the word
  length preserves the step law.
* `TauCeti.freeWalkStep_real_singleton`: the masses of `freeWalkStep α` are the coefficients of the
  group-algebra step law `TauCeti.freeGroupStep α`.
* `TauCeti.measureReal_mconvolutionPower_freeWalkStep_singleton`: the masses of `μ^{*n}` are the
  coefficients of the `n`-th power of the step law in the group algebra.
* `TauCeti.mconvolutionPower_freeWalkStep_singleton_eq_zero`: `μ^{*n}` gives no mass to words whose
  length has the other parity than `n`.
* `TauCeti.lintegral_comp_norm_mul_freeWalkStep`: the law of the word length after one step.
* `TauCeti.integral_norm_mconvolutionPower_freeWalkStep`:
  `E|Xₙ| = n (k - 1)/k + (1/k) ∑_{j < n} p_j`.
* `TauCeti.measureReal_mconvolutionPower_freeWalkStep_singleton_one_le`: `pₙ ≤ (√(2k - 1)/k)ⁿ`.
* `TauCeti.summable_measureReal_mconvolutionPower_freeWalkStep_singleton_one`: for `k ≥ 2` the
  return probabilities are summable.
* `TauCeti.integral_norm_sq_mconvolutionPower_freeWalkStep_succ`: the recursion for `E|Xₙ|²`.
* `TauCeti.tendsto_integral_norm_mconvolutionPower_freeWalkStep_div`: `E|Xₙ|/n → (k - 1)/k`.
* `TauCeti.walkSpeed_freeWalkStep`: the speed of the walk is `(k - 1)/k`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  (13.5) and the sentence after it, p. 429 (the speed `1 - 2/d` of simple random walk on the
  `d`-regular tree), and §6.3 (the spectral radius `2√(d - 1)/d` of the tree).
-/

public section

open MeasureTheory Measure FreeGroup Filter Topology Finset
open scoped ENNReal NNReal

namespace TauCeti

variable (α : Type*) [Fintype α] [MeasurableSpace (FreeGroup α)]

/-- The step law of the simple random walk on the free group `FreeGroup α` on a finite type, as a
measure: mass `1 / (2 |α|)` on each free generator `of a` and on its inverse. For `α = Fin k` this
is the simple random walk on the free group of rank `k`; over an empty `α` it is `0`. Its mass
function is the group-algebra step law `TauCeti.freeGroupStep α`
(`TauCeti.freeWalkStep_real_singleton`). -/
noncomputable def freeWalkStep : Measure (FreeGroup α) :=
  (2 * Fintype.card α : ℝ≥0∞)⁻¹ •
    ∑ a : α, (Measure.dirac (FreeGroup.of a) + Measure.dirac (FreeGroup.of a)⁻¹)

variable {α}

/-- The step law of the simple random walk is `1 / (2 |α|)` times the sum of the Dirac masses at
the `2 |α|` letters `mk [x]`. -/
theorem freeWalkStep_eq_smul_sum_dirac :
    freeWalkStep α = (2 * Fintype.card α : ℝ≥0∞)⁻¹ • ∑ x : α × Bool, Measure.dirac (mk [x]) := by
  rw [freeWalkStep, Fintype.sum_prod_type]
  simp [of, mk_eq_inv_of]

/-- Over an empty alphabet the step law is the zero measure. -/
@[simp]
theorem freeWalkStep_of_isEmpty [IsEmpty α] : freeWalkStep α = 0 := by
  simp [freeWalkStep]

/-- The step law of the simple random walk is a probability measure when `α` is nonempty. -/
instance isProbabilityMeasure_freeWalkStep [Nonempty α] :
    IsProbabilityMeasure (freeWalkStep α) := by
  constructor
  rw [freeWalkStep_eq_smul_sum_dirac, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  rw [mul_comm (Fintype.card α : ℝ≥0∞)]
  exact ENNReal.inv_mul_cancel (by simp)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

/-- In every rank the step law of the simple random walk is a probability measure or zero. -/
instance isZeroOrProbabilityMeasure_freeWalkStep :
    IsZeroOrProbabilityMeasure (freeWalkStep α) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [freeWalkStep_of_isEmpty]
    infer_instance
  · infer_instance

variable [MeasurableSingletonClass (FreeGroup α)]

/-- Integrating against the step law of the simple random walk averages over the `2 |α|`
letters. -/
theorem lintegral_freeWalkStep (f : FreeGroup α → ℝ≥0∞) :
    ∫⁻ g, f g ∂freeWalkStep α = (2 * Fintype.card α : ℝ≥0∞)⁻¹ * ∑ x : α × Bool, f (mk [x]) := by
  rw [freeWalkStep_eq_smul_sum_dirac, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp [lintegral_dirac]

variable [DecidableEq α]

omit [MeasurableSingletonClass (FreeGroup α)] in
/-- The step law of the simple random walk is the uniform measure on the sphere of radius one,
the `2 |α|` free generators and their inverses. -/
theorem freeWalkStep_eq_uniformOfFinset : freeWalkStep α = uniformOfFinset (sphere 1) := by
  rw [freeWalkStep_eq_smul_sum_dirac, uniformOfFinset, ← Finset.smul_sum, card_sphere_one,
    sphere_one, sum_map]
  simp

omit [DecidableEq α] in
/-- Every function into a seminormed group is integrable against the step law of the simple
random walk, the uniform law on the finite sphere of radius one. -/
theorem integrable_freeWalkStep {E : Type*} [SeminormedAddGroup E] (f : FreeGroup α → E) :
    Integrable f (freeWalkStep α) := by
  classical
  rw [freeWalkStep_eq_uniformOfFinset, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact Set.integrable_uniformOn _ f

omit [DecidableEq α] in
/-- The Bochner integral against the step law of the simple random walk averages over the
`2 |α|` letters. -/
theorem integral_freeWalkStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : FreeGroup α → E) :
    ∫ g, f g ∂freeWalkStep α = (2 * Fintype.card α : ℝ)⁻¹ • ∑ x : α × Bool, f (mk [x]) := by
  classical
  rw [freeWalkStep_eq_uniformOfFinset, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, card_sphere_one, sphere_one, sum_map]
  simp

/-- The step law of the simple random walk has mass `1 / (2 |α|)` at each element of word length
one, and no mass elsewhere. -/
@[simp]
theorem freeWalkStep_singleton (g : FreeGroup α) :
    freeWalkStep α {g} = if g.norm = 1 then (2 * Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
  rw [freeWalkStep_eq_uniformOfFinset, uniformOfFinset_apply_singleton, card_sphere_one]
  simp

/-- A permutation of the free group that preserves the word length, such as an automorphism that
permutes the letters or the inversion `g ↦ g⁻¹`, preserves the step law of the simple random
walk. -/
theorem _root_.Equiv.measurePreserving_freeWalkStep (e : Equiv.Perm (FreeGroup α))
    (he : ∀ g, (e g).norm = g.norm) :
    MeasurePreserving e (freeWalkStep α) (freeWalkStep α) := by
  refine ⟨.of_discrete, ext_of_singleton fun g ↦ ?_⟩
  rw [map_apply .of_discrete (measurableSet_singleton g), e.preimage_singleton,
    freeWalkStep_singleton, freeWalkStep_singleton, ← he, e.apply_symm_apply]

omit [DecidableEq α] in
/-- The masses of the measure `freeWalkStep α` are the coefficients of the step law
`TauCeti.freeGroupStep α` in the group algebra, the form in which the return probabilities and the
spectral radius of the walk are computed. -/
@[simp]
theorem freeWalkStep_real_singleton (g : FreeGroup α) :
    (freeWalkStep α).real {g} = (freeGroupStep α).coeff g := by
  classical
  rw [measureReal_def, freeWalkStep_singleton, coeff_freeGroupStep]
  split_ifs <;> simp

omit [DecidableEq α] in
/-- The masses of the law of the simple random walk at time `n` are the coefficients of the `n`-th
power of the step law `TauCeti.freeGroupStep α` in the group algebra. -/
theorem measureReal_mconvolutionPower_freeWalkStep_singleton (n : ℕ) (g : FreeGroup α) :
    ((freeWalkStep α).mconvolutionPower n).real {g} = (freeGroupStep α ^ n).coeff g := by
  rw [measureReal_mconvolutionPower_singleton, ← MonoidAlgebra.convPow_coeff]
  simp_rw [freeWalkStep_real_singleton]

/-- **Parity of the simple random walk.** At time `n` the walk is at a word whose length has the
parity of `n`: every other word has mass zero. -/
theorem mconvolutionPower_freeWalkStep_singleton_eq_zero {n : ℕ} {g : FreeGroup α}
    (h : ¬(Even g.norm ↔ Even n)) : (freeWalkStep α).mconvolutionPower n {g} = 0 := by
  contrapose! h
  induction n generalizing g with
  | zero =>
    have : g = 1 := by
      by_contra hg
      simp [Ne.symm hg] at h
    simp [this]
  | succ n ih =>
    rw [mconvolutionPower_succ, mconv_apply_singleton_ne_zero_iff] at h
    obtain ⟨x, hx, s, hs, rfl⟩ := h
    have hs1 : s.norm = 1 := by simp_all
    simp [even_norm_mul_iff, ih hx, hs1, Nat.even_add_one]

omit [DecidableEq α] in
/-- The simple random walk on a free group does not return to `1` at odd times. -/
theorem mconvolutionPower_freeWalkStep_singleton_one_of_odd {n : ℕ} (hn : Odd n) :
    (freeWalkStep α).mconvolutionPower n {1} = 0 := by
  classical
  exact mconvolutionPower_freeWalkStep_singleton_eq_zero (by simpa using hn)

/-- **The law of the word length after one step.** Integrating a function of the word length of
`x * s` over a step `s` of the simple random walk: from `x ≠ 1` one of the `2 |α|` steps shortens
`x` by one and the others lengthen it by one, while every step leaves `1` for a word of length
one. -/
theorem lintegral_comp_norm_mul_freeWalkStep (f : ℕ → ℝ≥0∞) (x : FreeGroup α) :
    ∫⁻ s, f ((x * s).norm) ∂freeWalkStep α =
      (2 * Fintype.card α : ℝ≥0∞)⁻¹ *
        if x = 1 then (2 * Fintype.card α) • f 1
        else f (x.norm - 1) + (2 * Fintype.card α - 1) • f (x.norm + 1) := by
  rw [lintegral_freeWalkStep, sum_apply_norm_mul_mk_singleton]

section Nonempty

variable [Nonempty α]

/-- The mean word length after one step of the simple random walk from `x`, in the form
`|x| + ((2k - 2) + 2 · 1{x = 1}) / (2k)` with `k = |α|`. -/
private theorem lintegral_norm_mul_freeWalkStep (x : FreeGroup α) :
    ∫⁻ s, ((x * s).norm : ℝ≥0∞) ∂freeWalkStep α =
      x.norm + (2 * Fintype.card α : ℝ≥0∞)⁻¹ *
        ((2 * Fintype.card α - 2 : ℕ) + 2 * ({1} : Set (FreeGroup α)).indicator 1 x) := by
  have hk : 1 ≤ Fintype.card α := Fintype.card_pos
  have hsum : (if x = 1 then (2 * Fintype.card α) • ((1 : ℕ) : ℝ≥0∞)
      else ((x.norm - 1 : ℕ) : ℝ≥0∞) + (2 * Fintype.card α - 1) • ((x.norm + 1 : ℕ) : ℝ≥0∞)) =
      (2 * Fintype.card α : ℝ≥0∞) * x.norm +
        ((2 * Fintype.card α - 2 : ℕ) + 2 * ({1} : Set (FreeGroup α)).indicator 1 x) := by
    split_ifs with hx
    · subst hx
      rw [FreeGroup.norm_one, Set.indicator_of_mem rfl, Pi.one_apply, nsmul_eq_mul]
      norm_cast
      omega
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero, nsmul_eq_mul]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero (mt norm_eq_zero.1 hx))
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
      norm_cast
      rw [zero_add] at hm
      rw [hm, hc, show 2 * (1 + c) - 1 = 2 * c + 1 by omega, show 2 * (1 + c) - 2 = 2 * c by omega,
        Nat.add_sub_cancel]
      ring
  rw [lintegral_comp_norm_mul_freeWalkStep, hsum, mul_add, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.natCast_ne_top _)), one_mul]

/-- One step of the recursion for the mean word length: `E|X_{n+1}| = E|Xₙ| + ((2k - 2) + 2 pₙ)
/ (2k)`, in `[0, ∞]`. -/
private theorem lintegral_norm_mconvolutionPower_freeWalkStep_succ (n : ℕ) :
    ∫⁻ g, (g.norm : ℝ≥0∞) ∂(freeWalkStep α).mconvolutionPower (n + 1) =
      ∫⁻ g, (g.norm : ℝ≥0∞) ∂(freeWalkStep α).mconvolutionPower n +
        (2 * Fintype.card α : ℝ≥0∞)⁻¹ *
          ((2 * Fintype.card α - 2 : ℕ) + 2 * (freeWalkStep α).mconvolutionPower n {1}) := by
  rw [mconvolutionPower_succ, lintegral_mconv (measurable_of_countable _)]
  simp_rw [lintegral_norm_mul_freeWalkStep]
  rw [lintegral_add_left (measurable_of_countable _), lintegral_const_mul _
    (measurable_of_countable _), lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one, lintegral_const_mul _ (measurable_of_countable _),
    lintegral_indicator_one (measurableSet_singleton 1)]

/-- The mean word length at time `n` in `[0, ∞]`:
`E|Xₙ| = (n (2k - 2) + 2 ∑_{j < n} p_j) / (2k)`. -/
private theorem lintegral_norm_mconvolutionPower_freeWalkStep (n : ℕ) :
    ∫⁻ g, (g.norm : ℝ≥0∞) ∂(freeWalkStep α).mconvolutionPower n =
      (2 * Fintype.card α : ℝ≥0∞)⁻¹ * (n * (2 * Fintype.card α - 2 : ℕ) +
        2 * ∑ j ∈ range n, (freeWalkStep α).mconvolutionPower j {1}) := by
  induction n with
  | zero => simp [lintegral_dirac]
  | succ n ih =>
    rw [lintegral_norm_mconvolutionPower_freeWalkStep_succ, ih, sum_range_succ]
    push_cast
    ring

/-- The mean word length of the simple random walk over a nonempty alphabet. -/
private theorem integral_norm_mconvolutionPower_freeWalkStep_of_nonempty (n : ℕ) :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n =
      n * (Fintype.card α - 1) / Fintype.card α +
        (∑ j ∈ range n, ((freeWalkStep α).mconvolutionPower j).real {1}) / Fintype.card α := by
  have hk : 1 ≤ Fintype.card α := Fintype.card_pos
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity) .of_discrete]
  simp_rw [ENNReal.ofReal_natCast]
  rw [lintegral_norm_mconvolutionPower_freeWalkStep, ENNReal.toReal_mul, ENNReal.toReal_add
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
    (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    measureReal_def]
  rw [Nat.cast_sub (by omega : 2 ≤ 2 * Fintype.card α)]
  push_cast
  field_simp

/-- **The Lyapunov bound.** With `k = |α|`, `r = 1/√(2k - 1)` and `ρ₀ = √(2k - 1)/k`, the mean of
`r^{|x s|}` over a step `s` is at most `ρ₀ r^{|x|}`, with equality for `x ≠ 1`. -/
private theorem lintegral_pow_norm_mul_freeWalkStep_le (x : FreeGroup α) :
    ∫⁻ s, ((NNReal.sqrt (2 * Fintype.card α - 1 : ℕ))⁻¹ ^ (x * s).norm : ℝ≥0) ∂freeWalkStep α ≤
      ((NNReal.sqrt (2 * Fintype.card α - 1 : ℕ) / Fintype.card α : ℝ≥0) : ℝ≥0∞) *
        ((NNReal.sqrt (2 * Fintype.card α - 1 : ℕ))⁻¹ ^ x.norm : ℝ≥0) := by
  set k := Fintype.card α with hk_def
  have hk : 1 ≤ k := Fintype.card_pos
  set s := NNReal.sqrt (2 * k - 1 : ℕ)
  have hs : s * s = (2 * k - 1 : ℕ) := NNReal.mul_self_sqrt _
  have hs0 : s ≠ 0 := by
    rw [Ne, NNReal.sqrt_eq_zero, Nat.cast_eq_zero]
    omega
  have hk0 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  -- the bound in `ℝ≥0` before averaging
  have key : (if x = 1 then (2 * k) • s⁻¹ ^ 1
      else s⁻¹ ^ (x.norm - 1) + (2 * k - 1) • s⁻¹ ^ (x.norm + 1)) ≤ 2 * s * s⁻¹ ^ x.norm := by
    split_ifs with hx
    · subst hx
      rw [FreeGroup.norm_one, pow_zero, pow_one, mul_one, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat, mul_assoc, ← div_eq_mul_inv]
      gcongr
      rw [div_le_iff₀ (pos_iff_ne_zero.2 hs0), hs, Nat.cast_le]
      omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero (mt norm_eq_zero.1 hx))
      rw [zero_add] at hm
      rw [hm, Nat.add_sub_cancel, nsmul_eq_mul, ← hs]
      apply le_of_eq
      have h : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
      calc s⁻¹ ^ m + s * s * s⁻¹ ^ (m + 1 + 1)
          = s⁻¹ ^ m + s⁻¹ ^ m * (s * s⁻¹) * (s * s⁻¹) := by ring
        _ = 2 * s⁻¹ ^ m * (s * s⁻¹) := by rw [h]; ring
        _ = 2 * s * s⁻¹ ^ (m + 1) := by ring
  calc ∫⁻ t, ((s⁻¹ ^ (x * t).norm : ℝ≥0) : ℝ≥0∞) ∂freeWalkStep α
      = (2 * k : ℝ≥0∞)⁻¹ * ((if x = 1 then (2 * k) • s⁻¹ ^ 1
          else s⁻¹ ^ (x.norm - 1) + (2 * k - 1) • s⁻¹ ^ (x.norm + 1) : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_comp_norm_mul_freeWalkStep (fun m ↦ ((s⁻¹ ^ m : ℝ≥0) : ℝ≥0∞)), ← hk_def]
        congr 1
        split_ifs <;> push_cast <;> norm_num
    _ ≤ (2 * k : ℝ≥0∞)⁻¹ * ((2 * s * s⁻¹ ^ x.norm : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = ((s / k : ℝ≥0) : ℝ≥0∞) * ((s⁻¹ ^ x.norm : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_ofNat, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
          ← ENNReal.coe_inv (mul_ne_zero two_ne_zero hk0), ← ENNReal.coe_mul, ← ENNReal.coe_mul]
        congr 1
        field_simp

omit [DecidableEq α] in
/-- The return-probability bound over a nonempty alphabet. -/
private theorem measureReal_mconvolutionPower_freeWalkStep_singleton_one_le_of_nonempty (n : ℕ) :
    ((freeWalkStep α).mconvolutionPower n).real {1} ≤
      (√(2 * Fintype.card α - 1) / Fintype.card α) ^ n := by
  classical
  set k := Fintype.card α
  have hk : 1 ≤ k := Fintype.card_pos
  set s := NNReal.sqrt (2 * k - 1 : ℕ)
  set a : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ g, ((s⁻¹ ^ g.norm : ℝ≥0) : ℝ≥0∞) ∂(freeWalkStep α).mconvolutionPower n
  -- the Lyapunov function contracts by `s / k` at each step
  have ha : ∀ n, a n ≤ ((s / k : ℝ≥0) : ℝ≥0∞) ^ n := by
    intro n
    induction n with
    | zero => simp [a, lintegral_dirac]
    | succ n ih =>
      calc a (n + 1) = ∫⁻ x, ∫⁻ t, ((s⁻¹ ^ (x * t).norm : ℝ≥0) : ℝ≥0∞) ∂freeWalkStep α
            ∂(freeWalkStep α).mconvolutionPower n := by
            simp only [a]
            rw [mconvolutionPower_succ, lintegral_mconv (measurable_of_countable _)]
        _ ≤ ∫⁻ x, ((s / k : ℝ≥0) : ℝ≥0∞) * ((s⁻¹ ^ x.norm : ℝ≥0) : ℝ≥0∞)
            ∂(freeWalkStep α).mconvolutionPower n :=
            lintegral_mono fun x ↦ lintegral_pow_norm_mul_freeWalkStep_le x
        _ = ((s / k : ℝ≥0) : ℝ≥0∞) * a n := lintegral_const_mul _ (measurable_of_countable _)
        _ ≤ ((s / k : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := by
            rw [pow_succ']
            gcongr
  -- the indicator of `1` lies below the Lyapunov function
  have h1 : (freeWalkStep α).mconvolutionPower n {1} ≤ a n := by
    rw [← lintegral_indicator_one (measurableSet_singleton 1)]
    refine lintegral_mono fun g ↦ ?_
    by_cases hg : g = 1 <;> simp [hg]
  have hle := (h1.trans (ha n))
  rw [measureReal_def]
  calc ((freeWalkStep α).mconvolutionPower n {1}).toReal
      ≤ (((s / k : ℝ≥0) : ℝ≥0∞) ^ n).toReal :=
        ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top) hle
    _ = (√(2 * k - 1) / k) ^ n := by
        rw [← ENNReal.coe_pow, ENNReal.coe_toReal, NNReal.coe_pow, NNReal.coe_div,
          Real.coe_sqrt, NNReal.coe_natCast, Nat.cast_sub (by omega), NNReal.coe_natCast]
        norm_num

end Nonempty

/-- **The mean word length of the simple random walk.** With `k = |α|` and `pⱼ = μ^{*j} {1}` the
return probabilities, `E|Xₙ| = n (k - 1)/k + (1/k) ∑_{j < n} pⱼ`. -/
theorem integral_norm_mconvolutionPower_freeWalkStep (n : ℕ) :
    ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n =
      n * (Fintype.card α - 1) / Fintype.card α +
        (∑ j ∈ range n, ((freeWalkStep α).mconvolutionPower j).real {1}) / Fintype.card α := by
  rcases isEmpty_or_nonempty α with hα | hα
  · cases n <;> simp
  · exact integral_norm_mconvolutionPower_freeWalkStep_of_nonempty n

omit [DecidableEq α] in
/-- **Exponential bound on the return probabilities of the simple random walk.** With
`k = |α|`, `pₙ = μ^{*n} {1} ≤ (√(2k - 1)/k)ⁿ`. The base is less than one exactly when `k ≥ 2`, so
the bound gives exponential decay in rank at least two and is trivial in rank one. This is the
upper bound in Kesten's value `√(2k - 1)/k` of the spectral radius of the free group. -/
theorem measureReal_mconvolutionPower_freeWalkStep_singleton_one_le (n : ℕ) :
    ((freeWalkStep α).mconvolutionPower n).real {1} ≤
      (√(2 * Fintype.card α - 1) / Fintype.card α) ^ n := by
  rcases isEmpty_or_nonempty α with hα | hα
  · cases n <;> simp
  · exact measureReal_mconvolutionPower_freeWalkStep_singleton_one_le_of_nonempty n

omit [DecidableEq α] in
/-- **The simple random walk on a free group of rank at least two is transient**: its return
probabilities `pₙ = μ^{*n} {1}` are summable. -/
theorem summable_measureReal_mconvolutionPower_freeWalkStep_singleton_one [Nontrivial α] :
    Summable fun n ↦ ((freeWalkStep α).mconvolutionPower n).real {1} := by
  refine .of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    measureReal_mconvolutionPower_freeWalkStep_singleton_one_le
    (summable_geometric_of_lt_one (by positivity) ?_)
  exact (div_lt_one (by exact_mod_cast Fintype.card_pos)).2 sqrt_two_mul_card_sub_one_lt_card

omit [DecidableEq α] in
/-- Every function into a seminormed group is integrable against the law of the simple random walk
at a fixed time: the walk is in a finite ball. -/
theorem integrable_mconvolutionPower_freeWalkStep {E : Type*} [SeminormedAddGroup E] (n : ℕ)
    (f : FreeGroup α → E) : Integrable f ((freeWalkStep α).mconvolutionPower n) := by
  classical
  -- the letters are the only steps of positive mass
  exact integrable_mconvolutionPower_of_finite
    ((sphere (α := α) 1).finite_toSet.subset fun g hg ↦ by simp_all) n f

/-- **The second moment of the word length.** With `k = |α| ≥ 1`,
`E|X_{n+1}|² = E|Xₙ|² + 2 ((k - 1)/k) E|Xₙ| + 1`. -/
theorem integral_norm_sq_mconvolutionPower_freeWalkStep_succ [Nonempty α] (n : ℕ) :
    ∫ g, (g.norm : ℝ) ^ 2 ∂(freeWalkStep α).mconvolutionPower (n + 1) =
      ∫ g, (g.norm : ℝ) ^ 2 ∂(freeWalkStep α).mconvolutionPower n +
        2 * ((Fintype.card α - 1) / Fintype.card α) *
          ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n + 1 := by
  have hk : 1 ≤ Fintype.card α := Fintype.card_pos
  have hk0 : (Fintype.card α : ℝ) ≠ 0 := by positivity
  -- the mean of `|x s|²` over one step `s`
  have hstep (x : FreeGroup α) : ∫ s, ((x * s).norm : ℝ) ^ 2 ∂freeWalkStep α =
      (x.norm : ℝ) ^ 2 + 2 * ((Fintype.card α - 1) / Fintype.card α) * x.norm + 1 := by
    rw [integral_freeWalkStep, sum_apply_norm_mul_mk_singleton (fun m ↦ (m : ℝ) ^ 2)]
    split_ifs with hx
    · subst hx
      simp
      field_simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero (mt norm_eq_zero.1 hx))
      rw [hm, zero_add, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_sub (by omega), smul_eq_mul]
      push_cast
      field_simp
      ring
  have hint := integrable_mconvolutionPower_freeWalkStep (α := α) (E := ℝ)
  have : MeasurableMul₂ (FreeGroup α) := ⟨measurable_of_countable _⟩
  rw [mconvolutionPower_succ, integral_mconv (mconvolutionPower_succ (freeWalkStep α) n ▸
    hint (n + 1) _)]
  simp_rw [hstep]
  rw [integral_add (hint n _) (hint n _), integral_add (hint n _) (hint n _),
    integral_const_mul]
  simp

/-- **The second moment in rank one.** On the free group on one letter, which is `ℤ`, the word
length of the simple random walk has second moment `E|Xₙ|² = n`. -/
theorem integral_norm_sq_mconvolutionPower_freeWalkStep_of_unique [Unique α] (n : ℕ) :
    ∫ g, (g.norm : ℝ) ^ 2 ∂(freeWalkStep α).mconvolutionPower n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_norm_sq_mconvolutionPower_freeWalkStep_succ, ih]
    simp

/-- In rank one the mean word length grows sublinearly, since `(E|Xₙ|)² ≤ E|Xₙ|² = n`. -/
private theorem tendsto_integral_norm_mconvolutionPower_freeWalkStep_div_of_unique [Unique α] :
    Tendsto (fun n : ℕ ↦ (∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n) / n) atTop
      (𝓝 0) := by
  have hle (n : ℕ) : ∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n ≤ √n := by
    rw [← integral_norm_sq_mconvolutionPower_freeWalkStep_of_unique (α := α) n]
    exact le_of_abs_le <|
      (integrable_mconvolutionPower_freeWalkStep n _).abs_integral_le_sqrt_integral_sq prob_le_one
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  calc (∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n) / n ≤ √n / n := by
        gcongr
        exact hle n
    _ = (√n)⁻¹ := by rw [Real.sqrt_div_self]

/-- In rank at least two the mean word length grows linearly, since the return probabilities are
summable. -/
private theorem tendsto_integral_norm_mconvolutionPower_freeWalkStep_div_of_nontrivial
    [Nontrivial α] :
    Tendsto (fun n : ℕ ↦ (∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n) / n) atTop
      (𝓝 ((Fintype.card α - 1) / Fintype.card α)) := by
  set k := Fintype.card α
  set p : ℕ → ℝ := fun j ↦ ((freeWalkStep α).mconvolutionPower j).real {1}
  have hp := summable_measureReal_mconvolutionPower_freeWalkStep_singleton_one (α := α)
  -- the correction `(1/k) ∑_{j < n} pⱼ` converges, so divided by `n` it vanishes
  have hcorr : Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, p j) / k / n) atTop (𝓝 0) :=
    (hp.tendsto_sum_tsum_nat.div_const (k : ℝ)).div_atTop tendsto_natCast_atTop_atTop
  have hlim := (tendsto_const_nhds (x := ((k : ℝ) - 1) / k)).add hcorr
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [integral_norm_mconvolutionPower_freeWalkStep]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [k, p]
  field_simp

/-- **The speed of the simple random walk on a free group.** With `k = |α|`, the mean word length
satisfies `E|Xₙ|/n → (k - 1)/k`. The limit is positive for `k ≥ 2` and `0` for `k = 1`; for `k = 0`
the step law is the zero measure and both sides are `0`. -/
theorem tendsto_integral_norm_mconvolutionPower_freeWalkStep_div :
    Tendsto (fun n : ℕ ↦ (∫ g, (g.norm : ℝ) ∂(freeWalkStep α).mconvolutionPower n) / n) atTop
      (𝓝 ((Fintype.card α - 1) / Fintype.card α)) := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · rcases isEmpty_or_nonempty α with hα' | ⟨⟨a⟩⟩
    · refine tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp
    · have := uniqueOfSubsingleton a
      simpa using tendsto_integral_norm_mconvolutionPower_freeWalkStep_div_of_unique (α := α)
  · exact tendsto_integral_norm_mconvolutionPower_freeWalkStep_div_of_nontrivial

/-- **The speed of the simple random walk on a free group**, as the rate of escape
`MeasureTheory.Measure.walkSpeed` for the reduced word length: with `k = |α|` it is `(k - 1)/k`.
In particular it is `0` in rank one and positive in every rank `k ≥ 2`. -/
@[simp]
theorem walkSpeed_freeWalkStep :
    (freeWalkStep α).walkSpeed (fun g ↦ (g.norm : ℝ)) =
      (Fintype.card α - 1) / Fintype.card α := by
  have : MeasurableMul₂ (FreeGroup α) := ⟨measurable_of_countable _⟩
  exact tendsto_nhds_unique (tendsto_integral_div_walkSpeed (measurable_of_countable _)
    (fun _ ↦ Nat.cast_nonneg _) (fun g h ↦ by exact_mod_cast norm_mul_le g h)
    (integrable_freeWalkStep _)) tendsto_integral_norm_mconvolutionPower_freeWalkStep_div

end TauCeti
