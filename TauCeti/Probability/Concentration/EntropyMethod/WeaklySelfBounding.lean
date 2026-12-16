/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Probability.Concentration.EntropyMethod.BoundedDifferences
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Weakly self-bounding functions

For `a, b ≥ 0`, a function `f` on a finite product `∀ i, α i` is *weakly `(a, b)`-self-bounding*
with witnesses `g i` when `f ≥ 0`, each `g i ≥ 0` does not depend on the `i`-th coordinate, and
`∑ i, (f - g i) ² ≤ a f + b` everywhere. A self-bounding function is weakly
`(1, 0)`-self-bounding.

If moreover `g i ≤ f` for every `i`, then under a product of probability measures, with
`m = E f`, the variable `f - m` is sub-gamma on the right with variance factor `a m + b` and scale
parameter `a / 2`: for `0 ≤ t < 2 / a`,
`E exp (t (f - m)) ≤ exp ((a m + b) t² / (2 (1 - a t / 2)))`. For `a = 0` this is the
sub-Gaussian bound for one-sided differences in quadratic mean with variance proxy `b`.

Such a function is bounded: changing one coordinate gives `f x ≤ 3 f x' + 2 (a + b + 1)`, so all
exponential moments exist. The proof is the entropy method. For `u ≥ 0`,
`exp (-u) + u - 1 ≤ u² / 2`, and the modified logarithmic Sobolev inequality gives
`Ent (exp (t f)) ≤ (t² / 2) E [(a f + b) exp (t f)]` for `t ≥ 0`. For
`ψ(t) = log E exp (t (f - m))` this is the differential inequality
`(t - a t² / 2) ψ'(t) - ψ(t) ≤ (a m + b) t² / 2`, which the comparison lemma for `ψ / F` with
`F(t) = t / (1 - a t / 2)` solves.

## Main definitions

* `TauCeti.IsWeaklySelfBounding a b f g`: `f` is weakly `(a, b)`-self-bounding with witnesses `g`.

## Main results

* `TauCeti.IsSelfBounding.isWeaklySelfBounding`: a self-bounding function is weakly
  `(1, 0)`-self-bounding.
* `TauCeti.IsWeaklySelfBounding.le_three_mul_update_add`:
  `f x ≤ 3 f (update x i y) + 2 (a + b + 1)`, so `f` is bounded.
* `TauCeti.IsWeaklySelfBounding.le_three_pow_mul_add`:
  `f x ≤ 3 ^ n f y + (3 ^ n - 1) (a + b + 1)` on a product of `n` factors.
* `TauCeti.IsWeaklySelfBounding.integrable_exp_mul`: `exp (t f)` is integrable for every `t`.
* `TauCeti.IsWeaklySelfBounding.entropy_exp_mul_le`:
  `Ent (exp (t f)) ≤ (t² / 2) E [(a f + b) exp (t f)]` for `t ≥ 0`.
* `TauCeti.IsWeaklySelfBounding.cgf_le`:
  `log E exp (t f) ≤ t m + (a m + b) t² / (2 (1 - a t / 2))` for `0 ≤ t < 2 / a`.
* `TauCeti.IsWeaklySelfBounding.hasSubgammaMGF`: `f - m` is sub-gamma with variance factor
  `a m + b` and scale parameter `a / 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §6.11 and Theorem 6.19 (p. 190).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

namespace TauCeti

section Def

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

/-- `f` is weakly `(a, b)`-self-bounding with witnesses `g`: `f ≥ 0`, each `g i ≥ 0` does not
depend on the `i`-th coordinate, and `∑ i, (f - g i) ^ 2 ≤ a f + b`. -/
def IsWeaklySelfBounding (a b : ℝ≥0) (f : (∀ i, α i) → ℝ) (g : ι → (∀ i, α i) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ i x y, g i (Function.update x i y) = g i x) ∧ (∀ i x, 0 ≤ g i x) ∧
    ∀ x, ∑ i, (f x - g i x) ^ 2 ≤ a * f x + b

variable {a b : ℝ≥0} {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- Unfolding `IsWeaklySelfBounding`. -/
theorem isWeaklySelfBounding_def : IsWeaklySelfBounding a b f g ↔
    (∀ x, 0 ≤ f x) ∧ (∀ i x y, g i (Function.update x i y) = g i x) ∧ (∀ i x, 0 ≤ g i x) ∧
      ∀ x, ∑ i, (f x - g i x) ^ 2 ≤ a * f x + b :=
  Iff.rfl

/-- A self-bounding function is weakly `(1, 0)`-self-bounding, since `u ² ≤ u` for
`u ∈ [0, 1]`. -/
theorem IsSelfBounding.isWeaklySelfBounding (h : IsSelfBounding f g) :
    IsWeaklySelfBounding 1 0 f g := by
  refine ⟨h.nonneg, h.update_eq, fun i x ↦ ?_, fun x ↦ ?_⟩
  · -- `f - g i` is one of the nonnegative excesses, whose sum is at most `f`.
    have := (Finset.single_le_sum (fun j _ ↦ sub_nonneg.2 (h.le j x)) (Finset.mem_univ i)).trans
      (h.sum_sub_le x)
    linarith
  · simp only [NNReal.coe_one, one_mul, NNReal.coe_zero, add_zero]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (h.sum_sub_le x)
    have h₀ := sub_nonneg.2 (h.le i x)
    nlinarith [h.sub_le_one i x]

namespace IsWeaklySelfBounding

/-- A weakly self-bounding function is nonnegative. -/
theorem nonneg (h : IsWeaklySelfBounding a b f g) (x : ∀ i, α i) : 0 ≤ f x :=
  h.1 x

/-- The witness `g i` of a weakly self-bounding function does not depend on the `i`-th
coordinate. -/
theorem update_eq (h : IsWeaklySelfBounding a b f g) (i : ι) (x : ∀ i, α i) (y : α i) :
    g i (Function.update x i y) = g i x :=
  h.2.1 i x y

/-- The witnesses of a weakly self-bounding function are nonnegative. -/
theorem witness_nonneg (h : IsWeaklySelfBounding a b f g) (i : ι) (x : ∀ i, α i) :
    0 ≤ g i x :=
  h.2.2.1 i x

/-- The squared excesses of a weakly `(a, b)`-self-bounding function over its witnesses sum to at
most `a f + b`. -/
theorem sum_sq_sub_le (h : IsWeaklySelfBounding a b f g) (x : ∀ i, α i) :
    ∑ i, (f x - g i x) ^ 2 ≤ a * f x + b :=
  h.2.2.2 x

/-- The excess of a weakly `(a, b)`-self-bounding function over a witness is at most half the
function plus a constant: `|f - g i| ≤ f / 2 + (a + b + 1) / 2`. -/
theorem abs_sub_le (h : IsWeaklySelfBounding a b f g) (i : ι) (x : ∀ i, α i) :
    |f x - g i x| ≤ f x / 2 + (a + b + 1) / 2 := by
  have hx : (f x - g i x) ^ 2 ≤ a * f x + b :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (f x - g j x)) (Finset.mem_univ i)).trans
      (h.sum_sq_sub_le x)
  have ha := a.coe_nonneg
  have hb := b.coe_nonneg
  have hf := h.nonneg x
  -- `4 (a f + b) ≤ (f + a + b + 1) ²`, by `4 a f ≤ (f + a) ²` and `4 b ≤ (b + 1) ²`.
  refine abs_le_of_sq_le_sq (hx.trans ?_) (by linarith)
  nlinarith [sq_nonneg (f x - a), sq_nonneg ((b : ℝ) - 1)]

/-- Changing one coordinate decreases a weakly `(a, b)`-self-bounding function by at most a factor
`3` and an additive constant: `f x ≤ 3 f (update x i y) + 2 (a + b + 1)`. -/
theorem le_three_mul_update_add (h : IsWeaklySelfBounding a b f g) (i : ι) (x : ∀ i, α i)
    (y : α i) : f x ≤ 3 * f (Function.update x i y) + 2 * (a + b + 1) := by
  -- Compare both values with `g i x = g i (update x i y)`.
  have h₁ := (abs_le.1 (h.abs_sub_le i x)).2
  have h₂ := (abs_le.1 (h.abs_sub_le i (Function.update x i y))).1
  rw [h.update_eq] at h₂
  linarith

/-- A weakly `(a, b)`-self-bounding function on a product of `n` factors is bounded in terms of
any one of its values: `f x ≤ 3 ^ n f y + (3 ^ n - 1) (a + b + 1)`. -/
theorem le_three_pow_mul_add (h : IsWeaklySelfBounding a b f g) (x y : ∀ i, α i) :
    f x ≤ 3 ^ Fintype.card ι * f y + (3 ^ Fintype.card ι - 1) * (a + b + 1) := by
  suffices ∀ s : Finset ι,
      f x ≤ 3 ^ s.card * f (s.piecewise y x) + (3 ^ s.card - 1) * (a + b + 1) by
    simpa [Finset.piecewise_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, pow_succ]
    have := mul_le_mul_of_nonneg_left (h.le_three_mul_update_add i (s.piecewise y x) (y i))
      (pow_nonneg zero_le_three s.card)
    linarith

end IsWeaklySelfBounding

end Def

namespace IsWeaklySelfBounding

section Integrable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsFiniteMeasure (P i)]
  {a b : ℝ≥0} {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- Under a product of finite measures, every real number lies in the interior of the set where
`exp (t f)` is integrable, when `f` is weakly self-bounding and almost everywhere measurable,
since `f` is bounded. -/
theorem mem_interior_integrableExpSet (h : IsWeaklySelfBounding a b f g)
    (hf : AEMeasurable f (Measure.pi P)) (t : ℝ) :
    t ∈ interior (integrableExpSet f (Measure.pi P)) := by
  rcases isEmpty_or_nonempty (∀ i, α i) with hα | ⟨⟨x₀⟩⟩
  · simp [integrableExpSet]
  rw [integrableExpSet_eq_univ_of_mem_Icc hf
    (ae_of_all _ fun x ↦ ⟨h.nonneg x, h.le_three_pow_mul_add x x₀⟩), interior_univ]
  exact mem_univ t

/-- Under a product of finite measures, `exp (t f)` is integrable for every real `t` when `f` is
weakly self-bounding and almost everywhere measurable. -/
theorem integrable_exp_mul (h : IsWeaklySelfBounding a b f g)
    (hf : AEMeasurable f (Measure.pi P)) (t : ℝ) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) :=
  interior_subset (h.mem_interior_integrableExpSet hf t)

/-- Under a product of finite measures, `f exp (t f)` is integrable for every real `t` when `f` is
weakly self-bounding and almost everywhere measurable. -/
theorem integrable_mul_exp_mul (h : IsWeaklySelfBounding a b f g)
    (hf : AEMeasurable f (Measure.pi P)) (t : ℝ) :
    Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (h.mem_interior_integrableExpSet hf t) 1

/-- An almost everywhere measurable weakly self-bounding function is integrable under a product of
finite measures. -/
theorem integrable (h : IsWeaklySelfBounding a b f g)
    (hf : AEMeasurable f (Measure.pi P)) : Integrable f (Measure.pi P) :=
  integrable_of_mem_interior_integrableExpSet (h.mem_interior_integrableExpSet hf 0)

end Integrable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {a b : ℝ≥0} {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- **The entropy bound for weakly self-bounding functions.** For a weakly `(a, b)`-self-bounding
function with measurable witnesses below it, `Ent (exp (t f)) ≤ (t² / 2) E [(a f + b) exp (t f)]`
for every `t ≥ 0`. -/
theorem entropy_exp_mul_le (h : IsWeaklySelfBounding a b f g) (hle : ∀ i x, g i x ≤ f x)
    (hf : AEMeasurable f (Measure.pi P)) (hg : ∀ i, Measurable (g i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
      t ^ 2 / 2 * ∫ x, (a * f x + b) * exp (t * f x) ∂(Measure.pi P) := by
  obtain ⟨f', hf', hff'⟩ := hf
  have hexp := h.integrable_exp_mul ⟨f', hf', hff'⟩ t
  have hfexp := h.integrable_mul_exp_mul ⟨f', hf', hff'⟩ t
  have hV : Integrable (fun x ↦ (a * f x + b) * exp (t * f x)) (Measure.pi P) := by
    refine ((hfexp.const_mul a).add (hexp.const_mul b)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have key := entropy_exp_le_integral_mul_of_sum_sq_le hf' hg h.update_eq
    (by filter_upwards [hff'] with x hx i using hx ▸ hle i x) (V := fun x ↦ a * f' x + b)
    (by filter_upwards [hff'] with x hx using hx ▸ h.sum_sq_sub_le x) ht
    (hfexp.congr (hff'.mono fun x hx ↦ by simp only [hx]))
    (hV.congr (hff'.mono fun x hx ↦ by simp only [hx]))
  rwa [Measure.entropy_congr_ae _ (g := fun x ↦ exp (t * f' x))
      (hff'.mono fun x hx ↦ by simp only [hx]),
    integral_congr_ae (g := fun x ↦ (a * f' x + b) * exp (t * f' x))
      (hff'.mono fun x hx ↦ by simp only [hx])]

/-- **The differential inequality for weakly self-bounding functions.** For a weakly
`(a, b)`-self-bounding function with measurable witnesses below it, with `m = E f` and
`K = log E exp (s f)`, for every `s ≥ 0`:
`s (1 - a s / 2) (K'(s) - m) - (K(s) - s m) ≤ (a m + b) s² / 2`. -/
theorem mul_deriv_cgf_sub_cgf_le (h : IsWeaklySelfBounding a b f g) (hle : ∀ i x, g i x ≤ f x)
    (hf : AEMeasurable f (Measure.pi P)) (hg : ∀ i, Measurable (g i)) {s : ℝ} (hs : 0 ≤ s) :
    s * (1 - a / 2 * s) * (deriv (cgf f (Measure.pi P)) s - ∫ x, f x ∂(Measure.pi P)) -
        (cgf f (Measure.pi P) s - s * ∫ x, f x ∂(Measure.pi P)) ≤
      (a * ∫ x, f x ∂(Measure.pi P) + b) * s ^ 2 / 2 := by
  have hi := h.mem_interior_integrableExpSet hf s
  have hexp := h.integrable_exp_mul hf s
  -- Divide `Ent (exp (s f)) = s D - M log M ≤ (s² / 2) (a D + b M)` by `M = E exp (s f)`.
  have hsplit : ∫ x, (a * f x + b) * exp (s * f x) ∂(Measure.pi P) =
      a * ∫ x, f x * exp (s * f x) ∂(Measure.pi P) + b * mgf f (Measure.pi P) s := by
    simp only [add_mul, mul_assoc]
    rw [integral_add ((h.integrable_mul_exp_mul hf s).const_mul _) (hexp.const_mul _),
      integral_const_mul, integral_const_mul, mgf]
  have hent := h.entropy_exp_mul_le hle hf hg hs
  rw [hsplit, entropy_exp_mul_eq] at hent
  rw [deriv_cgf hi, cgf]
  set M := mgf f (Measure.pi P) s
  set D := ∫ x, f x * exp (s * f x) ∂(Measure.pi P)
  have hM : 0 < M := mgf_pos hexp
  set q := D / M
  have hDq : D = q * M := (div_mul_cancel₀ _ hM.ne').symm
  have hq : s * q - log M ≤ s ^ 2 / 2 * (a * q + b) := by
    rw [hDq] at hent
    nlinarith
  linarith

/-- **The cumulant generating function of a weakly self-bounding function.** For a weakly
`(a, b)`-self-bounding function with measurable witnesses below it, with `m = E f`,
`log E exp (t f) ≤ t m + (a m + b) t² / (2 (1 - a t / 2))` for `0 ≤ t` with `a t / 2 < 1`. -/
theorem cgf_le (h : IsWeaklySelfBounding a b f g) (hle : ∀ i x, g i x ≤ f x)
    (hf : AEMeasurable f (Measure.pi P)) (hg : ∀ i, Measurable (g i)) {t : ℝ} (ht : 0 ≤ t)
    (hat : a / 2 * t < 1) :
    cgf f (Measure.pi P) t ≤ t * ∫ x, f x ∂(Measure.pi P) +
      (a * ∫ x, f x ∂(Measure.pi P) + b) * t ^ 2 / (2 * (1 - a / 2 * t)) := by
  set m := ∫ x, f x ∂(Measure.pi P)
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hi := h.mem_interior_integrableExpSet hf
  -- Compare `ψ(s) = K(s) - s m` with `F(s) = s / (1 - a s / 2)` on `(0, t')`, `a t' / 2 < 1`.
  set ψ : ℝ → ℝ := fun s ↦ cgf f (Measure.pi P) s - s * m
  set F : ℝ → ℝ := fun s ↦ s / (1 - a / 2 * s)
  set t' := t + (1 - a / 2 * t) / (a / 2 + 1)
  have hD (s : ℝ) (hs : s < t') : 0 < 1 - a / 2 * s := by
    have h₁ : a / 2 * t' = 1 - (1 - a / 2 * t) / (a / 2 + 1) := by
      simp only [t']
      field_simp
      ring
    have h₂ : 0 < (1 - a / 2 * t) / (a / 2 + 1) := div_pos (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs.le (by positivity : (0 : ℝ) ≤ a / 2)]
  have hψ (s : ℝ) : HasDerivAt ψ (deriv (cgf f (Measure.pi P)) s - m) s :=
    ((analyticAt_cgf (hi s)).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' s).mul_const m)).congr_deriv (by rw [one_mul])
  have hF (s : ℝ) (hs : s < t') : HasDerivAt F (1 / (1 - a / 2 * s) ^ 2) s :=
    ((hasDerivAt_id' s).div (((hasDerivAt_id' s).const_mul _).const_sub 1)
      (hD s hs).ne').congr_deriv (by ring)
  have hlim : Tendsto (fun s ↦ ψ s / F s) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := ((tendsto_cgf_div_nhdsGT_zero (h.integrable hf) one_pos
      (h.integrable_exp_mul hf 1)).sub_const m).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 1 (by simp)) :
          Tendsto (fun s : ℝ ↦ 1 - a / 2 * s) (𝓝[>] 0) (𝓝 1))
    rw [sub_self, zero_mul] at h₁
    refine (tendsto_congr' ?_).1 h₁
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [ψ, F, div_div_eq_mul_div]
    field_simp
  have key := le_mul_integral_of_differential_ineq (a := 0) (b := t') (f := F) (G := ψ)
    (g := fun _ ↦ (a * m + b) / 2) (fun s hs ↦ (hF s hs.2).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ div_pos hs.1 (hD s hs.2))
    (fun s _ ↦ (hψ s).differentiableAt.differentiableWithinAt) continuousOn_const hlim
    (fun s hs ↦ ?_) t ⟨ht, lt_add_of_pos_right t (div_pos (by linarith) (by positivity))⟩
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ψ, F] at key
    linarith [show t / (1 - a / 2 * t) * (t * ((a * m + b) / 2)) =
      (a * m + b) * t ^ 2 / (2 * (1 - a / 2 * t)) by rw [mul_comm 2, ← div_div]; ring]
  · -- Multiply the differential inequality by `1 / (1 - a s / 2) ^ 2`.
    have hmain := h.mul_deriv_cgf_sub_cgf_le hle hf hg hs.1.le
    rw [(hψ s).deriv, (hF s hs.2).deriv, div_pow, div_mul_eq_mul_div (s ^ 2),
      le_div_iff₀ (pow_pos (hD s hs.2) 2)]
    dsimp only [F, ψ]
    have hu := (hD s hs.2).ne'
    generalize 1 - a / 2 * s = u at hu hmain ⊢
    have hl (X Y : ℝ) : (s / u * X - 1 / u ^ 2 * Y) * u ^ 2 = s * u * X - Y := by field_simp
    linarith [hl (deriv (cgf f (Measure.pi P)) s - m) (cgf f (Measure.pi P) s - s * m)]

/-- **Weakly self-bounding functions are sub-gamma.** Let `f` be weakly `(a, b)`-self-bounding on
a finite product of probability spaces, almost everywhere measurable, with measurable witnesses
`g i ≤ f`. With `m = E f`, the variable `f - m` is sub-gamma on the right with variance factor
`a m + b` and scale parameter `a / 2`: for `0 ≤ t` with `a t / 2 < 1`, `exp (t (f - m))` is
integrable and `E exp (t (f - m)) ≤ exp ((a m + b) t² / (2 (1 - a t / 2)))`.

The integrability of `f` is not assumed: `f` is bounded. -/
theorem hasSubgammaMGF (h : IsWeaklySelfBounding a b f g) (hfm : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) (hle : ∀ i x, g i x ≤ f x) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P))
      (a * (∫ y, f y ∂(Measure.pi P)).toNNReal + b) (a / 2) (Measure.pi P) := by
  have hm : 0 ≤ ∫ y, f y ∂(Measure.pi P) := integral_nonneg h.nonneg
  refine ⟨fun t _ _ ↦ integrable_exp_mul_sub_const_iff.2 (h.integrable_exp_mul hfm t),
    fun t ht hat ↦ ?_⟩
  push_cast [Real.coe_toNNReal _ hm] at hat ⊢
  rw [mgf_sub_const, ← exp_cgf (h.integrable_exp_mul hfm t), ← exp_add, exp_le_exp]
  have := h.cgf_le hle hfm hg ht hat
  linarith

end IsWeaklySelfBounding

end TauCeti
