/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
public import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev
public import TauCeti.Probability.Moments.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Self-bounding functions

A function `f` on a finite product `∀ i, α i` is *self-bounding* with witnesses `g i` when each
`g i` does not depend on the `i`-th coordinate, `0 ≤ f - g i ≤ 1`, and `∑ i, (f - g i) ≤ f`.
Such a function is nonnegative and changes by at most `1` when one coordinate changes, so it is
bounded. Under a product of probability measures, with `m = E f` and `φ(t) = exp t - t - 1`, the
moment generating function of `f - m` is bounded by that of a centred Poisson variable of mean
`m`: `E exp (t (f - m)) ≤ exp (φ(t) m)` for every real `t`. By Chernoff's bound both tails are
bounded through Bennett's function `h(u) = (1 + u) log (1 + u) - u`:
`P(f ≥ m + t) ≤ exp (-m h(t / m))` and `P(f ≤ m - t) ≤ exp (-m h(-t / m))` for `t ≥ 0`.

The proof is the entropy method. Since `φ` is convex with `φ(0) = 0`,
`φ(-t u) ≤ u φ(-t)` for `u ∈ [0, 1]`, and the modified logarithmic Sobolev inequality gives
`Ent (exp (t f)) ≤ φ(-t) E[f exp (t f)]`. For the cumulant generating function `K` of `f` this is
the differential inequality `(1 - exp (-t)) K'(t) ≤ K(t)`, whose solution with `K(0) = 0` and
`K'(0) = m` is bounded by `m (exp t - 1)`, on both sides of `0`.

## Main definitions

* `TauCeti.IsSelfBounding f g`: `f` is self-bounding with witnesses `g`.

## Main results

* `TauCeti.IsSelfBounding.le_add_card`: `f x ≤ f y + card ι`.
* `TauCeti.IsSelfBounding.entropy_exp_mul_le`: `Ent (exp (t f)) ≤ φ(-t) E[f exp (t f)]`.
* `TauCeti.IsSelfBounding.cgf_le`: `log E exp (t f) ≤ m (exp t - 1)`.
* `TauCeti.IsSelfBounding.mgf_le`: `E exp (t (f - m)) ≤ exp (φ(t) m)`, with integrability.
* `TauCeti.IsSelfBounding.measureReal_ge_le`: the upper tail `exp (-m h(t / m))`.
* `TauCeti.IsSelfBounding.measureReal_le_le`: the lower tail `exp (-m h(-t / m))`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §6.7 (p. 181) and Theorem 6.12 (p. 182).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

namespace TauCeti

section Def

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

/-- `f` is self-bounding with witnesses `g`: each `g i` does not depend on the `i`-th coordinate,
`0 ≤ f - g i ≤ 1`, and `∑ i, (f - g i) ≤ f`. -/
def IsSelfBounding (f : (∀ i, α i) → ℝ) (g : ι → (∀ i, α i) → ℝ) : Prop :=
  (∀ i x y, g i (Function.update x i y) = g i x) ∧
    (∀ i x, 0 ≤ f x - g i x ∧ f x - g i x ≤ 1) ∧ ∀ x, ∑ i, (f x - g i x) ≤ f x

variable {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- Unfolding `IsSelfBounding`. -/
theorem isSelfBounding_def : IsSelfBounding f g ↔
    (∀ i x y, g i (Function.update x i y) = g i x) ∧
      (∀ i x, 0 ≤ f x - g i x ∧ f x - g i x ≤ 1) ∧ ∀ x, ∑ i, (f x - g i x) ≤ f x :=
  Iff.rfl

namespace IsSelfBounding

/-- The witness `g i` of a self-bounding function does not depend on the `i`-th coordinate. -/
theorem update_eq (h : IsSelfBounding f g) (i : ι) (x : ∀ i, α i) (y : α i) :
    g i (Function.update x i y) = g i x :=
  h.1 i x y

/-- The witnesses of a self-bounding function lie below it. -/
theorem le (h : IsSelfBounding f g) (i : ι) (x : ∀ i, α i) : g i x ≤ f x :=
  sub_nonneg.1 (h.2.1 i x).1

/-- A self-bounding function exceeds each witness by at most `1`. -/
theorem sub_le_one (h : IsSelfBounding f g) (i : ι) (x : ∀ i, α i) : f x - g i x ≤ 1 :=
  (h.2.1 i x).2

/-- The excesses of a self-bounding function over its witnesses sum to at most the function. -/
theorem sum_sub_le (h : IsSelfBounding f g) (x : ∀ i, α i) : ∑ i, (f x - g i x) ≤ f x :=
  h.2.2 x

/-- A self-bounding function is nonnegative. -/
theorem nonneg (h : IsSelfBounding f g) (x : ∀ i, α i) : 0 ≤ f x :=
  (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (h.le i x)).trans (h.sum_sub_le x)

/-- Changing one coordinate decreases a self-bounding function by at most `1`. -/
theorem le_update_add_one (h : IsSelfBounding f g) (i : ι) (x : ∀ i, α i) (y : α i) :
    f x ≤ f (Function.update x i y) + 1 := by
  have h₁ := h.sub_le_one i x
  have h₂ := h.le i (Function.update x i y)
  rw [h.update_eq] at h₂
  linarith

/-- A self-bounding function varies by at most the number of coordinates:
`f x ≤ f y + card ι`. -/
theorem le_add_card (h : IsSelfBounding f g) (x y : ∀ i, α i) :
    f x ≤ f y + Fintype.card ι := by
  suffices ∀ s : Finset ι, f x ≤ f (s.piecewise y x) + s.card by
    simpa [Finset.piecewise_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ]
    linarith [h.le_update_add_one i (s.piecewise y x) (y i)]

end IsSelfBounding

end Def

namespace IsSelfBounding

section Integrable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsFiniteMeasure (P i)]
  {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- Under a product of finite measures, `exp (t f)` is integrable for every real `t` when `f` is
self-bounding and almost everywhere measurable, since `f` is bounded. -/
theorem integrable_exp_mul (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (t : ℝ) : Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) := by
  rcases isEmpty_or_nonempty (∀ i, α i) with hα | ⟨⟨x₀⟩⟩
  · exact .of_isEmpty
  refine Integrable.of_bound (continuous_exp.comp_aestronglyMeasurable
    (hf.aestronglyMeasurable.const_mul t)) (exp (|t| * (f x₀ + Fintype.card ι)))
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  calc t * f x ≤ |t| * |f x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |t| * (f x₀ + Fintype.card ι) := by
      rw [abs_of_nonneg (h.nonneg x)]
      exact mul_le_mul_of_nonneg_left (h.le_add_card x x₀) (abs_nonneg t)

/-- Under a product of finite measures, `exp (t f)` is integrable for every real `t` when `f` is
self-bounding and almost everywhere measurable. -/
theorem integrableExpSet_eq_univ (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P)) :
    integrableExpSet f (Measure.pi P) = univ :=
  eq_univ_of_forall fun s ↦ h.integrable_exp_mul hf s

/-- Every real number is in the interior of the set where `exp (t f)` is integrable, for an
almost everywhere measurable self-bounding function `f` under a product of finite measures. -/
theorem mem_interior_integrableExpSet (h : IsSelfBounding f g)
    (hf : AEMeasurable f (Measure.pi P)) (t : ℝ) :
    t ∈ interior (integrableExpSet f (Measure.pi P)) := by
  rw [h.integrableExpSet_eq_univ hf, interior_univ]
  exact mem_univ t

/-- An almost everywhere measurable self-bounding function is integrable under a product of finite
measures. -/
theorem integrable (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P)) :
    Integrable f (Measure.pi P) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (h.mem_interior_integrableExpSet hf 0) 1

end Integrable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- **The entropy bound for self-bounding functions.** For a self-bounding function with
measurable witnesses, `Ent (exp (t f)) ≤ φ(-t) E[f exp (t f)]` with `φ(u) = exp u - u - 1`, for
every real `t`. -/
theorem entropy_exp_mul_le (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) (t : ℝ) :
    (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
      (exp (-t) + t - 1) * ∫ x, f x * exp (t * f x) ∂(Measure.pi P) := by
  obtain ⟨f', hf', hff'⟩ := hf
  have hfexp : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P) := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (h.mem_interior_integrableExpSet ⟨f', hf', hff'⟩ t) 1
  have hφ : 0 ≤ exp (-t) + t - 1 := by linarith [add_one_le_exp (-t)]
  have hnn (x : ∀ i, α i) : 0 ≤ (exp (-t) + t - 1) * (f x * exp (t * f x)) :=
    mul_nonneg hφ (mul_nonneg (h.nonneg x) (exp_pos _).le)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_const_mul (exp (-t) + t - 1) _ ▸
    integral_nonneg hnn), Measure.entropy_congr_ae _
      (g := fun x ↦ exp (t * f' x)) (hff'.mono fun x hx ↦ by simp only [hx])]
  refine (entropy_exp_le_sum_lintegral hf' hg h.update_eq
    (hfexp.congr (hff'.mono fun x hx ↦ by simp only [hx]))).trans ?_
  rw [← lintegral_finsetSum' _ (fun i _ ↦ by fun_prop), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hfexp.const_mul _) (.of_forall hnn)]
  refine lintegral_mono_ae ?_
  filter_upwards [hff'] with x hx
  rw [← hx, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp (-(t * (f x - g i x)))])]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `φ(-t u) ≤ u φ(-t)` for `u = f x - g i x ∈ [0, 1]`, by convexity of `exp`.
  have hconv (i : ι) : exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1 ≤
      (f x - g i x) * (exp (-t) + t - 1) := by
    have hu := sub_nonneg.2 (h.le i x)
    have := convexOn_exp.2 (mem_univ (-t)) (mem_univ 0) hu (sub_nonneg.2 (h.sub_le_one i x))
      (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at this
    rw [show -(t * (f x - g i x)) = (f x - g i x) * -t by ring]
    linarith
  calc ∑ i, exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1)
      ≤ ∑ i, exp (t * f x) * ((f x - g i x) * (exp (-t) + t - 1)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hconv i) (exp_pos _).le
    _ = exp (t * f x) * (exp (-t) + t - 1) * ∑ i, (f x - g i x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ exp (t * f x) * (exp (-t) + t - 1) * f x :=
        mul_le_mul_of_nonneg_left (h.sum_sub_le x) (mul_nonneg (exp_pos _).le hφ)
    _ = (exp (-t) + t - 1) * (f x * exp (t * f x)) := by ring

end IsSelfBounding

/-- If `G(0) = G'(0) = 0` and `(exp t - 1) G'(t) ≤ exp t G(t)` for every `t`, then `G ≤ 0`: this
is the comparison lemma with `f(t) = exp t - 1` for `t > 0`, and with `f(u) = 1 - exp (-u)` applied
to `u ↦ G (-u)` for `t < 0`. -/
private theorem le_zero_of_differential_ineq {G : ℝ → ℝ} (hG : Differentiable ℝ G)
    (hG0 : G 0 = 0) (hG'0 : deriv G 0 = 0)
    (hineq : ∀ t, (exp t - 1) * deriv G t ≤ exp t * G t) (t : ℝ) : G t ≤ 0 := by
  -- `G s / (exp s - 1) → 0` at `0`, since `G s / s → 0` and `(exp s - 1) / s → 1`.
  have hlim : Tendsto (fun s ↦ G s / (exp s - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have h₁ := (hG 0).hasDerivAt.tendsto_slope_zero
    have h₂ := ((hasDerivAt_exp 0).sub_const 1).tendsto_slope_zero
    simp only [zero_add, hG0, sub_zero, exp_zero, sub_self, smul_eq_mul, hG'0] at h₁ h₂
    refine ((h₁.div h₂ one_ne_zero).congr' ?_).trans (by rw [zero_div])
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [Pi.div_apply, mul_div_mul_left _ _ (inv_ne_zero hs)]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hf (u : ℝ) : HasDerivAt (fun u ↦ 1 - exp (-u)) (exp (-u)) u := by
      simpa using ((hasDerivAt_neg u).exp).const_sub 1
    have hlim' : Tendsto (fun u ↦ G (-u) / (1 - exp (-u))) (𝓝[>] 0) (𝓝 0) := by
      have hneg : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left
          nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using neg_ne_zero.2 hu.ne'⟩
      have := (hlim.comp hneg).neg
      rw [neg_zero] at this
      refine this.congr fun u ↦ ?_
      simp only [Function.comp_apply]
      rw [← neg_sub, div_neg, neg_neg]
    have := le_mul_integral_of_differential_ineq (b := -t + 1) (G := fun u ↦ G (-u))
      (g := 0) (fun u _ ↦ (hf u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by simpa using exp_lt_one_iff.2 (neg_lt_zero.2 hu.1))
      (hG.comp differentiable_neg).differentiableOn continuousOn_const hlim' (fun u _ ↦ by
          rw [deriv_comp_neg, (hf u).deriv, Pi.zero_apply, mul_zero]
          linarith [hineq (-u)]) (-t) ⟨neg_pos.2 ht, lt_add_one _⟩
    simpa using this
  · exact hG0.le
  · have := le_mul_integral_of_differential_ineq (b := t + 1) (f := fun s ↦ exp s - 1) (g := 0)
      (fun u _ ↦ ((hasDerivAt_exp u).sub_const 1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by simpa using one_lt_exp_iff.2 hu.1)
      hG.differentiableOn continuousOn_const
      (hlim.mono_left (nhdsWithin_mono _ fun s hs ↦ mem_compl_singleton_iff.2 (mem_Ioi.1 hs).ne'))
      (fun u _ ↦ by
        rw [((hasDerivAt_exp u).sub_const 1).deriv, Pi.zero_apply, mul_zero]
        linarith [hineq u]) t ⟨ht, lt_add_one _⟩
    simpa using this

namespace IsSelfBounding

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
  {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ}

/-- **The cumulant generating function of a self-bounding function.** With `m = E f`,
`log E exp (t f) ≤ m (exp t - 1)` for every real `t`. -/
theorem cgf_le (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) (t : ℝ) :
    cgf f (Measure.pi P) t ≤ (∫ x, f x ∂(Measure.pi P)) * (exp t - 1) := by
  set μ := Measure.pi P
  set m := ∫ x, f x ∂μ
  set D : ℝ → ℝ := fun s ↦ ∫ x, f x * exp (s * f x) ∂μ
  have hi := h.mem_interior_integrableExpSet hf
  have hG (s : ℝ) : HasDerivAt (fun s ↦ cgf f μ s - m * (exp s - 1))
      (D s / mgf f μ s - m * exp s) s := by
    have hK := (analyticAt_cgf (hi s)).differentiableAt.hasDerivAt
    rw [deriv_cgf (hi s)] at hK
    exact hK.sub (((hasDerivAt_exp s).sub_const 1).const_mul m)
  refine sub_nonpos.1 (le_zero_of_differential_ineq (fun s ↦ (hG s).differentiableAt)
    (by simp) (by simp [(hG 0).deriv, D, m]) (fun s ↦ ?_) t)
  -- Divide the entropy bound `s D - M log M ≤ φ(-s) D` by `M = E exp (s f) > 0`.
  have hM := mgf_pos (h.integrable_exp_mul hf s)
  have hent := h.entropy_exp_mul_le hf hg s
  rw [entropy_exp_mul_eq] at hent
  rw [(hG s).deriv]
  simp only [cgf]
  set q := D s / mgf f μ s
  have hD : D s = q * mgf f μ s := (div_mul_cancel₀ _ hM.ne').symm
  have hq : (1 - exp (-s)) * q ≤ log (mgf f μ s) := by
    have h₁ : (s * q - log (mgf f μ s)) * mgf f μ s ≤
        ((exp (-s) + s - 1) * q) * mgf f μ s := by
      simp only [D] at hD
      rw [hD] at hent
      linarith
    linarith [le_of_mul_le_mul_right h₁ hM]
  have hexp : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have key : (exp s - 1) * q ≤ exp s * log (mgf f μ s) := by
    rw [show (exp s - 1) * q = exp s * ((1 - exp (-s)) * q) by linear_combination q * hexp]
    exact mul_le_mul_of_nonneg_left hq (exp_pos s).le
  linarith

/-- **The moment generating function of a self-bounding function.** With `m = E f`, for every
real `t`, `exp (t (f - m))` is integrable and `E exp (t (f - m)) ≤ exp ((exp t - t - 1) m)`. -/
theorem mgf_le (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) (t : ℝ) :
    Integrable (fun x ↦ exp (t * (f x - ∫ y, f y ∂(Measure.pi P)))) (Measure.pi P) ∧
      mgf (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) (Measure.pi P) t ≤
        exp ((exp t - t - 1) * ∫ y, f y ∂(Measure.pi P)) := by
  refine ⟨integrable_exp_mul_sub_const_iff.2 (h.integrable_exp_mul hf t), ?_⟩
  rw [mgf_sub_const, ← exp_cgf (h.integrable_exp_mul hf t), ← exp_add, exp_le_exp]
  have := h.cgf_le hf hg t
  nlinarith

/-- **The upper tail of a self-bounding function.** With `m = E f` and Bennett's function `h`,
`P(f ≥ m + t) ≤ exp (-m h(t / m))` for `t ≥ 0`. For `m = 0` the bound is `1`. -/
theorem measureReal_ge_le (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂(Measure.pi P) + t ≤ f x} ≤
      exp (-((∫ y, f y ∂(Measure.pi P)) * bennettH (t / ∫ y, f y ∂(Measure.pi P)))) := by
  set m := ∫ y, f y ∂(Measure.pi P)
  have hm : 0 ≤ m := integral_nonneg h.nonneg
  rcases hm.eq_or_lt with hm0 | hm0
  · rw [← hm0, zero_mul, neg_zero, exp_zero]
    exact measureReal_le_one
  -- Chernoff's bound at `s = log (1 + t / m) ≥ 0`.
  have hu : 0 < 1 + t / m := by positivity
  set s := log (1 + t / m)
  have hs : 0 ≤ s := log_nonneg (by linarith [div_nonneg ht hm0.le])
  have hset : {x | m + t ≤ f x} = {x | t ≤ f x - m} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  rw [hset]
  refine (measure_ge_le_exp_mul_mgf t hs
    (integrable_exp_mul_sub_const_iff.2 (h.integrable_exp_mul hf s))).trans ?_
  have hmgf : mgf (fun x ↦ f x - m) (Measure.pi P) s ≤ exp ((exp s - s - 1) * m) :=
    (h.mgf_le hf hg s).2
  refine (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans_eq ?_
  rw [← exp_add, bennettH_def, exp_log hu]
  congr 1
  linear_combination s * div_mul_cancel₀ t hm0.ne'

/-- **The lower tail of a self-bounding function.** With `m = E f` and Bennett's function `h`,
`P(f ≤ m - t) ≤ exp (-m h(-t / m))` for `t ≥ 0`. For `t > m` the event is null, since `f ≥ 0`. -/
theorem measureReal_le_le (h : IsSelfBounding f g) (hf : AEMeasurable f (Measure.pi P))
    (hg : ∀ i, Measurable (g i)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂(Measure.pi P) - t} ≤
      exp (-((∫ y, f y ∂(Measure.pi P)) * bennettH (-(t / ∫ y, f y ∂(Measure.pi P))))) := by
  set m := ∫ y, f y ∂(Measure.pi P)
  have hset : {x | f x ≤ m - t} = {x | f x - m ≤ -t} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  -- Chernoff's bound at a parameter `s ≤ 0`.
  have hchernoff (s : ℝ) (hs : s ≤ 0) :
      (Measure.pi P).real {x | f x ≤ m - t} ≤ exp (s * t + (exp s - s - 1) * m) := by
    rw [hset]
    refine (measure_le_le_exp_mul_mgf (-t) hs
      (integrable_exp_mul_sub_const_iff.2 (h.integrable_exp_mul hf s))).trans ?_
    have hmgf : mgf (fun x ↦ f x - m) (Measure.pi P) s ≤ exp ((exp s - s - 1) * m) :=
      (h.mgf_le hf hg s).2
    refine (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  rcases lt_trichotomy t m with htm | heq | htm
  · -- `t < m`: take `s = log (1 - t / m)`.
    have hm0 : 0 < m := ht.trans_lt htm
    have hu : 0 < 1 + -(t / m) := by rw [← sub_eq_add_neg, sub_pos, div_lt_one hm0]; exact htm
    refine (hchernoff (log (1 + -(t / m)))
      (log_nonpos hu.le (by linarith [div_nonneg ht hm0.le]))).trans_eq ?_
    rw [bennettH_def, exp_log hu]
    congr 1
    field_simp
    ring
  · -- `t = m`: let `s → -∞` in `exp (s m + (exp s - s - 1) m) = exp (m (exp s - 1))`.
    rw [← heq] at hchernoff ⊢
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, zero_div, neg_zero, bennettH_zero, mul_zero, neg_zero, exp_zero]
      exact measureReal_le_one
    rw [div_self h0.ne', bennettH_neg_one, mul_one]
    have hlim : Tendsto (fun s ↦ exp (s * t + (exp s - s - 1) * t)) atBot (𝓝 (exp (-t))) := by
      have hfun : (fun s ↦ exp (s * t + (exp s - s - 1) * t)) =
          fun s ↦ exp (t * (exp s - 1)) := by
        ext s
        ring_nf
      rw [hfun]
      refine (continuous_exp.tendsto _).comp ?_
      simpa using (tendsto_exp_atBot.sub_const 1).const_mul t
    exact ge_of_tendsto hlim ((eventually_le_atBot 0).mono hchernoff)
  · -- `t > m`: the event is null, since `f ≥ 0`.
    have hnull : {x | f x ≤ m - t} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : f x ≤ m - t) ↦ by linarith [h.nonneg x]
    rw [hnull, measureReal_empty]
    exact (exp_pos _).le

end IsSelfBounding

end TauCeti
