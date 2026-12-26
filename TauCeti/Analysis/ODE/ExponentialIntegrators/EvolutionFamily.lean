/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.ODE.Gronwall.Discrete

/-!
# Evolution families and mild solutions

The linear part of a semilinear evolution equation `x' = A(t) x + b(t) F(t, x)` on a real normed
space `E` is encoded by its solution operators `U t s : E →L[ℝ] E`, from time `s` to time `t`.
This file defines

* `TauCeti.ExponentialIntegrators.IsEvolutionFamily U`: `U t t = 1`, `U t r ∘ U r s = U t s` for
  `s ≤ r ≤ t`, and `(t, s) ↦ U t s v` is continuous on `{s ≤ t}` for every `v`;
* `TauCeti.ExponentialIntegrators.HasGrowthBound U M ω`: `‖U t s‖ ≤ M exp (ω (t - s))` for
  `s ≤ t`;
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn U b F x a c`: on a complete space `E`, the
  variation-of-constants identity `x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r))` for
  `a ≤ s ≤ t ≤ c`, with an interval integrable integrand.

These notions cover bounded time-dependent linear parts and strongly continuous semigroups alike,
and they are the setting of the error analysis of exponential integrators, whose constants
depend on the growth bound `(M, ω)` and not on the size of the linear part.

The main analytic result here is
`TauCeti.ExponentialIntegrators.IsEvolutionFamily.continuousOn_apply`: under a growth bound, the
integrand `r ↦ U t r (g r)` of a variation-of-constants formula is continuous on `[s, t]` for
every `g` continuous there, although `U` is only strongly continuous. For the error analysis of
one-step methods, `TauCeti.ExponentialIntegrators.IsEvolutionFamily.eq_apply_add_sum` is the
discrete variation-of-constants formula, writing the `n`-th term of any sequence as its propagated
initial term plus its propagated deviations from the family over each step,
`TauCeti.ExponentialIntegrators.IsEvolutionFamily.norm_le_exp_mul_of_norm_apply_sub_le` bounds
the terms of a sequence whose propagated deviations over each step are at most linear in its
norm, and `TauCeti.ExponentialIntegrators.HasGrowthBound.norm_integral_smul_apply_le` bounds a
variation-of-constants integral by the growth bound. The trivial family
`U t s = 1` is an evolution family, and for it, with `b = 1`, a mild solution on a Banach space is
a solution of the integral equation `x t = x s + ∫ r in s..t, F r (x r)` with an interval
integrable integrand
(`TauCeti.ExponentialIntegrators.isMildSolutionOn_one_iff`).

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, equation (2.19) for the variation-of-constants formula with a constant generator.
-/

public section

open Set MeasureTheory Filter Topology

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `U t s` is an evolution family: the solution operator over an interval of length zero is the
identity, solution operators compose along consecutive intervals, and `(t, s) ↦ U t s v` is
continuous on `{(t, s) | s ≤ t}` for every vector `v`. The values of `U t s` for `t < s` are
not constrained. -/
structure IsEvolutionFamily (U : ℝ → ℝ → E →L[ℝ] E) : Prop where
  /-- The solution operator over an interval of length zero is the identity. -/
  apply_self : ∀ t, U t t = 1
  /-- Composition along consecutive intervals `s ≤ r ≤ t`. -/
  comp : ∀ s r t, s ≤ r → r ≤ t → (U t r).comp (U r s) = U t s
  /-- Strong continuity on `{(t, s) | s ≤ t}`. -/
  continuousOn : ∀ v : E, ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2 v) {p | p.2 ≤ p.1}

/-- The growth bound `‖U t s‖ ≤ M exp (ω (t - s))` for `s ≤ t`. -/
def HasGrowthBound (U : ℝ → ℝ → E →L[ℝ] E) (M ω : ℝ) : Prop :=
  ∀ s t, s ≤ t → ‖U t s‖ ≤ M * Real.exp (ω * (t - s))

/-- `x` is a mild solution on `[a, c]` of the semilinear equation with evolution family `U`,
scalar weight `b` and nonlinearity `F`: for `a ≤ s ≤ t ≤ c`, the integrand
`r ↦ b r • U t r (F r (x r))` is interval integrable on `[s, t]` and
`x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r))`.

The predicate requires `E` to be complete and the integrand to be integrable, so the integral is
never the default zero value assigned by Bochner integration to non-integrable functions or on
incomplete spaces. -/
def IsMildSolutionOn (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (x : ℝ → E)
    (a c : ℝ) : Prop :=
  CompleteSpace E ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ c →
    IntervalIntegrable (fun r ↦ b r • U t r (F r (x r))) volume s t ∧
      x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r))

variable {U V : ℝ → ℝ → E →L[ℝ] E} {M ω : ℝ}

/-- The defining property of a growth bound. -/
theorem hasGrowthBound_iff :
    HasGrowthBound U M ω ↔ ∀ s t, s ≤ t → ‖U t s‖ ≤ M * Real.exp (ω * (t - s)) :=
  Iff.rfl

/-- The defining property of a mild solution. -/
theorem isMildSolutionOn_iff {b : ℝ → ℝ} {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ} :
    IsMildSolutionOn U b F x a c ↔ CompleteSpace E ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ c →
      IntervalIntegrable (fun r ↦ b r • U t r (F r (x r))) volume s t ∧
        x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r)) :=
  Iff.rfl

namespace IsEvolutionFamily

/-- The solution operator over an interval of length zero fixes every vector. -/
@[simp]
theorem apply_self_apply (hU : IsEvolutionFamily U) (t : ℝ) (v : E) : U t t v = v := by
  rw [hU.apply_self, one_apply_eq_self]

/-- The composition law, applied to a vector. -/
theorem comp_apply {s r t : ℝ} (hU : IsEvolutionFamily U) (hsr : s ≤ r) (hrt : r ≤ t) (v : E) :
    U t r (U r s v) = U t s v := by
  rw [← ContinuousLinearMap.comp_apply, hU.comp s r t hsr hrt]

/-- Whether a family is an evolution family depends only on its values on `{(t, s) | s ≤ t}`: a
family agreeing with an evolution family there is again one. -/
theorem congr (hU : IsEvolutionFamily U) (h : ∀ s t, s ≤ t → V t s = U t s) :
    IsEvolutionFamily V where
  apply_self t := (h t t le_rfl).trans (hU.apply_self t)
  comp s r t hsr hrt := by rw [h r t hrt, h s r hsr, h s t (hsr.trans hrt), hU.comp s r t hsr hrt]
  continuousOn v := (hU.continuousOn v).congr fun p hp ↦ by rw [h p.2 p.1 hp]

/-- For fixed final time `t`, the map `s ↦ U t s v` is continuous on `(-∞, t]`. -/
theorem continuousOn_right (hU : IsEvolutionFamily U) (t : ℝ) (v : E) :
    ContinuousOn (fun s ↦ U t s v) (Iic t) :=
  (hU.continuousOn v).comp (Continuous.prodMk_right t).continuousOn fun _ hs ↦ hs

/-- For fixed initial time `s`, the map `t ↦ U t s v` is continuous on `[s, ∞)`. -/
theorem continuousOn_left (hU : IsEvolutionFamily U) (s : ℝ) (v : E) :
    ContinuousOn (fun t ↦ U t s v) (Ici s) :=
  (hU.continuousOn v).comp (Continuous.prodMk_left s).continuousOn fun _ ht ↦ ht

end IsEvolutionFamily

namespace HasGrowthBound

/-- The operator-norm estimate of a growth bound. -/
theorem norm_le (hb : HasGrowthBound U M ω) {s t : ℝ} (hst : s ≤ t) :
    ‖U t s‖ ≤ M * Real.exp (ω * (t - s)) :=
  hb s t hst

/-- The growth bound applied to a vector. -/
theorem norm_apply_le (hb : HasGrowthBound U M ω) {s t : ℝ} (hst : s ≤ t) (v : E) :
    ‖U t s v‖ ≤ M * Real.exp (ω * (t - s)) * ‖v‖ :=
  (U t s).le_of_opNorm_le (hb.norm_le hst) v

/-- The constant of a growth bound is nonnegative. -/
theorem nonneg (hb : HasGrowthBound U M ω) : 0 ≤ M := by
  simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using
    (norm_nonneg _).trans (hb.norm_le (le_refl 0))

/-- For an evolution family on a nontrivial space, the constant of a growth bound is at least
one, because `U t t = 1`. -/
theorem one_le [Nontrivial E] (hU : IsEvolutionFamily U) (hb : HasGrowthBound U M ω) : 1 ≤ M := by
  simpa only [hU.apply_self, norm_one, sub_self, mul_zero, Real.exp_zero, mul_one] using
    hb.norm_le (le_refl 0)

/-- A growth bound persists when the constant and the rate are increased. In particular, a
bound with a negative rate `ω` gives the bound with rate `max ω 0`. -/
theorem mono {M' ω' : ℝ} (hb : HasGrowthBound U M ω) (hM : M ≤ M') (hω : ω ≤ ω') :
    HasGrowthBound U M' ω' := fun _ _ hst ↦
  (hb.norm_le hst).trans (mul_le_mul hM (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hω (sub_nonneg.2 hst))) (Real.exp_pos _).le
    (hb.nonneg.trans hM))

/-- A growth bound depends only on the values of the family on `{(t, s) | s ≤ t}`. -/
theorem congr (hb : HasGrowthBound U M ω) (h : ∀ s t, s ≤ t → V t s = U t s) :
    HasGrowthBound V M ω := fun s t hst ↦ by
  rw [h s t hst]
  exact hb.norm_le hst

/-- On `[s, t]`, a growth bound bounds `‖U t r‖` uniformly by `M exp (|ω| (t - s))`. -/
theorem norm_le_of_mem_Icc (hb : HasGrowthBound U M ω) {s r t : ℝ} (hr : r ∈ Icc s t) :
    ‖U t r‖ ≤ M * Real.exp (|ω| * (t - s)) := by
  have hrate : ω * (t - r) ≤ |ω| * (t - s) :=
    (mul_le_mul_of_nonneg_right (le_abs_self ω) (sub_nonneg.2 hr.2)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (abs_nonneg ω))
  exact (hb.norm_le hr.2).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hrate) hb.nonneg)

end HasGrowthBound

/-- **Continuity of the variation-of-constants integrand.** If `U` is an evolution family with a
growth bound and `g` is continuous on `[s, t]`, then `r ↦ U t r (g r)` is continuous on `[s, t]`.
The family is only strongly continuous; the growth bound supplies the uniform operator bound
needed to let the vector move. -/
theorem IsEvolutionFamily.continuousOn_apply (hU : IsEvolutionFamily U)
    (hb : HasGrowthBound U M ω) {g : ℝ → E} {s t : ℝ} (hg : ContinuousOn g (Icc s t)) :
    ContinuousOn (fun r ↦ U t r (g r)) (Icc s t) := fun r₀ hr₀ ↦
  ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
    (eventually_nhdsWithin_of_forall fun _ hr ↦ hb.norm_le_of_mem_Icc hr)
    ((hU.continuousOn_right t (g r₀)).mono Icc_subset_Iic_self r₀ hr₀) (hg r₀ hr₀)

/-- The weighted variation-of-constants integrand `r ↦ b r • U t r (g r)` is continuous on
`[s, t]` when `b` and `g` are. -/
theorem IsEvolutionFamily.continuousOn_smul_apply (hU : IsEvolutionFamily U)
    (hb : HasGrowthBound U M ω) {b : ℝ → ℝ} {g : ℝ → E} {s t : ℝ}
    (hbc : ContinuousOn b (Icc s t)) (hg : ContinuousOn g (Icc s t)) :
    ContinuousOn (fun r ↦ b r • U t r (g r)) (Icc s t) :=
  hbc.smul (hU.continuousOn_apply hb hg)

/-- The weighted variation-of-constants integrand `r ↦ b r • U t r (g r)` is interval
integrable on `[s, t]` when `b` and `g` are continuous there. -/
theorem IsEvolutionFamily.intervalIntegrable_smul_apply (hU : IsEvolutionFamily U)
    (hb : HasGrowthBound U M ω) {b : ℝ → ℝ} {g : ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hbc : ContinuousOn b (Icc s t)) (hg : ContinuousOn g (Icc s t)) :
    IntervalIntegrable (fun r ↦ b r • U t r (g r)) volume s t :=
  (hU.continuousOn_smul_apply hb hbc hg).intervalIntegrable_of_Icc hst

/-- The variation-of-constants integrand `r ↦ b r • U t r w` of a fixed vector `w` is interval
integrable on `[s, t]` when the weight `b` is. -/
theorem IsEvolutionFamily.intervalIntegrable_smul_apply_const (hU : IsEvolutionFamily U)
    {b : ℝ → ℝ} {s t : ℝ} (hb : IntervalIntegrable b volume s t) (hst : s ≤ t) (w : E) :
    IntervalIntegrable (fun r ↦ b r • U t r w) volume s t :=
  hb.smul_continuousOn ((hU.continuousOn_right t w).mono
    (by rw [uIcc_of_le hst]; exact Icc_subset_Iic_self))

/-- The variation-of-constants integrand of a frozen vector `w` is interval integrable on every
step `[t, t + h]` inside `[a, c]`. -/
theorem IsEvolutionFamily.intervalIntegrable_smul_apply_frozen (hU : IsEvolutionFamily U)
    {b : ℝ → ℝ} {a c t h : ℝ} (hb : IntervalIntegrable b volume a c) (hat : a ≤ t) (hh : 0 ≤ h)
    (hc : t + h ≤ c) (w : E) :
    IntervalIntegrable (fun r ↦ b r • U (t + h) r w) volume t (t + h) := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  refine hU.intervalIntegrable_smul_apply_const (hb.mono_set ?_) hth w
  rw [uIcc_of_le (hat.trans (hth.trans hc)), uIcc_of_le hth]
  exact Icc_subset_Icc hat hc

/-- **The discrete variation-of-constants formula.** For an evolution family `U`, times
`t 0 ≤ t 1 ≤ ⋯ ≤ t n` and any vectors `e 0, …, e n`,
`e n = U (t n) (t 0) (e 0) + ∑ k < n, U (t n) (t (k + 1)) (e (k + 1) - U (t (k + 1)) (t k) (e k))`:
`e n` is the propagated initial vector plus the propagated local deviations of `e` from the
family. -/
theorem IsEvolutionFamily.eq_apply_add_sum (hU : IsEvolutionFamily U) {t : ℕ → ℝ} {n : ℕ}
    (ht : MonotoneOn t (Iic n)) (e : ℕ → E) :
    e n = U (t n) (t 0) (e 0) + ∑ k ∈ Finset.range n,
      U (t n) (t (k + 1)) (e (k + 1) - U (t (k + 1)) (t k) (e k)) := by
  have hle : ∀ {i}, i ≤ n → t i ≤ t n := fun hi ↦ ht (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi
  have hk : ∀ k ∈ Finset.range n, U (t n) (t (k + 1)) (e (k + 1) - U (t (k + 1)) (t k) (e k)) =
      U (t n) (t (k + 1)) (e (k + 1)) - U (t n) (t k) (e k) := fun k hk ↦ by
    have hkn := Finset.mem_range.1 hk
    rw [map_sub, hU.comp_apply (ht (mem_Iic.2 (by omega)) (mem_Iic.2 hkn) k.le_succ) (hle hkn)]
  rw [Finset.sum_congr rfl hk, Finset.sum_range_sub (fun k ↦ U (t n) (t k) (e k)),
    hU.apply_self_apply]
  abel

/-- **A discrete Grönwall inequality for evolution families.** Let `U` be an evolution family
with growth bound `(M, ω)`, `ω ≥ 0`, let `t 0 ≤ t 1 ≤ ⋯ ≤ t n`, and let `K, D ≥ 0`. If the
deviations of a sequence `e` from the family over each step, propagated to every later time,
satisfy
`‖U (t m) (t (k + 1)) (e (k + 1) - U (t (k + 1)) (t k) (e k))‖ ≤
exp (ω (t m - t k)) (K ‖e k‖ + D) (t (k + 1) - t k)` for `k < m ≤ n`, then
`‖e n‖ ≤ exp ((ω + K) (t n - t 0)) (M ‖e 0‖ + D (t n - t 0))`.
The constant `M` enters once and not once for every step, because the hypothesis bounds the
propagated deviations and not the deviations themselves. -/
theorem IsEvolutionFamily.norm_le_exp_mul_of_norm_apply_sub_le (hU : IsEvolutionFamily U)
    (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω) {t : ℕ → ℝ} {n : ℕ} (ht : MonotoneOn t (Iic n))
    {e : ℕ → E} {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (he : ∀ k m, k < m → m ≤ n → ‖U (t m) (t (k + 1)) (e (k + 1) - U (t (k + 1)) (t k) (e k))‖ ≤
      Real.exp (ω * (t m - t k)) * (K * ‖e k‖ + D) * (t (k + 1) - t k)) :
    ‖e n‖ ≤ Real.exp ((ω + K) * (t n - t 0)) * (M * ‖e 0‖ + D * (t n - t 0)) := by
  have hle : ∀ {i j}, i ≤ j → j ≤ n → t i ≤ t j := fun hij hj ↦
    ht (mem_Iic.2 (hij.trans hj)) (mem_Iic.2 hj) hij
  have hstep : ∀ k < n, 0 ≤ t (k + 1) - t k := fun k hk ↦ sub_nonneg.2 (hle k.le_succ hk)
  have hM := hgb.nonneg
  have htn : 0 ≤ t n - t 0 := sub_nonneg.2 (hle n.zero_le le_rfl)
  -- The weighted norms `exp (-ω (t k - t 0)) ‖e k‖` satisfy a summed inequality.
  have hgron := le_mul_exp_of_le_add_mul_sum
    (η := fun k ↦ Real.exp (-(ω * (t k - t 0))) * ‖e k‖) (h := fun k ↦ t (k + 1) - t k)
    (C := M * ‖e 0‖ + D * (t n - t 0)) (by positivity) hK hstep fun m hm ↦ by
      have hsum : ‖e m‖ ≤ M * Real.exp (ω * (t m - t 0)) * ‖e 0‖ + ∑ k ∈ Finset.range m,
          Real.exp (ω * (t m - t k)) * (K * ‖e k‖ + D) * (t (k + 1) - t k) := by
        rw [hU.eq_apply_add_sum (ht.mono (Iic_subset_Iic.2 hm)) e]
        exact (norm_add_le _ _).trans (add_le_add (hgb.norm_apply_le (hle m.zero_le hm) _)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦
            he k m (Finset.mem_range.1 hk) hm)))
      calc Real.exp (-(ω * (t m - t 0))) * ‖e m‖
          ≤ Real.exp (-(ω * (t m - t 0))) * _ :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        _ = M * ‖e 0‖ + ∑ k ∈ Finset.range m, (Real.exp (-(ω * (t k - t 0))) * D *
              (t (k + 1) - t k) + K * ((t (k + 1) - t k) *
                (Real.exp (-(ω * (t k - t 0))) * ‖e k‖))) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · rw [Real.exp_neg]
              field_simp
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show -(ω * (t k - t 0)) = -(ω * (t m - t 0)) + ω * (t m - t k) by ring,
                Real.exp_add]
              ring
        _ ≤ M * ‖e 0‖ + ∑ k ∈ Finset.range m, (1 * D * (t (k + 1) - t k) + K *
              ((t (k + 1) - t k) * (Real.exp (-(ω * (t k - t 0))) * ‖e k‖))) := by
            gcongr with k hk
            · exact hstep k ((Finset.mem_range.1 hk).trans_le hm)
            · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω
                (sub_nonneg.2 (hle k.zero_le ((Finset.mem_range.1 hk).le.trans hm)))))
        _ = M * ‖e 0‖ + D * (t m - t 0) + K * ∑ k ∈ Finset.range m,
              (t (k + 1) - t k) * (Real.exp (-(ω * (t k - t 0))) * ‖e k‖) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_range_sub t, one_mul, add_assoc]
        _ ≤ _ := by
            gcongr
            exact hle hm le_rfl
  -- Undo the weight.
  rw [Finset.sum_range_sub t, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hgron
  refine hgron.trans_eq ?_
  rw [add_mul ω, Real.exp_add]
  ring

/-- An evolution family can be moved inside a variation-of-constants integral: for
`s ≤ t ≤ T`, `U T t (∫ r in s..t, b r • U t r (f r)) = ∫ r in s..t, b r • U T r (f r)`. -/
theorem IsEvolutionFamily.apply_integral_smul_apply [CompleteSpace E] (hU : IsEvolutionFamily U)
    {b : ℝ → ℝ} {f : ℝ → E} {s t T : ℝ} (hst : s ≤ t) (htT : t ≤ T)
    (hf : IntervalIntegrable (fun r ↦ b r • U t r (f r)) volume s t) :
    U T t (∫ r in s..t, b r • U t r (f r)) = ∫ r in s..t, b r • U T r (f r) := by
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hf]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hst] at hr
  simp only [map_smul, hU.comp_apply hr.2 htT]

/-- **The norm of a variation-of-constants integral.** Under a growth bound `(M, ω)` with
`ω ≥ 0`, if `|b| ≤ B` and `‖f‖ ≤ φ` on `[s, t]` with `φ` integrable, then for `t ≤ T`,
`‖∫ r in s..t, b r • U T r (f r)‖ ≤ B M exp (ω (T - s)) ∫ r in s..t, φ r`. -/
theorem HasGrowthBound.norm_integral_smul_apply_le (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    {b φ : ℝ → ℝ} {f : ℝ → E} {s t T B : ℝ} (hst : s ≤ t) (htT : t ≤ T)
    (hB : ∀ r ∈ Icc s t, |b r| ≤ B) (hf : ∀ r ∈ Icc s t, ‖f r‖ ≤ φ r)
    (hφ : IntervalIntegrable φ volume s t) :
    ‖∫ r in s..t, b r • U T r (f r)‖ ≤ B * M * Real.exp (ω * (T - s)) * ∫ r in s..t, φ r := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hst
    (Eventually.of_forall fun r hr ↦ ?_) (hφ.const_mul _)
  have hr' : r ∈ Icc s t := Ioc_subset_Icc_self hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB r hr')
  have hexp : Real.exp (ω * (T - r)) ≤ Real.exp (ω * (T - s)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr'.1]) hω)
  have hUr : ‖U T r (f r)‖ ≤ M * Real.exp (ω * (T - s)) * φ r :=
    (hgb.norm_apply_le (hr'.2.trans htT) _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hexp hgb.nonneg) (hf r hr') (norm_nonneg _)
        (mul_nonneg hgb.nonneg (Real.exp_pos _).le))
  rw [norm_smul, Real.norm_eq_abs, mul_assoc B, mul_assoc B]
  exact mul_le_mul (hB r hr') hUr (norm_nonneg _) hB0

namespace IsMildSolutionOn

variable {b : ℝ → ℝ} {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ}

/-- A mild solution lives in a complete space. -/
theorem completeSpace (hx : IsMildSolutionOn U b F x a c) : CompleteSpace E :=
  hx.1

/-- The variation-of-constants integrand of a mild solution is interval integrable. -/
theorem intervalIntegrable (hx : IsMildSolutionOn U b F x a c) {s t : ℝ} (has : a ≤ s)
    (hst : s ≤ t) (htc : t ≤ c) :
    IntervalIntegrable (fun r ↦ b r • U t r (F r (x r))) volume s t :=
  (hx.2 s t has hst htc).1

/-- The variation-of-constants identity of a mild solution. -/
theorem eq_add_integral (hx : IsMildSolutionOn U b F x a c) {s t : ℝ} (has : a ≤ s)
    (hst : s ≤ t) (htc : t ≤ c) :
    x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r)) :=
  (hx.2 s t has hst htc).2

/-- A mild solution on `[a, c]` is a mild solution on every subinterval. -/
theorem mono {a' c' : ℝ} (hx : IsMildSolutionOn U b F x a c) (ha : a ≤ a') (hc : c' ≤ c) :
    IsMildSolutionOn U b F x a' c' :=
  ⟨hx.1, fun s t has hst htc ↦ hx.2 s t (ha.trans has) hst (htc.trans hc)⟩

/-- Mild solutions on `[a, c]` depend only on the values `U t s` of the family for
`a ≤ s ≤ t ≤ c`. -/
theorem congr (hx : IsMildSolutionOn U b F x a c)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ c → V t s = U t s) : IsMildSolutionOn V b F x a c := by
  refine ⟨hx.1, fun s t has hst htc ↦ ?_⟩
  have hint : EqOn (fun r ↦ b r • V t r (F r (x r))) (fun r ↦ b r • U t r (F r (x r)))
      (uIcc s t) := fun r hr ↦ by
    rw [uIcc_of_le hst] at hr
    simp only [h r t (has.trans hr.1) hr.2 htc]
  refine ⟨(hx.intervalIntegrable has hst htc).congr (hint.symm.mono uIoc_subset_uIcc), ?_⟩
  rw [hx.eq_add_integral has hst htc, h s t has hst htc, intervalIntegral.integral_congr hint]

end IsMildSolutionOn

/-! ### The trivial family -/

/-- The constant family `U t s = 1` is an evolution family. -/
@[simp]
theorem isEvolutionFamily_one : IsEvolutionFamily (fun _ _ ↦ (1 : E →L[ℝ] E)) where
  apply_self _ := rfl
  comp _ _ _ _ _ := ContinuousLinearMap.id_comp _
  continuousOn _ := continuousOn_const

/-- The constant family `U t s = 1` has the growth bound `(1, 0)`. -/
@[simp]
theorem hasGrowthBound_one : HasGrowthBound (fun _ _ ↦ (1 : E →L[ℝ] E)) 1 0 := fun _ _ _ ↦ by
  rw [zero_mul, Real.exp_zero, mul_one]
  exact ContinuousLinearMap.norm_one_le

/-- On a Banach space, for the family `U t s = 1` and the weight `b = 1`, a mild solution is a
solution of the integral equation `x t = x s + ∫ r in s..t, F r (x r)` with an interval integrable
integrand. -/
theorem isMildSolutionOn_one_iff [CompleteSpace E] {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ} :
    IsMildSolutionOn (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F x a c ↔
      ∀ s t, a ≤ s → s ≤ t → t ≤ c →
        IntervalIntegrable (fun r ↦ F r (x r)) volume s t ∧
          x t = x s + ∫ r in s..t, F r (x r) := by
  simp only [isMildSolutionOn_iff, one_apply_eq_self, one_smul]
  exact and_iff_right ‹_›

end TauCeti.ExponentialIntegrators
