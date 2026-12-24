/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Superexponentially decaying functions on the real line

A continuous function `f : ℝ → ℝ` *decays superexponentially* at `∞` if `f(x) = O(e^{-kx})` as
`x → ∞` for every real `k`; nothing is asked at `-∞`. The Airy function `Ai` and its derivative are
the motivating examples. This file records the closure properties of the class, which is stable
under multiplication by the coordinate, and the integrability it gives on half-lines `(s, ∞)`.

## Main definitions

* `TauCeti.SuperexponentialDecay`: the predicate.

## Main results

* `TauCeti.SuperexponentialDecay.id_mul`: `x f(x)` decays superexponentially if `f` does.
* `TauCeti.SuperexponentialDecay.memLp`, `TauCeti.SuperexponentialDecay.integrableOn_Ioi`: a
  superexponentially decaying function lies in every `Lᵖ(s, ∞)` with `p ≠ 0`; in particular it is
  integrable on `(s, ∞)`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-- A continuous function `f : ℝ → ℝ` *decays superexponentially* if `f(x) = O(e^{-kx})` as
`x → ∞` for every real `k`. -/
def SuperexponentialDecay (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ k : ℝ, f =O[atTop] fun x ↦ Real.exp (-(k * x))

namespace SuperexponentialDecay

variable {f g : ℝ → ℝ}

/-- A superexponentially decaying function is continuous. -/
theorem continuous (hf : SuperexponentialDecay f) : Continuous f := hf.left

/-- A superexponentially decaying function is `O(e^{-kx})` for every real `k`. -/
theorem isBigO (hf : SuperexponentialDecay f) (k : ℝ) :
    f =O[atTop] fun x ↦ Real.exp (-(k * x)) := hf.right k

/-- A continuous function which is `O(e^{-kx})` for every real `k` decays superexponentially. -/
theorem intro (hc : Continuous f) (h : ∀ k : ℝ, f =O[atTop] fun x ↦ Real.exp (-(k * x))) :
    SuperexponentialDecay f := ⟨hc, h⟩

/-- A continuous function dominated by a superexponentially decaying one decays
superexponentially. -/
theorem of_isBigO (hf : SuperexponentialDecay f) (hg : Continuous g) (h : g =O[atTop] f) :
    SuperexponentialDecay g :=
  ⟨hg, fun k ↦ h.trans (hf.isBigO k)⟩

/-- The sum of two superexponentially decaying functions decays superexponentially. -/
theorem add (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g) :
    SuperexponentialDecay fun x ↦ f x + g x :=
  ⟨hf.continuous.add hg.continuous, fun k ↦ (hf.isBigO k).add (hg.isBigO k)⟩

/-- A constant multiple of a superexponentially decaying function decays superexponentially. -/
theorem const_mul (hf : SuperexponentialDecay f) (c : ℝ) :
    SuperexponentialDecay fun x ↦ c * f x :=
  ⟨hf.continuous.const_mul c, fun k ↦ (hf.isBigO k).const_mul_left c⟩

/-- Multiplication by the coordinate preserves superexponential decay. -/
theorem id_mul (hf : SuperexponentialDecay f) : SuperexponentialDecay fun x ↦ x * f x := by
  refine ⟨continuous_id.mul hf.continuous, fun k ↦ ?_⟩
  have h : (fun x : ℝ ↦ x) =O[atTop] Real.exp := by
    simpa using (Real.isLittleO_pow_exp_atTop (n := 1)).isBigO
  refine (h.mul (hf.isBigO (k + 1))).congr_right fun x ↦ ?_
  rw [← Real.exp_add]
  ring_nf

/-- The product of two superexponentially decaying functions decays superexponentially. -/
theorem mul (hf : SuperexponentialDecay f) (hg : SuperexponentialDecay g) :
    SuperexponentialDecay fun x ↦ f x * g x :=
  ⟨hf.continuous.mul hg.continuous, fun k ↦ by simpa using (hf.isBigO k).mul (hg.isBigO 0)⟩

/-- Every translate of a superexponentially decaying function decays superexponentially. -/
theorem comp_add_const (hf : SuperexponentialDecay f) (t : ℝ) :
    SuperexponentialDecay fun x ↦ f (x + t) := by
  refine ⟨hf.continuous.comp (by fun_prop), fun k ↦ ?_⟩
  have h := (hf.isBigO k).comp_tendsto (tendsto_atTop_add_const_right _ t tendsto_id)
  refine h.trans (.of_bound (Real.exp (-(k * t))) (.of_forall fun x ↦ le_of_eq ?_))
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  ring_nf

/-- A superexponentially decaying function is at most `C e^{-kx}` on every half-line `[s, ∞)`. -/
theorem exists_abs_le (hf : SuperexponentialDecay f) (k s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, s ≤ x → |f x| ≤ C * Real.exp (-(k * x)) := by
  obtain ⟨C, hC, h⟩ := ((hf.isBigO k).isBigO_principal_Ici_of_continuousOn
    hf.continuous.continuousOn (a := s) (by fun_prop) (by simp)).exists_nonneg
  exact ⟨C, hC, fun x hx ↦ by simpa using isBigOWith_principal.1 h x hx⟩

/-- A superexponentially decaying function tends to `0` at `∞`. -/
theorem tendsto_zero (hf : SuperexponentialDecay f) : Tendsto f atTop (𝓝 0) :=
  (hf.isBigO 1).trans_tendsto (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero)

/-- A superexponentially decaying function lies in `Lᵖ(s, ∞)` for every real `s` and `p ≠ 0`. -/
theorem memLp (hf : SuperexponentialDecay f) (s : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp f p (volume.restrict (Ioi s)) := by
  obtain ⟨C, -, hC⟩ := hf.exists_abs_le 1 s
  refine ((memLp_exp_neg_mul_Ioi one_pos s p hp).const_mul C).mono
    hf.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (by simpa using hC x (le_of_lt hx) : _ ≤ _).trans (le_abs_self _)

/-- A superexponentially decaying function is integrable on every half-line `(s, ∞)`. -/
theorem integrableOn_Ioi (hf : SuperexponentialDecay f) (s : ℝ) : IntegrableOn f (Ioi s) :=
  memLp_one_iff_integrable.1 (hf.memLp s one_ne_zero)

end SuperexponentialDecay

end TauCeti
