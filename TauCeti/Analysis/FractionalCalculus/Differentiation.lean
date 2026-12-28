/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.Continuity
import TauCeti.Analysis.FractionalCalculus.Semigroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Ordinary derivatives of fractional integrals

The semigroup law reduces differentiation to the fundamental theorem of calculus.
The higher-order argument adapts B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT),
`SFIT/FractionalIntegral/RiemannLiouville.lean`, the proofs of
`hasDerivAt_riemannLiouvilleIntegral_natCast_add_one` and
`iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For positive `μ` and integrable data, `I^(μ + 1) f` has strict derivative `I^μ f`
at each interior point where the latter is continuous. -/
theorem hasStrictDerivAt_fractionalIntegral_add_one {μ T x : ℝ} (hμ : 0 < μ) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T)
    (hc : ContinuousAt (fractionalIntegral μ f) x) :
    HasStrictDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x := by
  by_cases hE : CompleteSpace E
  swap
  · -- in an incomplete space every Bochner integral, hence every fractional integral, is `0`
    have h0 (ν : ℝ) : fractionalIntegral ν f = fun _ ↦ 0 := funext fun y ↦ by
      simp [fractionalIntegral_def, intervalIntegral, integral_of_not_completeSpace hE]
    rw [h0 (μ + 1), h0 μ]
    exact hasStrictDerivAt_const x 0
  have hi := integrableOn_fractionalIntegral hμ.le hf
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
    (hi.mono_set (Ioc_subset_Ioc_right hx.2.le))
  refine (intervalIntegral.integral_hasStrictDerivAt_right hi'
    ⟨Ioc 0 T, Ioc_mem_nhds hx.1 hx.2, hi.aestronglyMeasurable⟩
    hc).congr_of_eventuallyEq ?_
  -- `I^(μ + 1) f = I^1 I^μ f` on `(0, T)`
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [add_comm μ 1, ← fractionalIntegral_one, fractionalIntegral_fractionalIntegral one_pos
    hμ hf (Or.inl (by linarith)) (Ioo_subset_Ioc_self hy)]

/-- At orders `μ ≥ 1` integrability alone gives strict differentiability of `I^(μ + 1) f`
with derivative `I^μ f` throughout `(0, T)`. -/
theorem hasStrictDerivAt_fractionalIntegral_add_one_of_one_le {μ T x : ℝ} (hμ : 1 ≤ μ)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T) :
    HasStrictDerivAt (fractionalIntegral (μ + 1) f) (fractionalIntegral μ f x) x :=
  hasStrictDerivAt_fractionalIntegral_add_one (one_pos.trans_le hμ) hf hx
    ((continuousOn_fractionalIntegral_of_one_le hμ hf).continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- For positive `μ` and integrable data, if `I^μ f` is continuous on `(0, T)`, then
the `n`-th derivative of `I^(n + μ) f` equals `I^μ f` there. -/
theorem eqOn_iteratedDeriv_fractionalIntegral_natCast_add (n : ℕ) {μ T : ℝ} (hμ : 0 < μ)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T))
    (hc : ContinuousOn (fractionalIntegral μ f) (Ioo 0 T)) :
    EqOn (iteratedDeriv n (fractionalIntegral (n + μ) f)) (fractionalIntegral μ f)
      (Ioo 0 T) := by
  induction n with
  | zero => exact fun x _ ↦ by simp
  | succ n ih =>
    intro x hx
    have hd : EqOn (deriv (fractionalIntegral ((n + 1 : ℕ) + μ) f))
        (fractionalIntegral (n + μ) f) (Ioo 0 T) := fun y hy ↦ by
      rw [Nat.cast_add_one, add_right_comm]
      cases n with
      | zero =>
        rw [Nat.cast_zero, zero_add]
        exact (hasStrictDerivAt_fractionalIntegral_add_one hμ hf hy
          (hc.continuousAt (isOpen_Ioo.mem_nhds hy))).hasDerivAt.deriv
      | succ k =>
        exact (hasStrictDerivAt_fractionalIntegral_add_one_of_one_le
          (by push_cast; linarith [k.cast_nonneg (α := ℝ)]) hf hy).hasDerivAt.deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen isOpen_Ioo n hx]
    exact ih hx

/-- For integrable data and `μ ≥ 1`, the `n`-th derivative of `I^(n + μ) f` equals
`I^μ f` throughout `(0, T)`. -/
theorem eqOn_iteratedDeriv_fractionalIntegral_natCast_add_of_one_le (n : ℕ) {μ T : ℝ}
    (hμ : 1 ≤ μ) {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 T)) :
    EqOn (iteratedDeriv n (fractionalIntegral (n + μ) f)) (fractionalIntegral μ f) (Ioo 0 T) :=
  eqOn_iteratedDeriv_fractionalIntegral_natCast_add n (one_pos.trans_le hμ) hf
    ((continuousOn_fractionalIntegral_of_one_le hμ hf).mono Ioo_subset_Icc_self)

/-- For Banach-space-valued integrable data, `I^1 f` has derivative `f` almost everywhere
between `0` and `T`, in either orientation. -/
theorem _root_.IntervalIntegrable.ae_hasDerivAt_fractionalIntegral_one [CompleteSpace E]
    {T : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ x ∂(volume.restrict (uIcc 0 T)), HasDerivAt (fractionalIntegral 1 f) (f x) x := by
  rw [funext (fractionalIntegral_one f)]
  filter_upwards [ae_restrict_of_ae hf.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_uIcc] with x hx hxT
  exact hx hxT 0 left_mem_uIcc

/-- For Banach-space-valued data integrable on `(0, T]`, `I^1 f` has derivative `f`
almost everywhere on that interval. -/
theorem _root_.MeasureTheory.IntegrableOn.ae_hasDerivAt_fractionalIntegral_one [CompleteSpace E]
    {T : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), HasDerivAt (fractionalIntegral 1 f) (f x) x := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioc_eq_empty_of_le hT]
  have hfI : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hf
  exact ae_restrict_of_ae_restrict_of_subset (by
    rw [uIcc_of_le hT.le]
    exact Ioc_subset_Icc_self)
    hfI.ae_hasDerivAt_fractionalIntegral_one

end TauCeti
