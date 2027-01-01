/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.MarkovChain.LogSobolev.Comparison
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Variance

/-!
# The logarithmic Sobolev constant of the redrawing chain

Let `π` be a probability measure on a finite set, and let `c` be the two-point constant
`Real.twoPointConstant`. The chain that redraws from `π` moves at every step to a point drawn from
`π`, whatever the present state. Its logarithmic Sobolev constant is `c(p)`, where `p` is the least
positive mass of a state. Together with the Poincaré inequality this gives `c(π_min) γ ≤ α` for the
least mass `π_min` of a state and the spectral gap `γ` and logarithmic Sobolev constant `α` of an
arbitrary kernel with respect to `π`.

## Main statements

* `MeasureTheory.Measure.twoPointConstant_mul_entropy_sq_le_variance_of_forall_le`: if `p ≥ 0` is
  at most the mass of every state of positive mass, then `c(p) Ent_π(f²) ≤ Var_π(f)`.
* `ProbabilityTheory.Kernel.twoPointConstant_mul_spectralGap_le`: `c(π_min) γ ≤ α` for every kernel;
  `twoPointConstant_mul_spectralGap_le_of_forall_le` is `c(p) γ ≤ α` for `p` as above.
* `ProbabilityTheory.Kernel.logSobolevConstant_bool_eq_twoPointConstant_mul_spectralGap`:
  `α = c(π_min) γ` for every kernel on two states.
* `ProbabilityTheory.Kernel.logSobolevConstant_const`: for a positive law the constant of the
  redrawing chain is `c(π_min)`; `logSobolevConstant_const_of_forall_le` allows states of mass zero.

## Implementation notes

For the lower bound one may take `f ≥ 0`, not constant, with largest value `M`. Some law on two
points `a < M`, `a ≥ 0`, has the same mean and variance as `f`. On `[0, M]` the function `t² log t²`
lies below the quadratic polynomial that is tangent to it at `a` and agrees with it at `M`, so the
entropy of `f²` is at most that of the square under the two-point law. Both masses of that law are
at least the least positive mass, and the two-point inequality concludes. The upper bound lumps the
redrawing chain to two points, one of them a state of least positive mass.

## References

* G.-Y. Chen, W.-W. Liu and L. Saloff-Coste, *The logarithmic Sobolev constant of some finite Markov
  chains*, Ann. Fac. Sci. Toulouse Math. 17 (2008), 239–290, Example (E6), p. 242: the constant for
  a positive law. The proof, by reduction to two points, is referred there to the literature; the
  reduction by equal mean and variance and the case of states of mass zero are given here.
* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, Chapter 8,
  Example 30 (the redrawing chain) and Corollary 31 (`c(π_min) γ ≤ α`), both for `π_min < 1/2` and
  the second for reversible chains. The form for an arbitrary kernel and law is proved here.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996), 695–750, to whom Aldous and Fill refer for the proof of Example 30.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Real

/-- For `0 ≤ a < M`, the quadratic polynomial that is tangent to `t ↦ t² log t²` at `a` and agrees
with it at `M` lies above it on `[0, M]`. -/
private theorem exists_sq_mul_log_sq_le {a M : ℝ} (ha : 0 ≤ a) (haM : a < M) :
    ∃ β K : ℝ, M ^ 2 * log (M ^ 2) = a ^ 2 * log (a ^ 2) + β * (M - a) + K * (M - a) ^ 2 ∧
      ∀ t ∈ Icc 0 M,
        t ^ 2 * log (t ^ 2) ≤ a ^ 2 * log (a ^ 2) + β * (t - a) + K * (t - a) ^ 2 := by
  set β := 4 * (a * log a) + 2 * a with hβ
  set K := (M ^ 2 * log (M ^ 2) - a ^ 2 * log (a ^ 2) - β * (M - a)) / (M - a) ^ 2
  have hKM : K * (M - a) ^ 2 = M ^ 2 * log (M ^ 2) - a ^ 2 * log (a ^ 2) - β * (M - a) :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (sub_pos.2 haM).ne')
  refine ⟨β, K, by linarith, fun t ht ↦ ?_⟩
  -- The derivative of the difference is `4 t log t` plus an affine function, so it is convex.
  have hconv : ConvexOn ℝ (Icc 0 M) fun t ↦
      4 * (t * log t) + ((2 - 2 * K) * t + (2 * K * a - β)) := by
    simpa only [smul_eq_mul, LinearMap.mulLeft_apply, Pi.add_def] using
      ((convexOn_mul_log.subset Icc_subset_Ici_self (convex_Icc 0 M)).smul zero_le_four).add
        (((LinearMap.mulLeft ℝ (2 - 2 * K)).convexOn (convex_Icc 0 M)).add_const (2 * K * a - β))
  have hcont : Continuous fun t : ℝ ↦ t ^ 2 * log (t ^ 2) - (β * (t - a) + K * (t - a) ^ 2) :=
    (continuous_mul_log.comp' (continuous_pow 2)).fun_sub (by fun_prop)
  have hmax := hconv.isMaxOn_Icc_of_hasDerivAt (a := a) hcont.continuousOn (fun x hx ↦ ?_) ha haM
    (by rw [hβ]; ring) (by linarith)
  · linarith [isMaxOn_iff.1 hmax t ht]
  · have hsq := hasDerivAt_pow 2 x
    have hsub := (hasDerivAt_id' x).sub_const a
    have hx0 : x ≠ 0 := hx.1.ne'
    refine ((hsq.fun_mul (hsq.log (pow_ne_zero 2 hx0))).fun_sub
      ((hsub.const_mul β).fun_add ((hsub.fun_pow 2).const_mul K))).congr_deriv ?_
    simp only [log_pow]
    field_simp
    push_cast
    ring

end Real

namespace MeasureTheory.Measure

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (π : Measure S) [IsProbabilityMeasure π]

/-- Let `0 ≤ f ≤ M` almost everywhere and `0 ≤ a < M`, and let `f` have the same mean and variance
as the law with mass `v` at `a` and `1 - v` at `M`, stated through the first two moments of `M - f`.
Then the entropy of `f²` is at most that of the square under this two-point law. -/
private theorem entropy_sq_le_of_integral_eq {f : S → ℝ} {a M v : ℝ} (hf : ∀ᵐ x ∂π, f x ∈ Icc 0 M)
    (ha : 0 ≤ a) (haM : a < M) (h₁ : ∫ x, (M - f x) ∂π = v * (M - a))
    (h₂ : ∫ x, (M - f x) ^ 2 ∂π = v * (M - a) ^ 2) :
    π.entropy (fun x ↦ f x ^ 2) ≤
      v * (a ^ 2 * Real.log (a ^ 2)) + (1 - v) * (M ^ 2 * Real.log (M ^ 2)) -
        (v * a ^ 2 + (1 - v) * M ^ 2) * Real.log (v * a ^ 2 + (1 - v) * M ^ 2) := by
  obtain ⟨β, K, hM, hle⟩ := Real.exists_sq_mul_log_sq_le ha haM
  have hsq : ∫ x, f x ^ 2 ∂π = v * a ^ 2 + (1 - v) * M ^ 2 := by
    have h (x : S) : f x ^ 2 = (M + -1 * (M - f x)) ^ 2 := by ring
    rw [funext h, TauCeti.integral_add_mul_sq MemLp.of_discrete M (-1), h₁, h₂]
    ring
  have hlog : ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂π ≤
      v * (a ^ 2 * Real.log (a ^ 2)) + (1 - v) * (M ^ 2 * Real.log (M ^ 2)) := by
    have h (x : S) : a ^ 2 * Real.log (a ^ 2) + β * (f x - a) + K * (f x - a) ^ 2 =
        M ^ 2 * Real.log (M ^ 2) + -(β + 2 * K * (M - a)) * (M - f x) + K * (M - f x) ^ 2 := by
      rw [hM]; ring
    refine (integral_mono_ae .of_finite .of_finite
      (hf.mono fun x hx ↦ (hle _ hx).trans_eq (h x))).trans_eq ?_
    rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_const_mul, h₁, h₂, hM]
    ring
  rw [entropy_def, hsq]
  exact sub_le_sub_right hlog _

/-- Let every state of positive mass have mass at least `p`, and let `f ≥ 0` not be constant almost
everywhere. Then there are `0 ≤ a < M` with `f ≤ M` almost everywhere and `p ≤ v ≤ 1 - p` such that
the first two moments of `M - f` are those for the law with mass `v` at `a` and `1 - v` at `M`. -/
private theorem exists_integral_eq_of_nonneg {p : ℝ} (hπ : ∀ x, π.real {x} ≠ 0 → p ≤ π.real {x})
    {f : S → ℝ} (hf : ∀ x, 0 ≤ f x) (hfc : ∀ c, ¬ f =ᵐ[π] fun _ ↦ c) :
    ∃ a M v : ℝ, (∀ᵐ x ∂π, f x ∈ Icc 0 M) ∧ 0 ≤ a ∧ a < M ∧ v ∈ Icc p (1 - p) ∧
      ∫ x, (M - f x) ∂π = v * (M - a) ∧ ∫ x, (M - f x) ^ 2 ∂π = v * (M - a) ^ 2 := by
  have hae {q : S → Prop} : (∀ᵐ x ∂π, q x) ↔ ∀ x, π.real {x} ≠ 0 → q x :=
    ae_iff_of_countable.trans (forall_congr' fun x ↦ by rw [measureReal_ne_zero_iff])
  -- `f` is largest at `x₁` and smallest at `x₂` among the states of positive mass.
  have hne : {x | π.real {x} ≠ 0}.Nonempty := (hae.2 fun _ hx ↦ hx).exists
  obtain ⟨x₁, hx₁, hmax⟩ := exists_max_image _ f (toFinite {x | π.real {x} ≠ 0}) hne
  obtain ⟨x₂, hx₂, hmin⟩ := exists_min_image _ f (toFinite {x | π.real {x} ≠ 0}) hne
  have hlt : f x₂ < f x₁ := (hmin x₁ hx₁).lt_of_ne fun h ↦
    hfc (f x₁) (hae.2 fun x hx ↦ (hmax x hx).antisymm (h ▸ hmin x hx))
  have h0 : ∀ᵐ x ∂π, 0 ≤ f x₁ - f x := hae.2 fun x hx ↦ sub_nonneg.2 (hmax x hx)
  -- `A` and `B` are the first two moments of `f x₁ - f`.
  set A := ∫ x, (f x₁ - f x) ∂π
  set B := ∫ x, (f x₁ - f x) ^ 2 ∂π
  have hA : π.real {x₂} * (f x₁ - f x₂) ≤ A :=
    TauCeti.measureReal_singleton_mul_le_integral h0 .of_finite x₂
  have hA0 : 0 < A := (mul_pos (measureReal_nonneg.lt_of_ne' hx₂) (sub_pos.2 hlt)).trans_le hA
  have hBA : B ≤ (f x₁ - f x₂) * A := by
    rw [← integral_const_mul]
    refine integral_mono_ae .of_finite .of_finite (hae.2 fun x hx ↦ ?_)
    simpa only [sq] using mul_le_mul_of_nonneg_right (sub_le_sub_left (hmin x hx) _)
      (sub_nonneg.2 (hmax x hx))
  -- The state `x₁` contributes `π {x₁} t²` to the integral of `(f x₁ - f - t)²`.
  have hAB (t : ℝ) : π.real {x₁} * t ^ 2 ≤ t ^ 2 - 2 * t * A + B := by
    have h := TauCeti.measureReal_singleton_mul_le_integral (μ := π)
      (g := fun x ↦ (-t + 1 * (f x₁ - f x)) ^ 2) (ae_of_all _ fun x ↦ sq_nonneg _) .of_finite x₁
    rw [TauCeti.integral_add_mul_sq MemLp.of_discrete (-t) 1] at h
    linarith
  have hB0 : 0 < B := by
    nlinarith [hAB A, mul_pos hA0 hA0, (by positivity : 0 ≤ π.real {x₁} * A ^ 2)]
  -- The two-point law has mass `A² / B` at `f x₁ - B / A`; write `r = B / A`, so that `B = r A`.
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 < r ∧ B = r * A := ⟨B / A, div_pos hB0 hA0, by field_simp⟩
  have hrle : r ≤ f x₁ - f x₂ := le_of_mul_le_mul_right (hr ▸ hBA) hA0
  refine ⟨f x₁ - r, f x₁, A / r, h0.mono fun x hx ↦ ⟨hf x, sub_nonneg.1 hx⟩, ?_,
    sub_lt_self _ hr0, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [hf x₂]
  · rw [le_div_iff₀ hr0]
    exact (mul_le_mul (hπ x₂ hx₂) hrle hr0.le measureReal_nonneg).trans hA
  · rw [div_le_iff₀ hr0]
    refine le_of_mul_le_mul_left ?_ hr0
    linarith [hAB r, mul_le_mul_of_nonneg_right (hπ x₁ hx₁) (sq_nonneg r)]
  · rw [sub_sub_cancel, div_mul_cancel₀ A hr0.ne']
  · rw [sub_sub_cancel, sq r, ← mul_assoc, div_mul_cancel₀ A hr0.ne']
    exact hr.trans (mul_comm r A)

/-- The logarithmic Sobolev inequality of the chain that redraws from `π`: if `p ≥ 0` is at most
the mass of every state of positive mass, then `c(p) Ent_π(f²) ≤ Var_π(f)` for every `f`, where `c`
is the two-point constant. States of mass zero are allowed. -/
theorem twoPointConstant_mul_entropy_sq_le_variance_of_forall_le {p : ℝ} (hp : 0 ≤ p)
    (hπ : ∀ x, π.real {x} ≠ 0 → p ≤ π.real {x}) (f : S → ℝ) :
    Real.twoPointConstant p * π.entropy (fun x ↦ f x ^ 2) ≤ Var[f; π] := by
  wlog hf : ∀ x, 0 ≤ f x generalizing f
  · -- `Var |f| ≤ Var f`, as the absolute value is `1`-Lipschitz.
    simpa only [Real.norm_eq_abs, sq_abs, NNReal.coe_one, one_pow, one_mul] using
      (this (fun x ↦ ‖f x‖) fun x ↦ norm_nonneg (f x)).trans
        (lipschitzWith_one_norm.variance_comp_le .of_discrete)
  by_cases hfc : ∃ c, f =ᵐ[π] fun _ ↦ c
  · obtain ⟨c, hc⟩ := hfc
    rw [π.entropy_congr_ae (hc.mono fun x hx ↦ congrArg (· ^ 2) hx),
      entropy_const_of_isProbabilityMeasure, mul_zero]
    exact variance_nonneg f π
  obtain ⟨a, M, v, hfM, ha, haM, hv, h₁, h₂⟩ :=
    π.exists_integral_eq_of_nonneg hπ hf (not_exists.1 hfc)
  have hvar : Var[f; π] = v * (1 - v) * (a - M) ^ 2 := by
    rw [← variance_const_sub Measurable.of_discrete.aestronglyMeasurable M,
      variance_eq_sub MemLp.of_discrete]
    simp only [Pi.pow_apply, h₁, h₂]
    ring
  have hv0 : 0 ≤ v := hp.trans hv.1
  have hv1 : v ≤ 1 := by linarith [hv.2]
  rw [hvar]
  calc _ ≤ Real.twoPointConstant v * π.entropy (fun x ↦ f x ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.twoPointConstant_le_of_mem_Icc hp hv)
          (π.entropy_sq_nonneg_finite f)
    _ ≤ _ := mul_le_mul_of_nonneg_left (π.entropy_sq_le_of_integral_eq hfM ha haM h₁ h₂)
          (Real.twoPointConstant_nonneg hv0 hv1)
    _ ≤ _ := Real.twoPointConstant_mul_entropy_le hv0 hv1 a M

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) (π : Measure S) [IsProbabilityMeasure π]

/-- For every kernel `κ` and probability measure `π` on a finite set, if `p ≥ 0` is at most the mass
of every state of positive mass, then `c(p) γ ≤ α`, where `c` is the two-point constant, `γ` the
spectral gap and `α` the logarithmic Sobolev constant. -/
theorem twoPointConstant_mul_spectralGap_le_of_forall_le {p : ℝ} (hp : 0 ≤ p)
    (hπ : ∀ x, π.real {x} ≠ 0 → p ≤ π.real {x}) :
    Real.twoPointConstant p * κ.spectralGap π ≤ κ.logSobolevConstant π := by
  by_cases h1 : ∀ x, π.real {x} < 1
  · refine κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm π
      (π.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one h1) fun f ↦ ?_
    calc _ = κ.spectralGap π * (Real.twoPointConstant p * π.entropy fun x ↦ f x ^ 2) := by ring
      _ ≤ κ.spectralGap π * Var[f; π] := mul_le_mul_of_nonneg_left
          (π.twoPointConstant_mul_entropy_sq_le_variance_of_forall_le hp hπ f) spectralGap_nonneg
      _ ≤ κ.dirichletForm π f := spectralGap_mul_variance_le_dirichletForm f
  · -- For a point mass both constants are zero.
    obtain ⟨x, hx⟩ : ∃ x, 1 ≤ π.real {x} := by simpa only [not_forall, not_lt] using h1
    rw [Measure.eq_dirac_of_measureReal_singleton_eq_one (measureReal_le_one.antisymm hx),
      logSobolevConstant_dirac, spectralGap_eq_zero_of_forall_variance_eq_zero
        fun f ↦ variance_dirac x, mul_zero]

/-- For every kernel `κ` and probability measure `π` on a finite set, `c(π_min) γ ≤ α`, where
`π_min` is the least mass of a state, `c` is the two-point constant, `γ` the spectral gap and `α`
the logarithmic Sobolev constant. If some state has mass zero, the left side is zero. -/
theorem twoPointConstant_mul_spectralGap_le :
    Real.twoPointConstant (⨅ x, π.real {x}) * κ.spectralGap π ≤ κ.logSobolevConstant π :=
  κ.twoPointConstant_mul_spectralGap_le_of_forall_le π (Real.iInf_nonneg fun _ ↦ measureReal_nonneg)
    fun x _ ↦ ciInf_le (finite_range _).bddBelow x

/-- On two states the comparison `c(π_min) γ ≤ α` of
`ProbabilityTheory.Kernel.twoPointConstant_mul_spectralGap_le` is an equality, for every kernel and
every probability measure. -/
theorem logSobolevConstant_bool_eq_twoPointConstant_mul_spectralGap (κ : Kernel Bool Bool)
    (π : Measure Bool) [IsProbabilityMeasure π] :
    κ.logSobolevConstant π = Real.twoPointConstant (⨅ x, π.real {x}) * κ.spectralGap π := by
  have hc : Real.twoPointConstant (⨅ x, π.real {x}) = Real.twoPointConstant (π.real {false}) := by
    obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite (f := fun x ↦ π.real {x})
    rw [← hx]
    cases x
    · rfl
    · rw [probReal_singleton_true_eq_one_sub, Real.twoPointConstant_one_sub]
  rw [hc, spectralGap_bool, logSobolevConstant_bool, mul_comm, mul_assoc 2]

/-- For every state `x` of positive mass, the logarithmic Sobolev constant of the chain that redraws
from the probability measure `π` is at most the two-point constant of `π {x}`. -/
theorem logSobolevConstant_const_le {x : S} (hx : π.real {x} ≠ 0) :
    (Kernel.const S π).logSobolevConstant π ≤ Real.twoPointConstant (π.real {x}) := by
  classical
  by_cases h1 : π.real {x} = 1
  · rw [h1, Real.twoPointConstant_one, Measure.eq_dirac_of_measureReal_singleton_eq_one h1,
      logSobolevConstant_dirac]
  -- Lump the chain to two points by the map that separates `x` from the other states.
  set ν := π.map fun y ↦ !decide (y = x)
  have hl : (Kernel.const S π).IsLumping (fun y ↦ !decide (y = x)) (Kernel.const Bool ν) :=
    isLumping_def.2 fun _ t ↦ by
      rw [const_apply, const_apply, Measure.map_apply .of_discrete (measurableSet_singleton t)]
  have hf : ν.real {false} = π.real {x} := by
    rw [map_measureReal_apply .of_discrete (measurableSet_singleton _)]
    congr with y
    simp
  have ht : ν.real {true} = 1 - π.real {x} := hf ▸ probReal_singleton_true_eq_one_sub
  have hpos : 0 < π.real {x} := measureReal_nonneg.lt_of_ne' hx
  have hne : 1 - π.real {x} ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  refine (hl.logSobolevConstant_le π (Bool.forall_bool.2
    ⟨hf.trans_lt (measureReal_le_one.lt_of_ne h1), by linarith⟩)).trans_eq ?_
  rw [logSobolevConstant_bool, const_apply, const_apply, ht, hf]
  field_simp
  ring

/-- Let `x` be a state of least positive mass for the probability measure `π`. The chain that
redraws from `π` at every step has logarithmic Sobolev constant `c(π {x})`, where `c` is the
two-point constant. States of mass zero do not affect the constant. -/
theorem logSobolevConstant_const_of_forall_le {x : S} (hx : π.real {x} ≠ 0)
    (hmin : ∀ y, π.real {y} ≠ 0 → π.real {x} ≤ π.real {y}) :
    (Kernel.const S π).logSobolevConstant π = Real.twoPointConstant (π.real {x}) := by
  refine (logSobolevConstant_const_le π hx).antisymm ?_
  by_cases h1 : ∀ y, π.real {y} < 1
  · simpa only [spectralGap_const π h1, mul_one] using
      (Kernel.const S π).twoPointConstant_mul_spectralGap_le_of_forall_le π measureReal_nonneg hmin
  · -- If `π` is the point mass at `y`, then `x = y` and `c(1) = 0`.
    obtain ⟨y, hy⟩ : ∃ y, 1 ≤ π.real {y} := by simpa only [not_forall, not_lt] using h1
    have hπ := Measure.eq_dirac_of_measureReal_singleton_eq_one (measureReal_le_one.antisymm hy)
    obtain rfl : y = x := by_contra fun hyx ↦ hx (by simp [hπ, measureReal_def, hyx])
    rw [measureReal_le_one.antisymm hy, Real.twoPointConstant_one]
    exact logSobolevConstant_nonneg _ π

/-- If every state has positive mass under the probability measure `π`, the chain that redraws from
`π` at every step has logarithmic Sobolev constant `c(π_min)`, where `π_min` is the least mass of a
state and `c` is the two-point constant. -/
theorem logSobolevConstant_const (hπ : ∀ x, 0 < π.real {x}) :
    (Kernel.const S π).logSobolevConstant π = Real.twoPointConstant (⨅ x, π.real {x}) := by
  have := nonempty_of_isProbabilityMeasure π
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite (f := fun x ↦ π.real {x})
  rw [← hx]
  exact logSobolevConstant_const_of_forall_le π (hπ x).ne' fun y _ ↦
    hx.trans_le (ciInf_le (finite_range _).bddBelow y)

/-- For the uniform law on three points, `α = c(1/3) = 1 / (3 log 2)` and `γ = 1`. -/
example (π : Measure (Fin 3)) [IsProbabilityMeasure π] (hπ : ∀ x, π.real {x} = 1 / 3) :
    (Kernel.const (Fin 3) π).logSobolevConstant π = 1 / (3 * Real.log 2) ∧
      (Kernel.const (Fin 3) π).spectralGap π = 1 := by
  refine ⟨?_, spectralGap_const π fun x ↦ by norm_num [hπ x]⟩
  rw [logSobolevConstant_const π fun x ↦ by norm_num [hπ x]]
  simp only [hπ, ciInf_const]
  rw [Real.twoPointConstant_of_ne (by norm_num), show (1 - 1 / 3) / (1 / 3) = (2 : ℝ) by norm_num]
  field_simp
  norm_num

end ProbabilityTheory.Kernel
