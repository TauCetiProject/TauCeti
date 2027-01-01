/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.MeasureTheory.Integral.Entropy.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Differentiating an `Lᵖ` norm along a path of functions and exponents

On a finite state space with measurable singletons and a finite measure `μ`, let `g s` be a family
of positive functions and `q s` a family of positive exponents, both differentiable in the real
parameter `s`. The norm `N(s) = ‖g s‖_{q s} = (∑ x, μ {x} (g s x) ^ (q s)) ^ (1 / q s)` is then
differentiable, with
`N′ = N ^ (1 - q) (q′ / q² · Ent_μ(g ^ q) + ∑ x, μ {x} g x ^ (q - 1) g′ x)`
(`MeasureTheory.hasDerivAt_lpNorm_ofReal`). Varying the exponent produces the entropy of `g ^ q`,
and varying the function produces the pairing of its derivative with `g ^ (q - 1)`.

This is the computation behind Gross's proof that a logarithmic Sobolev inequality is equivalent
to hypercontractivity of the associated semigroup: along `s ↦ H_s f` with `q (s) = 1 + e ^ (4 c s)`
the two terms are compared with each other.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics 97 (1975),
  1061–1083.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, proof of Theorem 24 (the derivative of `F(t) = ‖H_t f‖_{q(t)}`).
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {μ : Measure S} [IsFiniteMeasure μ]

/-- **The derivative of an `Lᵖ` norm along a path.** On a finite space with a finite measure, let
`g s` be functions and `q s` exponents, differentiable in `s` at `t` with derivatives `g′` and
`q′`, with `g t` positive and `q t > 0`. Then `N(s) = ‖g s‖_{q s}` has derivative
`N(t) ^ (1 - q) (q′ / q² · Ent_μ(g ^ q) + ∑ x, μ {x} g x ^ (q - 1) g′ x)` at `t`, where
`g = g t` and `q = q t`. -/
theorem hasDerivAt_lpNorm_ofReal {g : ℝ → S → ℝ} {g' : S → ℝ} {q : ℝ → ℝ} {q' t : ℝ}
    (hg : ∀ x, HasDerivAt (fun s => g s x) (g' x) t) (hq : HasDerivAt q q' t)
    (hgpos : ∀ x, 0 < g t x) (hqpos : 0 < q t) :
    HasDerivAt (fun s => lpNorm (g s) (ENNReal.ofReal (q s)) μ)
      (lpNorm (g t) (ENNReal.ofReal (q t)) μ ^ (1 - q t) *
        (q' / q t ^ 2 * μ.entropy (fun x => g t x ^ q t) +
          ∑ x, μ.real {x} * g t x ^ (q t - 1) * g' x)) t := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simpa [Measure.entropy_def] using hasDerivAt_const t (0 : ℝ)
  -- The `q`-th moment `M s = ∑ x, μ {x} g s x ^ q s`, whose `1 / q`-th power is the norm.
  set M : ℝ → ℝ := fun s => ∑ x, μ.real {x} * g s x ^ q s with hM_def
  have hM : HasDerivAt M (∑ x, μ.real {x} *
      (g' x * q t * g t x ^ (q t - 1) + q' * g t x ^ q t * Real.log (g t x))) t :=
    HasDerivAt.fun_sum fun x _ => ((hg x).rpow hq (hgpos x)).const_mul _
  have hMpos : 0 < M t := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun x => μ.real {x}) (by simpa using measureReal_univ_ne_zero (μ := μ))
    refine Finset.sum_pos' (fun y _ => by have := hgpos y; positivity) ⟨x, Finset.mem_univ x, ?_⟩
    exact mul_pos (measureReal_nonneg.lt_of_ne' hx) (Real.rpow_pos_of_pos (hgpos x) _)
  -- Near `t` the functions stay positive and the exponent stays positive, so the norm is
  -- `M ^ (1 / q)` there.
  have hev : (fun s => lpNorm (g s) (ENNReal.ofReal (q s)) μ) =ᶠ[𝓝 t]
      fun s => M s ^ (q s)⁻¹ := by
    have hq_ev : ∀ᶠ s in 𝓝 t, 0 < q s := hq.continuousAt.eventually (lt_mem_nhds hqpos)
    have hg_ev : ∀ᶠ s in 𝓝 t, ∀ x, 0 < g s x :=
      eventually_all.2 fun x => (hg x).continuousAt.eventually (lt_mem_nhds (hgpos x))
    filter_upwards [hq_ev, hg_ev] with s hs hgs
    rw [lpNorm_eq_sum_norm_rpow_toReal (by simpa using hs) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.le]
    simp only [Real.norm_of_nonneg (hgs _).le, hM_def]
  refine (((hM.rpow (hq.inv hqpos.ne') hMpos)).congr_of_eventuallyEq hev).congr_deriv ?_
  -- It remains to identify the chain-rule derivative with the stated formula.
  set L := ∑ x, μ.real {x} * (g t x ^ q t * Real.log (g t x))
  set D := ∑ x, μ.real {x} * g t x ^ (q t - 1) * g' x
  have hM' : ∑ x, μ.real {x} *
      (g' x * q t * g t x ^ (q t - 1) + q' * g t x ^ q t * Real.log (g t x)) =
        q t * D + q' * L := by
    simp only [D, L, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hent : μ.entropy (fun x => g t x ^ q t) = q t * L - M t * Real.log (M t) := by
    rw [Measure.entropy_def, integral_fintype .of_finite, integral_fintype .of_finite]
    simp only [smul_eq_mul, L, M, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [Real.log_rpow (hgpos x)]; ring
  have hN : lpNorm (g t) (ENNReal.ofReal (q t)) μ ^ (1 - q t) = M t ^ ((q t)⁻¹ - 1) := by
    rw [hev.eq_of_nhds, ← Real.rpow_mul hMpos.le]
    congr 1
    field_simp
  have hMq : M t ^ (q t)⁻¹ = M t ^ ((q t)⁻¹ - 1) * M t := by
    rw [Real.rpow_sub_one hMpos.ne', div_mul_cancel₀ _ hMpos.ne']
  simp only [Pi.inv_apply]
  rw [hM', hent, hN, hMq]
  field_simp
  ring

end MeasureTheory
