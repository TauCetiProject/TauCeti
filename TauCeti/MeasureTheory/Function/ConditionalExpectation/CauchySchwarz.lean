/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# The conditional Cauchy–Schwarz inequality

For square-integrable real functions `u` and `v`, almost everywhere
`E[u v | m]² ≤ E[u² | m] E[v² | m]`. The version for a real function `u` and a function `f` with
values in a Banach space is `‖E[u • f | m]‖² ≤ E[u² | m] E[‖f‖² | m]`. The measure is arbitrary and
`m` need not be a sub-σ-algebra: in the degenerate cases the conditional expectations vanish.

They bound the conditional mean of `f` on a null-measurable set `A` of finite measure by the
conditional probability of `A` and the conditional second moment of `f` on `A`:
`‖E[1_A f | m]‖² ≤ P[A | m] E[1_A ‖f‖² | m]`. This only requires `f` to be square integrable on `A`.
For a finite measure and a globally square-integrable, conditionally centered `f`, that is
`E[f | m] = 0`, an alternative bound in terms of the full conditional second moment of `f` is
`‖E[1_A f | m]‖² ≤ P[A | m] P[Aᶜ | m] E[‖f‖² | m]`.

## Main results

* `MeasureTheory.MemLp.condExp_mul_sq_le`: the inequality for real functions.
* `MeasureTheory.MemLp.norm_condExp_smul_sq_le`: the inequality for the product of a real function
  and a Banach-valued function.
* `MeasureTheory.MemLp.norm_condExp_indicator_sq_le`: the inequality on a set.
* `MeasureTheory.MemLp.norm_condExp_indicator_sq_le_mul`: the inequality on a set, for a
  conditionally centered function.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declarations
`condExp_mul_sq_le` and `norm_condExp_smul_sq_le`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.MemLp

variable {Ω F : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Conditional Cauchy–Schwarz inequality** for real functions: for square-integrable `u` and
`v`, `E[u v | m]² ≤ E[u² | m] E[v² | m]` almost everywhere. -/
theorem condExp_mul_sq_le {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∀ᵐ ω ∂P, P[u * v | m] ω ^ 2 ≤ P[u ^ 2 | m] ω * P[v ^ 2 | m] ω := by
  have huv : Integrable (u * v) P := hu.integrable_mul hv
  have hu2 : Integrable (u ^ 2) P := hu.integrable_sq
  have hv2 : Integrable (v ^ 2) P := hv.integrable_sq
  -- The conditional expectation of `(q v - u)²` is nonnegative for all rational `q` at once.
  have hq (q : ℚ) : ∀ᵐ ω ∂P,
      0 ≤ P[v ^ 2 | m] ω * (q * q) + -2 * P[u * v | m] ω * q + P[u ^ 2 | m] ω := by
    have h_eq : (fun ω ↦ (q * v ω - u ω) ^ 2)
        = (q * q : ℝ) • v ^ 2 + (-2 * q : ℝ) • (u * v) + u ^ 2 := by
      ext ω
      simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_nonneg : 0 ≤ᵐ[P] P[fun ω ↦ (q * v ω - u ω) ^ 2 | m] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    rw [h_eq] at h_nonneg
    filter_upwards [h_nonneg,
      condExp_add ((hv2.smul (q * q : ℝ)).add (huv.smul (-2 * q : ℝ))) hu2 m,
      condExp_add (hv2.smul (q * q : ℝ)) (huv.smul (-2 * q : ℝ)) m,
      condExp_smul (μ := P) (q * q : ℝ) (v ^ 2) m,
      condExp_smul (μ := P) (-2 * q : ℝ) (u * v) m] with ω h1 h2 h3 h4 h5
    simp only [h2, h3, h4, h5, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith
  filter_upwards [ae_all_iff.2 hq] with ω hω
  have h_disc := discrim_le_zero fun x : ℝ ↦
    Rat.denseRange_cast.induction_on (p := fun x : ℝ ↦
      0 ≤ P[v ^ 2 | m] ω * (x * x) + -2 * P[u * v | m] ω * x + P[u ^ 2 | m] ω) x
      (isClosed_le continuous_const (by fun_prop)) hω
  rw [discrim] at h_disc
  linarith

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Ω → F} {A : Set Ω}

/-- **Conditional Cauchy–Schwarz inequality** for the product of a real function `u` and a function
`f` with values in a Banach space, both square integrable:
`‖E[u • f | m]‖² ≤ E[u² | m] E[‖f‖² | m]` almost everywhere. -/
theorem norm_condExp_smul_sq_le {u : Ω → ℝ} (hu : MemLp u 2 P) (hf : MemLp f 2 P) :
    ∀ᵐ ω ∂P, ‖P[u • f | m] ω‖ ^ 2 ≤ P[u ^ 2 | m] ω * P[fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  have h_norm : (fun ω ↦ ‖(u • f) ω‖) = (fun ω ↦ ‖u ω‖) * fun ω ↦ ‖f ω‖ := by
    ext ω
    simp [norm_smul]
  have h_sq : (fun ω ↦ ‖u ω‖) ^ 2 = u ^ 2 := by
    ext ω
    simp
  filter_upwards [norm_condExp_le (μ := P) (m := m) (u • f), hu.norm.condExp_mul_sq_le hf.norm]
    with ω h1 h2
  rw [h_norm] at h1
  rw [h_sq] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Conditional Cauchy–Schwarz inequality on a set**: for a null-measurable set `A` of finite
measure and a function `f` which is square integrable on `A`,
`‖E[1_A f | m]‖² ≤ P[A | m] E[1_A ‖f‖² | m]` almost everywhere. -/
theorem norm_condExp_indicator_sq_le (hf : MemLp f 2 (P.restrict A)) (hA : NullMeasurableSet A P)
    (hPA : P A ≠ ∞) :
    ∀ᵐ ω ∂P, ‖P[A.indicator f | m] ω‖ ^ 2 ≤
      P[A.indicator (1 : Ω → ℝ) | m] ω * P[A.indicator fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  have hA1 : MemLp (A.indicator (1 : Ω → ℝ)) 2 P := memLp_indicator_const 2 hA 1 (.inr hPA)
  have h := hA1.norm_condExp_smul_sq_le (m := m) ((memLp_indicator_iff_restrict hA).2 hf)
  have h1 : A.indicator (1 : Ω → ℝ) • A.indicator f = A.indicator f := funext fun ω ↦ by
    simpa [indicator_indicator] using
      (indicator_smul_apply_left A (1 : Ω → ℝ) (A.indicator f) ω).symm
  have h2 : A.indicator (1 : Ω → ℝ) ^ 2 = A.indicator 1 := by
    rw [sq, ← inter_indicator_one, inter_self]
  have h3 : (fun ω ↦ ‖A.indicator f ω‖ ^ 2) = A.indicator fun ω ↦ ‖f ω‖ ^ 2 :=
    (indicator_comp_of_zero (g := fun x : F ↦ ‖x‖ ^ 2) (by simp)).symm
  rwa [h1, h2, h3] at h

/-- **Conditional Cauchy–Schwarz inequality on a set, for a centered function**: for a finite
measure, a square-integrable `f` with `E[f | m] = 0` and a null-measurable set `A`,
`‖E[1_A f | m]‖² ≤ P[A | m] P[Aᶜ | m] E[‖f‖² | m]` almost everywhere. -/
theorem norm_condExp_indicator_sq_le_mul [IsFiniteMeasure P] (hf : MemLp f 2 P)
    (hf_cond : P[f | m] =ᵐ[P] 0) (hA : NullMeasurableSet A P) :
    ∀ᵐ ω ∂P, ‖P[A.indicator f | m] ω‖ ^ 2 ≤ P[A.indicator (1 : Ω → ℝ) | m] ω *
      P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω * P[fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  by_cases hm : m ≤ mΩ
  swap; · simp [condExp_of_not_le hm]
  have hfi : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := hf.integrable_norm_pow two_ne_zero
  have h_add := condExp_add (μ := P) (hfi.indicator₀ hA) (hfi.indicator₀ hA.compl) m
  have h_add2 := condExp_add (μ := P) (hf2.indicator₀ hA) (hf2.indicator₀ hA.compl) m
  rw [indicator_self_add_compl] at h_add h_add2
  filter_upwards [(hf.restrict A).norm_condExp_indicator_sq_le (m := m) hA (measure_ne_top P A),
    (hf.restrict Aᶜ).norm_condExp_indicator_sq_le (m := m) hA.compl (measure_ne_top P Aᶜ),
    h_add, h_add2, hf_cond, TauCeti.condExp_indicator_one_add_compl hm hA,
    condExp_nonneg (μ := P) (m := m) (ae_of_all _ (indicator_nonneg (s := A) fun ω _ ↦
      zero_le_one (α := ℝ))),
    condExp_nonneg (μ := P) (m := m) (ae_of_all _ (indicator_nonneg (s := Aᶜ) fun ω _ ↦
      zero_le_one (α := ℝ)))] with ω h1 h2 h3 h4 h5 h6 ha hb
  -- `E[1_{Aᶜ} f | m] = - E[1_A f | m]`, so both bounds hold for `E[1_A f | m]`.
  rw [h5, Pi.add_apply, Pi.zero_apply, eq_comm, add_comm] at h3
  rw [eq_neg_of_add_eq_zero_left h3, norm_neg] at h2
  rw [h4, Pi.add_apply]
  set x := ‖P[A.indicator f | m] ω‖ ^ 2
  calc x = P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω * x + P[A.indicator (1 : Ω → ℝ) | m] ω * x := by
        rw [← add_mul, add_comm, h6, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hb) (mul_le_mul_of_nonneg_left h2 ha)
    _ = _ := by ring

end MeasureTheory.MemLp
