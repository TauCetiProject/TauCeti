/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Process.Stopping.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The Robbins–Siegmund theorem

Let `V`, `β`, `ζ : ℕ → Ω → ℝ` be nonnegative processes adapted to a filtration `ℱ` on a finite
measure space, with `V n` integrable. Suppose that `V` is an *almost supermartingale* in the sense
of Robbins and Siegmund:
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n` almost everywhere, for every `n`.

In the general form, `a : ℕ → Ω → ℝ` is a nonnegative adapted process. Then, for almost every
`ω` with `∑ₙ a n ω < ∞` and `∑ₙ β n ω < ∞`,

* `V n ω` converges to a real limit
  (`MeasureTheory.StronglyAdapted.ae_tendsto_of_robbinsSiegmund`);
* `∑ₙ ζ n ω < ∞` (`MeasureTheory.StronglyAdapted.ae_summable_of_robbinsSiegmund`).

When `a` and `β` are deterministic nonnegative summable sequences, both conclusions hold for almost
every `ω` (`MeasureTheory.StronglyAdapted.ae_summable_and_tendsto_of_robbinsSiegmund_of_summable`).

In the integrable form, `a : ℕ → ℝ` is a deterministic nonnegative summable sequence, each `β n` is
integrable and the expectations of the `β n` are summable. Then

* `∑ₙ β n ω < ∞` for almost every `ω`, the expectations `E[V n]` are bounded and
  `∑ₙ E[ζ n] < ∞` (`TauCeti.robbinsSiegmund_integrable`); this needs neither adaptedness of `V`,
  `β`, `ζ` (only almost everywhere strong measurability of `ζ`) nor a finite measure (only a
  σ-finite filtration);
* `V n ω` converges to a real limit for almost every `ω`
  (`MeasureTheory.StronglyAdapted.ae_tendsto_of_robbinsSiegmund_integrable`);
* `∑ₙ ζ n ω < ∞` for almost every `ω` (`TauCeti.ae_summable_of_robbinsSiegmund_integrable`),
  under the same hypotheses as `TauCeti.robbinsSiegmund_integrable`.

This is the form of the theorem used for stochastic approximation: for stochastic gradient descent
`V n` is a distance or an optimality gap of the `n`-th iterate, `β n` a variance term and `ζ n` the
decrease that the method guarantees.

## Implementation notes

The proof first treats `a = 0` with integrable `β` whose expectations are summable. Then
`V n - ∑_{i<n} (β i - ζ i)` is a supermartingale, and since `V n + ∑_{i<n} ζ i ≥ 0` its `L¹` norm
is at most `E[V 0] + 2 ∑ᵢ E[β i]`, so it converges almost everywhere by Doob's convergence
theorem. On the almost sure event where `∑ β` converges, so does `V n + ∑_{i<n} ζ i`; its two
nonnegative parts then converge separately.

The general form reduces to `a = 0` by dividing `V n` by `∏_{i<n} (1 + a i)`, and `β n`, `ζ n` by
`∏_{i≤n} (1 + a i)`; these `ℱ n`-measurable products are at least `1` and at most
`exp (∑ᵢ a i)`, and converge where `∑ a` does. The bounds in expectation of the integrable form
use the same division; its almost everywhere summability of `ζ` follows from the summability of
the `E[ζ n]`, and its almost everywhere convergence of `V` is that of the general form.

For `a = 0` and `β` not integrable, the proof stops the processes, for each `K : ℕ`, once the
partial sums of `β` exceed `K`: the stopped perturbations are bounded and have partial sums at
most `K`, so the integrable case applies to them, and almost every path along which `∑ β`
converges is never stopped for a large enough `K`.

## References

* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in *Optimizing methods in statistics*, Academic Press, 1971, 233–257,
  Theorem 1.
* P. L. Combettes and J.-C. Pesquet, *Stochastic quasi-Fejér block-coordinate fixed point
  iterations with random sweeping*, SIAM J. Optim. 25 (2015), 1221–1248, Lemma 2.2.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀}
  {V β ζ : ℕ → Ω → ℝ}

/-! ### Partial products -/

/-- For a nonnegative `a`, the partial products `∏_{i<n} (1 + a i)` are at least `1`. -/
private lemma one_le_prod_range_one_add {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (n : ℕ) :
    1 ≤ ∏ i ∈ range n, (1 + a i) :=
  one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (ha0 i)

/-- For a nonnegative `a`, the partial products `∏_{i<n} (1 + a i)` are positive. -/
private lemma prod_range_one_add_pos {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (n : ℕ) :
    0 < ∏ i ∈ range n, (1 + a i) :=
  zero_lt_one.trans_le (one_le_prod_range_one_add ha0 n)

/-- For a nonnegative summable `a`, dividing a nonnegative `x` by `∏_{i<n} (1 + a i)` loses at
most the factor `exp (∑' i, a i)`. -/
private lemma le_exp_tsum_mul_inv_prod_range_one_add {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha : Summable a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ Real.exp (∑' i, a i) * ((∏ i ∈ range n, (1 + a i))⁻¹ * x) := by
  have hq := prod_range_one_add_pos ha0 n
  have hle : ∏ i ∈ range n, (1 + a i) ≤ Real.exp (∑' i, a i) :=
    (Real.prod_one_add_le_exp_sum _ ha0).trans
      (Real.exp_le_exp.2 (ha.sum_le_tsum _ fun i _ ↦ ha0 i))
  exact ((inv_mul_le_iff₀ hq).1 le_rfl).trans
    (mul_le_mul_of_nonneg_right hle (mul_nonneg (inv_nonneg.2 hq.le) hx))

/-- Dividing `y ≤ (1 + a n) v + b - z` by `∏_{i≤n} (1 + a i)`: the factor `1 + a n` cancels in
front of `v`, which is left divided by `∏_{i<n} (1 + a i)`. -/
private lemma inv_prod_range_succ_mul_le {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (n : ℕ)
    {y v b z : ℝ} (h : y ≤ (1 + a n) * v + b - z) :
    (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * y ≤ (∏ i ∈ range n, (1 + a i))⁻¹ * v +
      (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * b - (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * z := by
  have hq := prod_range_one_add_pos ha0 n
  have ha : 0 < 1 + a n := by linarith [ha0 n]
  rw [prod_range_succ]
  calc _ ≤ ((∏ i ∈ range n, (1 + a i)) * (1 + a n))⁻¹ * ((1 + a n) * v + b - z) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (mul_pos hq ha).le)
    _ = _ := by field_simp

/-! ### The case `a = 0` -/

section Zero

/-- In the recursion with a deterministic factor `a`, each decrease term `ζ n` is integrable, being
squeezed between `0` and `(1 + a n) V n + β n`. -/
private lemma integrable_of_robbinsSiegmund {a : ℕ → ℝ} (hζ : ∀ n, AEStronglyMeasurable (ζ n) P)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) (n : ℕ) :
    Integrable (ζ n) P := by
  refine (((hVi n).const_mul (1 + a n)).add (hβi n)).mono' (hζ n) ?_
  filter_upwards [hrec n, condExp_nonneg (m := ℱ n) (Eventually.of_forall (hV0 (n + 1)))]
    with ω h hpos
  rw [Real.norm_of_nonneg (hζ0 n ω)]
  simp only [Pi.zero_apply] at hpos
  simp only [Pi.add_apply]
  linarith

/-- In the recursion with `a = 0`, `V n - ∑_{i<n} (β i - ζ i)` is a supermartingale. -/
private lemma supermartingale_robbinsSiegmund_zero [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P) (hζi : ∀ n, Integrable (ζ n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) :
    Supermartingale (fun n ↦ V n - fun ω ↦ ∑ i ∈ range n, (β i ω - ζ i ω)) ℱ P := by
  have hSm : ∀ n k, n ≤ k + 1 →
      StronglyMeasurable[ℱ k] fun ω ↦ ∑ i ∈ range n, (β i ω - ζ i ω) :=
    fun n k hnk ↦ Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      ((hβ i).sub (hζ i)).mono (ℱ.mono (by have := mem_range.1 hi; omega))
  have hSi : ∀ n, Integrable (fun ω ↦ ∑ i ∈ range n, (β i ω - ζ i ω)) P := fun n ↦
    integrable_finsetSum _ fun i _ ↦ (hβi i).sub (hζi i)
  refine supermartingale_nat (fun n ↦ (hV n).sub (hSm n n n.le_succ))
    (fun n ↦ (hVi n).sub (hSi n)) fun n ↦ ?_
  have hS : P[fun ω ↦ ∑ i ∈ range (n + 1), (β i ω - ζ i ω) | ℱ n] =
      fun ω ↦ ∑ i ∈ range (n + 1), (β i ω - ζ i ω) :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hSm (n + 1) n le_rfl) (hSi (n + 1))
  filter_upwards [condExp_sub (hVi (n + 1)) (hSi (n + 1)) (ℱ n), hrec n] with ω h1 h2
  rw [h1]
  simp only [Pi.sub_apply]
  rw [hS]
  simp only [sum_range_succ]
  linarith

/-- In the recursion with `a = 0`, `E[V n] + ∑_{i<n} E[ζ i] ≤ E[V 0] + ∑_{i<n} E[β i]`. -/
private lemma integral_add_sum_le_robbinsSiegmund_zero [SigmaFiniteFiltration P ℱ]
    (hVi : ∀ n, Integrable (V n) P) (hβi : ∀ n, Integrable (β n) P)
    (hζi : ∀ n, Integrable (ζ n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) (n : ℕ) :
    ∫ ω, V n ω ∂P + ∑ i ∈ range n, ∫ ω, ζ i ω ∂P ≤
      ∫ ω, V 0 ω ∂P + ∑ i ∈ range n, ∫ ω, β i ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∫ ω, P[V (n + 1) | ℱ n] ω ∂P ≤ ∫ ω, V n ω + β n ω - ζ n ω ∂P :=
      integral_mono_ae integrable_condExp (((hVi n).add (hβi n)).sub (hζi n)) (hrec n)
    rw [integral_condExp (ℱ.le n),
      integral_sub (f := fun ω ↦ V n ω + β n ω) ((hVi n).add (hβi n)) (hζi n),
      integral_add (hVi n) (hβi n)] at h
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- In the recursion with `a = 0`, almost everywhere where `∑ β` converges, so does `∑ ζ`, and
`V n` converges. -/
private lemma ae_summable_and_tendsto_robbinsSiegmund_zero [IsFiniteMeasure P]
    (hV : StronglyAdapted ℱ V) (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω)
    (hVi : ∀ n, Integrable (V n) P) (hβi : ∀ n, Integrable (β n) P)
    (hζi : ∀ n, Integrable (ζ n) P) (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (β · ω) → Summable (ζ · ω) ∧ ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  have hsup := supermartingale_robbinsSiegmund_zero hV hβ hζ hVi hβi hζi hrec
  set W : ℕ → Ω → ℝ := fun n ↦ V n - fun ω ↦ ∑ i ∈ range n, (β i ω - ζ i ω) with hW
  -- `|W n| ≤ W n + 2 ∑_{i<n} β i`, since `W n + ∑_{i<n} β i = V n + ∑_{i<n} ζ i ≥ 0`.
  have hL1 : ∀ n, ∫ ω, ‖W n ω‖ ∂P ≤ ∫ ω, V 0 ω ∂P + 2 * ∑' i, ∫ ω, β i ω ∂P := by
    intro n
    have hpt : ∀ ω, ‖W n ω‖ ≤ W n ω + 2 * ∑ i ∈ range n, β i ω := by
      intro ω
      have h1 : 0 ≤ ∑ i ∈ range n, β i ω := sum_nonneg fun i _ ↦ hβ0 i ω
      have h2 : 0 ≤ ∑ i ∈ range n, ζ i ω := sum_nonneg fun i _ ↦ hζ0 i ω
      have h3 : W n ω = V n ω - (∑ i ∈ range n, β i ω - ∑ i ∈ range n, ζ i ω) := by
        simp [hW, sum_sub_distrib]
      rw [Real.norm_eq_abs, abs_le']
      constructor <;> linarith [hV0 n ω]
    have hβn : ∀ n, Integrable (fun ω ↦ ∑ i ∈ range n, β i ω) P := fun n ↦
      integrable_finsetSum _ fun i _ ↦ hβi i
    have h1 : ∫ ω, ‖W n ω‖ ∂P ≤ ∫ ω, W n ω + 2 * ∑ i ∈ range n, β i ω ∂P :=
      integral_mono (hsup.integrable n).norm ((hsup.integrable n).add ((hβn n).const_mul 2)) hpt
    rw [integral_add (hsup.integrable n) ((hβn n).const_mul 2), integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hβi i] at h1
    have h2 : ∫ ω, W n ω ∂P ≤ ∫ ω, W 0 ω ∂P := by
      simpa using hsup.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    have h3 : ∑ i ∈ range n, ∫ ω, β i ω ∂P ≤ ∑' i, ∫ ω, β i ω ∂P :=
      hβs.sum_le_tsum _ fun i _ ↦ integral_nonneg (hβ0 i)
    have h4 : ∫ ω, W 0 ω ∂P = ∫ ω, V 0 ω ∂P := by simp [hW]
    linarith
  have hbdd : ⨆ n, eLpNorm ((-W) n) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
      (ENNReal.ofReal_lt_top (r := ∫ ω, V 0 ω ∂P + 2 * ∑' i, ∫ ω, β i ω ∂P))
    rw [Pi.neg_apply, eLpNorm_neg, (hsup.integrable n).eLpNorm_one_eq_ofReal_integral_norm]
    exact ENNReal.ofReal_le_ofReal (hL1 n)
  filter_upwards [hsup.neg.exists_ae_tendsto_of_bdd hbdd] with ω hω hβω
  obtain ⟨c, hc⟩ := hω
  refine summable_and_tendsto_of_tendsto_add_sum (fun n ↦ hV0 n ω) (fun n ↦ hζ0 n ω)
    (L := -c + ∑' i, β i ω) ?_
  refine (hc.neg.add hβω.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
  simp only [hW, Pi.neg_apply, Pi.sub_apply, neg_neg, sum_sub_distrib]
  ring

end Zero

/-! ### A deterministic factor -/

section Factor

variable {a : ℕ → ℝ}

/-- Dividing `V (n + 1)` by `∏_{i≤n} (1 + a i)` turns the recursion into the one with `a = 0`,
for `V n` divided by `∏_{i<n} (1 + a i)` and `β n`, `ζ n` divided by `∏_{i≤n} (1 + a i)`. -/
private lemma condExp_smul_le_of_robbinsSiegmund (ha0 : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) (n : ℕ) :
    P[(∏ i ∈ range (n + 1), (1 + a i))⁻¹ • V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦
      ((∏ i ∈ range n, (1 + a i))⁻¹ • V n) ω + ((∏ i ∈ range (n + 1), (1 + a i))⁻¹ • β n) ω -
        ((∏ i ∈ range (n + 1), (1 + a i))⁻¹ • ζ n) ω := by
  filter_upwards [condExp_smul (m := ℱ n) (μ := P) (∏ i ∈ range (n + 1), (1 + a i))⁻¹
    (V (n + 1)), hrec n] with ω h1 h2
  rw [h1]
  exact inv_prod_range_succ_mul_le ha0 n h2

/-- The bound in expectation of the case `a = 0`, applied to `V n / ∏_{i<n} (1 + a i)`,
`β n / ∏_{i≤n} (1 + a i)` and `ζ n / ∏_{i≤n} (1 + a i)`. -/
private lemma integral_add_sum_le_robbinsSiegmund_rescaled [SigmaFiniteFiltration P ℱ]
    (hζ : ∀ n, AEStronglyMeasurable (ζ n) P) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (ha0 : ∀ n, 0 ≤ a n) (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) (n : ℕ) :
    ∫ ω, (∏ i ∈ range n, (1 + a i))⁻¹ * V n ω ∂P +
        ∑ i ∈ range n, ∫ ω, (∏ j ∈ range (i + 1), (1 + a j))⁻¹ * ζ i ω ∂P ≤
      ∫ ω, V 0 ω ∂P + ∑' i, ∫ ω, β i ω ∂P := by
  set q : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (1 + a i) with hq
  have hq1 : ∀ n, (q n)⁻¹ ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (one_le_prod_range_one_add ha0 n)
  have hβle : ∀ n ω, ((q (n + 1))⁻¹ • β n) ω ≤ β n ω := fun n ω ↦
    mul_le_of_le_one_left (hβ0 n ω) (hq1 _)
  have hVi' : ∀ n, Integrable ((q n)⁻¹ • V n) P := fun n ↦ (hVi n).smul _
  have hβi' : ∀ n, Integrable ((q (n + 1))⁻¹ • β n) P := fun n ↦ (hβi n).smul _
  have hrec' := condExp_smul_le_of_robbinsSiegmund ha0 hrec
  have hζi' : ∀ n, Integrable ((q (n + 1))⁻¹ • ζ n) P := fun n ↦
    (integrable_of_robbinsSiegmund hζ hV0 hζ0 hVi hβi hrec n).smul _
  have hβint : ∀ n, ∫ ω, ((q (n + 1))⁻¹ • β n) ω ∂P ≤ ∫ ω, β n ω ∂P := fun n ↦
    integral_mono (hβi' n) (hβi n) (hβle n)
  have h := integral_add_sum_le_robbinsSiegmund_zero hVi' hβi' hζi' hrec' n
  have h2 : ∑ i ∈ range n, ∫ ω, ((q (i + 1))⁻¹ • β i) ω ∂P ≤ ∑' i, ∫ ω, β i ω ∂P :=
    (sum_le_sum fun i _ ↦ hβint i).trans
      (hβs.sum_le_tsum _ fun i _ ↦ integral_nonneg (hβ0 i))
  simp only [Pi.smul_apply, smul_eq_mul, hq, range_zero, prod_empty, inv_one, one_mul] at h h2
  linarith

/-- **The Robbins–Siegmund theorem, integrable form.** Let `ℱ` be a σ-finite filtration, `V`, `β`,
`ζ` nonnegative processes with `ζ n` almost everywhere strongly measurable and `V n`, `β n`
integrable, and `a` a nonnegative summable sequence, such that
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n` almost everywhere. If `∑ₙ E[β n] < ∞`, then
`∑ₙ β n < ∞` almost everywhere, the expectations `E[V n]` are bounded, and
`∑ₙ E[ζ n] < ∞`. -/
theorem robbinsSiegmund_integrable [SigmaFiniteFiltration P ℱ]
    (hζ : ∀ n, AEStronglyMeasurable (ζ n) P)
    (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    (∀ᵐ ω ∂P, Summable (β · ω)) ∧ BddAbove (Set.range fun n ↦ ∫ ω, V n ω ∂P) ∧
      Summable fun n ↦ ∫ ω, ζ n ω ∂P := by
  have hq := prod_range_one_add_pos ha0
  have hζ0' : ∀ n, 0 ≤ ∫ ω, (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * ζ n ω ∂P := fun n ↦
    integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.2 (hq _).le) (hζ0 n ω)
  have hV0' : ∀ n, 0 ≤ ∫ ω, (∏ i ∈ range n, (1 + a i))⁻¹ * V n ω ∂P := fun n ↦
    integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.2 (hq _).le) (hV0 n ω)
  have hB := integral_add_sum_le_robbinsSiegmund_rescaled hζ hV0 hβ0 hζ0 hVi hβi ha0 hβs hrec
  set B := ∫ ω, V 0 ω ∂P + ∑' i, ∫ ω, β i ω ∂P
  refine ⟨?_, ⟨Real.exp (∑' i, a i) * B, ?_⟩, ?_⟩
  · exact ae_summable_of_summable_integral (fun n ↦ .of_forall (hβ0 n)) hβi hβs
  · rintro _ ⟨n, rfl⟩
    have h : (∏ i ∈ range n, (1 + a i))⁻¹ * ∫ ω, V n ω ∂P ≤ B := by
      rw [← integral_const_mul]
      linarith [hB n, sum_nonneg fun i (_ : i ∈ range n) ↦ hζ0' i]
    exact (le_exp_tsum_mul_inv_prod_range_one_add ha0 ha n (integral_nonneg (hV0 n))).trans
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  · have hz : Summable fun n ↦ ∫ ω, (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * ζ n ω ∂P :=
      summable_of_sum_range_le (c := B) hζ0' fun n ↦ by linarith [hB n, hV0' n]
    refine (hz.mul_left (Real.exp (∑' i, a i))).of_nonneg_of_le
      (fun n ↦ integral_nonneg (hζ0 n)) fun n ↦ ?_
    rw [integral_const_mul]
    exact le_exp_tsum_mul_inv_prod_range_one_add ha0 ha _ (integral_nonneg (hζ0 n))

/-- **The Robbins–Siegmund theorem, integrable form: summability.** Under the hypotheses of
`TauCeti.robbinsSiegmund_integrable`, `∑ₙ ζ n < ∞` almost everywhere. -/
theorem ae_summable_of_robbinsSiegmund_integrable [SigmaFiniteFiltration P ℱ]
    (hζ : ∀ n, AEStronglyMeasurable (ζ n) P)
    (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (ζ · ω) :=
  ae_summable_of_summable_integral (fun n ↦ .of_forall (hζ0 n))
    (integrable_of_robbinsSiegmund hζ hV0 hζ0 hVi hβi hrec)
    (robbinsSiegmund_integrable hζ hV0 hβ0 hζ0 hVi hβi ha0 ha hβs hrec).2.2

end Factor

/-! ### Random factors and perturbations -/

section Random

/-- Stopping the recursion with `a = 0` once the partial sums of `β` exceed `K` preserves it:
`V n` is replaced by `0` from the first `n` whose partial sum `∑_{i<n} β i` exceeds `K` on, and
`β n`, `ζ n` from the first `n` with `∑_{i≤n} β i > K` on. -/
private lemma condExp_indicator_le_robbinsSiegmund (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) {K : ℝ} {n : ℕ}
    (hT : MeasurableSet[ℱ n] {ω | ∑ i ∈ range (n + 1), β i ω ≤ K}) :
    P[{ω | ∑ i ∈ range (n + 1), β i ω ≤ K}.indicator (V (n + 1)) | ℱ n] ≤ᵐ[P] fun ω ↦
      {ω | ∑ i ∈ range n, β i ω ≤ K}.indicator (V n) ω +
        {ω | ∑ i ∈ range (n + 1), β i ω ≤ K}.indicator (β n) ω -
          {ω | ∑ i ∈ range (n + 1), β i ω ≤ K}.indicator (ζ n) ω := by
  filter_upwards [condExp_indicator (hVi (n + 1)) hT, hrec n] with ω h1 h2
  rw [h1]
  by_cases h : ∑ i ∈ range (n + 1), β i ω ≤ K
  · have hn : ∑ i ∈ range n, β i ω ≤ K := by
      rw [sum_range_succ] at h
      linarith [hβ0 n ω]
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq, h, hn, ↓reduceIte] using h2
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, sub_zero, add_zero]
    exact ite_nonneg (hV0 n ω) le_rfl

/-- The case `a = 0` stopped at level `K`: the processes of
`condExp_indicator_le_robbinsSiegmund` satisfy the hypotheses of the integrable form, because
the stopped perturbations and their partial sums are at most `K`. -/
private lemma ae_summable_and_tendsto_robbinsSiegmund_zero_stopped [IsFiniteMeasure P]
    (hV : StronglyAdapted ℱ V) (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω)
    (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) (K : ℕ) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ {ω | ∑ i ∈ range (n + 1), β i ω ≤ K}.indicator (ζ n) ω) ∧
      ∃ l, Tendsto (fun n ↦ {ω | ∑ i ∈ range n, β i ω ≤ K}.indicator (V n) ω) atTop (𝓝 l) := by
  set T : ℕ → Set Ω := fun n ↦ {ω | ∑ i ∈ range n, β i ω ≤ K}
  have hTs : ∀ n, MeasurableSet[ℱ n] (T (n + 1)) := fun n ↦
    TauCeti.MeasureTheory.measurableSet_sum_range_le hβ stronglyMeasurable_const
  have hT : ∀ n, MeasurableSet[ℱ n] (T n) := fun
    | 0 => by simp [T]
    | n + 1 => ℱ.mono n.le_succ _ (hTs n)
  have hβ0' : ∀ n ω, 0 ≤ (T (n + 1)).indicator (β n) ω := fun n ↦
    Set.indicator_nonneg fun ω _ ↦ hβ0 n ω
  have hsum : ∀ ω N, ∑ n ∈ range N, (T (n + 1)).indicator (β n) ω ≤ K := fun ω N ↦ by
    convert sum_range_ite_sum_le_le (hβ0 · ω) (Nat.cast_nonneg K) N using 2 with n
    simp [T, Set.indicator_apply]
  have hβi' : ∀ n, Integrable ((T (n + 1)).indicator (β n)) P := fun n ↦
    .of_bound ((((hβ n).indicator (hTs n)).mono (ℱ.le n)).aestronglyMeasurable) K
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hβ0' n ω)]
        exact (single_le_sum (fun m _ ↦ hβ0' m ω) (self_mem_range_succ n)).trans
          (hsum ω (n + 1)))
  have hβs' : Summable fun n ↦ ∫ ω, (T (n + 1)).indicator (β n) ω ∂P := by
    refine summable_of_sum_range_le (c := K * P.real Set.univ)
      (fun n ↦ integral_nonneg (hβ0' n)) fun N ↦ ?_
    rw [← integral_finsetSum _ fun n _ ↦ hβi' n]
    calc _ ≤ ∫ _, (K : ℝ) ∂P :=
          integral_mono (integrable_finsetSum _ fun n _ ↦ hβi' n) (integrable_const _)
            fun ω ↦ hsum ω N
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hV0' : ∀ n ω, 0 ≤ (T n).indicator (V n) ω := fun n ↦
    Set.indicator_nonneg fun ω _ ↦ hV0 n ω
  have hζ0' : ∀ n ω, 0 ≤ (T (n + 1)).indicator (ζ n) ω := fun n ↦
    Set.indicator_nonneg fun ω _ ↦ hζ0 n ω
  have hVi' : ∀ n, Integrable ((T n).indicator (V n)) P := fun n ↦
    (hVi n).indicator (ℱ.le n _ (hT n))
  have hrec' := fun n ↦
    condExp_indicator_le_robbinsSiegmund hV0 hβ0 hVi hrec (hTs n)
  have hζ' : StronglyAdapted ℱ fun n ↦ (T (n + 1)).indicator (ζ n) := fun n ↦
    (hζ n).indicator (hTs n)
  have hζi' := integrable_of_robbinsSiegmund (a := 0)
    (fun n ↦ ((hζ' n).mono (ℱ.le n)).aestronglyMeasurable) hV0' hζ0' hVi' hβi'
    (by simpa using hrec')
  filter_upwards [ae_summable_and_tendsto_robbinsSiegmund_zero
    (fun n ↦ (hV n).indicator (hT n))
    (fun n ↦ (hβ n).indicator (hTs n)) hζ' hV0' hβ0' hζ0' hVi' hβi' hζi' hβs'
    hrec'] with ω h
  exact h (summable_of_sum_range_le (hβ0' · ω) (hsum ω))

/-- In the recursion with `a = 0`, almost everywhere where `∑ β` converges, so does `∑ ζ`, and
`V n` converges, without any integrability of `β`. -/
private lemma ae_summable_and_tendsto_robbinsSiegmund_zero_of_summable [IsFiniteMeasure P]
    (hV : StronglyAdapted ℱ V) (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω)
    (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (β · ω) → Summable (ζ · ω) ∧ ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  filter_upwards [ae_all_iff.2
    (ae_summable_and_tendsto_robbinsSiegmund_zero_stopped hV hβ hζ hV0 hβ0 hζ0 hVi hrec)]
    with ω h hβω
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' n, β n ω)
  have hmem : ∀ n, ∑ i ∈ range n, β i ω ≤ K := fun n ↦
    (hβω.sum_le_tsum _ fun i _ ↦ hβ0 i ω).trans hK
  obtain ⟨hz, l, hl⟩ := h K
  exact ⟨hz.congr fun n ↦ Set.indicator_of_mem (hmem (n + 1)) _,
    l, hl.congr fun n ↦ Set.indicator_of_mem (hmem n) _⟩

variable {a : ℕ → Ω → ℝ}

/-- The two conclusions of the Robbins–Siegmund theorem, obtained from the case `a = 0` by
dividing `V n` by `∏_{i<n} (1 + a i)`, and `β n`, `ζ n` by `∏_{i≤n} (1 + a i)`. -/
private lemma ae_summable_and_tendsto_of_robbinsSiegmund [IsFiniteMeasure P]
    (hV : StronglyAdapted ℱ V) (ha : StronglyAdapted ℱ a) (hβ : StronglyAdapted ℱ β)
    (hζ : StronglyAdapted ℱ ζ) (hV0 : ∀ n ω, 0 ≤ V n ω) (ha0 : ∀ n ω, 0 ≤ a n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n ω) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (a · ω) → Summable (β · ω) →
      Summable (ζ · ω) ∧ ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  set q : ℕ → Ω → ℝ := fun n ω ↦ (∏ i ∈ range n, (1 + a i ω))⁻¹ with hq
  have hqm : ∀ n k, n ≤ k + 1 → StronglyMeasurable[ℱ k] (q n) := fun n k hnk ↦
    ((Finset.stronglyMeasurable_fun_prod _ fun i hi ↦ (stronglyMeasurable_const.add (ha i)).mono
      (ℱ.mono (by have := mem_range.1 hi; omega))).measurable.inv).stronglyMeasurable
  have hq0 : ∀ n ω, 0 ≤ q n ω := fun n ω ↦ inv_nonneg.2 (prod_range_one_add_pos (ha0 · ω) n).le
  have hq1 : ∀ n ω, q n ω ≤ 1 := fun n ω ↦
    inv_le_one_of_one_le₀ (one_le_prod_range_one_add (ha0 · ω) n)
  have hqb : ∀ n, ∀ᵐ ω ∂P, ‖q n ω‖ ≤ 1 := fun n ↦ .of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hq0 n ω)]; exact hq1 n ω
  have hrec' : ∀ n, P[q (n + 1) * V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦
      (q n * V n) ω + (q (n + 1) * β n) ω - (q (n + 1) * ζ n) ω := by
    intro n
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hqm (n + 1) n le_rfl)
      (hVi (n + 1)) 1 (hqb (n + 1)), hrec n] with ω h1 h2
    rw [h1]
    exact inv_prod_range_succ_mul_le (ha0 · ω) n h2
  have hVi' : ∀ n, Integrable (q n * V n) P := fun n ↦
    (hVi n).bdd_mul ((hqm n n (by omega)).mono (ℱ.le n)).aestronglyMeasurable (hqb n)
  filter_upwards [ae_summable_and_tendsto_robbinsSiegmund_zero_of_summable
    (fun n ↦ (hqm n n (by omega)).mul (hV n)) (fun n ↦ (hqm (n + 1) n le_rfl).mul (hβ n))
    (fun n ↦ (hqm (n + 1) n le_rfl).mul (hζ n)) (fun n ω ↦ mul_nonneg (hq0 n ω) (hV0 n ω))
    (fun n ω ↦ mul_nonneg (hq0 _ ω) (hβ0 n ω)) (fun n ω ↦ mul_nonneg (hq0 _ ω) (hζ0 n ω)) hVi'
    hrec'] with ω h haω hβω
  obtain ⟨hz, l, hl⟩ := h (hβω.of_nonneg_of_le (fun n ↦ mul_nonneg (hq0 _ ω) (hβ0 n ω))
    fun n ↦ mul_le_of_le_one_left (hβ0 n ω) (hq1 _ ω))
  obtain ⟨p, hp⟩ : ∃ p, Tendsto (fun n ↦ ∏ i ∈ range n, (1 + a i ω)) atTop (𝓝 p) :=
    ⟨_, (Real.multipliable_one_add_of_summable haω).tendsto_prod_tprod_nat⟩
  refine ⟨(hz.mul_left (Real.exp (∑' i, a i ω))).of_nonneg_of_le (hζ0 · ω) fun n ↦
    le_exp_tsum_mul_inv_prod_range_one_add (ha0 · ω) haω _ (hζ0 n ω), p * l,
    (hp.mul hl).congr fun n ↦ ?_⟩
  have := (prod_range_one_add_pos (ha0 · ω) n).ne'
  simp only [Pi.mul_apply, hq]
  field_simp

end Random

end TauCeti

namespace MeasureTheory.StronglyAdapted

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀}
  {V β ζ : ℕ → Ω → ℝ}

/-! ### The Robbins–Siegmund theorem -/

section Random

variable {a : ℕ → Ω → ℝ}

/-- **The Robbins–Siegmund theorem: convergence.** Let `V`, `a`, `β`, `ζ` be nonnegative
adapted processes with `V n` integrable, such that
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n` almost everywhere, for every `n`. Then for
almost every `ω` with `∑ₙ a n ω < ∞` and `∑ₙ β n ω < ∞`, `V n ω` converges to a real limit. -/
theorem ae_tendsto_of_robbinsSiegmund [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (ha : StronglyAdapted ℱ a) (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (ha0 : ∀ n ω, 0 ≤ a n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω)
    (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n ω) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (a · ω) → Summable (β · ω) → ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  filter_upwards [TauCeti.ae_summable_and_tendsto_of_robbinsSiegmund hV ha hβ hζ hV0 ha0 hβ0 hζ0 hVi
    hrec] with ω h haω hβω
  exact (h haω hβω).2

/-- **The Robbins–Siegmund theorem: summability.** Under the hypotheses of
`MeasureTheory.StronglyAdapted.ae_tendsto_of_robbinsSiegmund`, for almost every `ω` with
`∑ₙ a n ω < ∞` and `∑ₙ β n ω < ∞`, also `∑ₙ ζ n ω < ∞`. -/
theorem ae_summable_of_robbinsSiegmund [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (ha : StronglyAdapted ℱ a) (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (ha0 : ∀ n ω, 0 ≤ a n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω)
    (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n ω) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (a · ω) → Summable (β · ω) → Summable (ζ · ω) := by
  filter_upwards [TauCeti.ae_summable_and_tendsto_of_robbinsSiegmund hV ha hβ hζ hV0 ha0 hβ0 hζ0 hVi
    hrec] with ω h haω hβω
  exact (h haω hβω).1

end Random

/-! ### The integrable form, almost everywhere -/

section Integrable

variable {a : ℕ → ℝ}

/-- **The Robbins–Siegmund theorem, integrable form: convergence.** Under the hypotheses of
`TauCeti.robbinsSiegmund_integrable`, on a finite measure space and with `V`, `β`, `ζ` adapted,
`V n` converges to a real limit almost everywhere. -/
theorem ae_tendsto_of_robbinsSiegmund_integrable [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P) (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a)
    (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  filter_upwards [ae_summable_of_summable_integral (fun n ↦ .of_forall (hβ0 n)) hβi hβs,
    ae_tendsto_of_robbinsSiegmund (a := fun n _ ↦ a n) hV (fun _ ↦ stronglyMeasurable_const) hβ
      hζ hV0 (fun n _ ↦ ha0 n) hβ0 hζ0 hVi hrec] with ω hβω h
  exact h ha hβω

end Integrable

/-! ### Deterministic summable coefficients -/

/-- **The Robbins–Siegmund theorem with deterministic coefficients.** Let `V`, `ζ` be nonnegative
adapted processes with `V n` integrable, and `a`, `β` nonnegative summable sequences, such that
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n` almost everywhere, for every `n`. Then for almost
every `ω`, `∑ₙ ζ n ω < ∞` and `V n ω` converges to a real limit. -/
theorem ae_summable_and_tendsto_of_robbinsSiegmund_of_summable [IsFiniteMeasure P]
    {a β : ℕ → ℝ} (hV : StronglyAdapted ℱ V) (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) (hβ0 : ∀ n, 0 ≤ β n) (hβ : Summable β)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (ζ · ω) ∧ ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  filter_upwards [TauCeti.ae_summable_and_tendsto_of_robbinsSiegmund (a := fun n _ ↦ a n)
    (β := fun n _ ↦ β n) hV (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    hζ hV0 (fun n _ ↦ ha0 n) (fun n _ ↦ hβ0 n) hζ0 hVi hrec] with ω h
  exact h ha hβ

end MeasureTheory.StronglyAdapted
