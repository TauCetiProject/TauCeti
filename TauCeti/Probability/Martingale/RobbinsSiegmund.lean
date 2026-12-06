/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# The Robbins–Siegmund theorem with a deterministic factor

Let `V`, `β`, `ζ : ℕ → Ω → ℝ` be nonnegative processes adapted to a filtration `ℱ` on a finite
measure space, with `V n` and `β n` integrable, and let `a : ℕ → ℝ` be a nonnegative summable
deterministic sequence. Suppose that `V` is an *almost supermartingale* in the sense of Robbins
and Siegmund:
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n` almost everywhere, for every `n`.
If the expectations of the perturbations `β n` are summable, then

* `∑ₙ β n ω < ∞` for almost every `ω`, the expectations `E[V n]` are bounded and
  `∑ₙ E[ζ n] < ∞` (`TauCeti.robbinsSiegmund_integrable`);
* `V n ω` converges to a real limit for almost every `ω`
  (`TauCeti.ae_tendsto_of_robbinsSiegmund_integrable`);
* `∑ₙ ζ n ω < ∞` for almost every `ω` (`TauCeti.ae_summable_of_robbinsSiegmund_integrable`).

This is the form of the theorem used for stochastic approximation with deterministic step sizes:
for stochastic gradient descent `V n` is a distance or an optimality gap of the `n`-th iterate,
`β n` a variance term and `ζ n` the decrease that the method guarantees.

## Implementation notes

The proof first treats `a = 0`. Then `V n - ∑_{i<n} (β i - ζ i)` is a supermartingale, and since
`V n + ∑_{i<n} ζ i ≥ 0` its `L¹` norm is at most `E[V 0] + 2 ∑ᵢ E[β i]`, so it converges almost
everywhere by Doob's convergence theorem. On the almost sure event where `∑ β` converges, so does
`V n + ∑_{i<n} ζ i`; its two nonnegative parts then converge separately. The general case reduces
to `a = 0` by dividing `V n` by `∏_{i<n} (1 + a i)`, and `β n`, `ζ n` by `∏_{i≤n} (1 + a i)`;
these products are at least `1` and at most `exp (∑ᵢ a i)`, and converge.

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

/-! ### Two facts about real sequences -/

/-- If `x n ≥ 0`, `z i ≥ 0` and `x n + ∑_{i<n} z i` converges, then `z` is summable and `x`
converges. -/
private lemma summable_and_tendsto_of_tendsto_add_sum {x z : ℕ → ℝ} {L : ℝ}
    (hx : ∀ n, 0 ≤ x n) (hz : ∀ n, 0 ≤ z n)
    (h : Tendsto (fun n ↦ x n + ∑ i ∈ range n, z i) atTop (𝓝 L)) :
    Summable z ∧ ∃ l, Tendsto x atTop (𝓝 l) := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hzs : Summable z := summable_of_sum_range_le hz fun n ↦
    (le_add_of_nonneg_left (hx n)).trans (hC ⟨n, rfl⟩)
  exact ⟨hzs, _, by simpa using h.sub hzs.hasSum.tendsto_sum_nat⟩

/-- For a nonnegative summable `a`, the partial products `∏_{i<n} (1 + a i)` lie in
`[1, exp (∑' i, a i)]` and converge. -/
private lemma prod_range_one_add_bounds {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) :
    (∀ n, 1 ≤ ∏ i ∈ range n, (1 + a i)) ∧
      (∀ n, ∏ i ∈ range n, (1 + a i) ≤ Real.exp (∑' i, a i)) ∧
      ∃ p, Tendsto (fun n ↦ ∏ i ∈ range n, (1 + a i)) atTop (𝓝 p) := by
  refine ⟨fun n ↦ one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (ha0 i), fun n ↦ ?_,
    _, (Real.multipliable_one_add_of_summable ha).tendsto_prod_tprod_nat⟩
  exact (Real.prod_one_add_le_exp_sum _ ha0).trans
    (Real.exp_le_exp.2 (ha.sum_le_tsum _ fun i _ ↦ ha0 i))

/-! ### The case `a = 0` -/

section Zero

/-- In the recursion with `a = 0`, each decrease term `ζ n` is integrable, being squeezed between
`0` and `V n + β n`. -/
private lemma integrable_of_robbinsSiegmund_zero (hζ : StronglyAdapted ℱ ζ)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ V n ω + β n ω - ζ n ω) (n : ℕ) :
    Integrable (ζ n) P := by
  refine ((hVi n).add (hβi n)).mono' ((hζ n).mono (ℱ.le n)).aestronglyMeasurable ?_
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
private lemma integral_add_sum_le_robbinsSiegmund_zero [IsFiniteMeasure P]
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
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hsup.integrable n).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hsup.integrable n)]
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
  have hq : 0 < ∏ i ∈ range n, (1 + a i) := prod_pos fun i _ ↦ by linarith [ha0 i]
  have ha : 0 < 1 + a n := by linarith [ha0 n]
  filter_upwards [condExp_smul (m := ℱ n) (μ := P) (∏ i ∈ range (n + 1), (1 + a i))⁻¹
    (V (n + 1)), hrec n] with ω h1 h2
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul, prod_range_succ]
  calc _ ≤ ((∏ i ∈ range n, (1 + a i)) * (1 + a n))⁻¹ * ((1 + a n) * V n ω + β n ω - ζ n ω) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (mul_pos hq ha).le)
    _ = _ := by field_simp

/-- The case `a = 0` applied to `V n / ∏_{i<n} (1 + a i)`, `β n / ∏_{i≤n} (1 + a i)` and
`ζ n / ∏_{i≤n} (1 + a i)`. -/
private lemma robbinsSiegmund_rescaled [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (ha0 : ∀ n, 0 ≤ a n) (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    (∀ n, ∫ ω, (∏ i ∈ range n, (1 + a i))⁻¹ * V n ω ∂P +
        ∑ i ∈ range n, ∫ ω, (∏ j ∈ range (i + 1), (1 + a j))⁻¹ * ζ i ω ∂P ≤
        ∫ ω, V 0 ω ∂P + ∑' i, ∫ ω, β i ω ∂P) ∧
      ∀ᵐ ω ∂P, Summable (β · ω) →
        Summable (fun n ↦ (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * ζ n ω) ∧
          ∃ l, Tendsto (fun n ↦ (∏ i ∈ range n, (1 + a i))⁻¹ * V n ω) atTop (𝓝 l) := by
  set q : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (1 + a i) with hq
  have hq1 : ∀ n, (q n)⁻¹ ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (ha0 i))
  have hq0 : ∀ n, 0 ≤ (q n)⁻¹ := fun n ↦ inv_nonneg.2 (prod_nonneg fun i _ ↦ by linarith [ha0 i])
  have hβ0' : ∀ n ω, 0 ≤ ((q (n + 1))⁻¹ • β n) ω := fun n ω ↦ mul_nonneg (hq0 _) (hβ0 n ω)
  have hβle : ∀ n ω, ((q (n + 1))⁻¹ • β n) ω ≤ β n ω := fun n ω ↦
    mul_le_of_le_one_left (hβ0 n ω) (hq1 _)
  have hV0' : ∀ n ω, 0 ≤ ((q n)⁻¹ • V n) ω := fun n ω ↦ mul_nonneg (hq0 _) (hV0 n ω)
  have hζ0' : ∀ n ω, 0 ≤ ((q (n + 1))⁻¹ • ζ n) ω := fun n ω ↦ mul_nonneg (hq0 _) (hζ0 n ω)
  have hVi' : ∀ n, Integrable ((q n)⁻¹ • V n) P := fun n ↦ (hVi n).smul _
  have hβi' : ∀ n, Integrable ((q (n + 1))⁻¹ • β n) P := fun n ↦ (hβi n).smul _
  have hrec' := condExp_smul_le_of_robbinsSiegmund ha0 hrec
  have hζi' := integrable_of_robbinsSiegmund_zero (fun n ↦ (hζ n).const_smul _) hV0' hζ0'
    hVi' hβi' hrec'
  have hβint : ∀ n, ∫ ω, ((q (n + 1))⁻¹ • β n) ω ∂P ≤ ∫ ω, β n ω ∂P := fun n ↦
    integral_mono (hβi' n) (hβi n) (hβle n)
  have hβs' : Summable fun n ↦ ∫ ω, ((q (n + 1))⁻¹ • β n) ω ∂P :=
    hβs.of_nonneg_of_le (fun n ↦ integral_nonneg (hβ0' n)) hβint
  refine ⟨fun n ↦ ?_, ?_⟩
  · have h := integral_add_sum_le_robbinsSiegmund_zero hVi' hβi' hζi' hrec' n
    have h2 : ∑ i ∈ range n, ∫ ω, ((q (i + 1))⁻¹ • β i) ω ∂P ≤ ∑' i, ∫ ω, β i ω ∂P :=
      (sum_le_sum fun i _ ↦ hβint i).trans
        (hβs.sum_le_tsum _ fun i _ ↦ integral_nonneg (hβ0 i))
    simp only [Pi.smul_apply, smul_eq_mul, hq, range_zero, prod_empty, inv_one, one_mul] at h h2
    linarith
  · filter_upwards [ae_summable_and_tendsto_robbinsSiegmund_zero (fun n ↦ (hV n).const_smul _)
      (fun n ↦ (hβ n).const_smul _) (fun n ↦ (hζ n).const_smul _) hV0' hβ0' hζ0' hVi' hβi' hζi'
      hβs' hrec'] with ω h hβω
    exact h (hβω.of_nonneg_of_le (hβ0' · ω) (hβle · ω))

/-- **The Robbins–Siegmund theorem, integrable form.** Let `V`, `β`, `ζ` be nonnegative adapted
processes with `V n` and `β n` integrable, and `a` a nonnegative summable sequence, such that
`E[V (n + 1) | ℱ n] ≤ (1 + a n) V n + β n - ζ n` almost everywhere. If `∑ₙ E[β n] < ∞`, then
`∑ₙ β n < ∞` almost everywhere, the expectations `E[V n]` are bounded, and
`∑ₙ E[ζ n] < ∞`. -/
theorem robbinsSiegmund_integrable [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a) (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    (∀ᵐ ω ∂P, Summable (β · ω)) ∧ BddAbove (Set.range fun n ↦ ∫ ω, V n ω ∂P) ∧
      Summable fun n ↦ ∫ ω, ζ n ω ∂P := by
  obtain ⟨h1, hle, -⟩ := prod_range_one_add_bounds ha0 ha
  have hq : ∀ n, 0 < ∏ i ∈ range n, (1 + a i) := fun n ↦ zero_lt_one.trans_le (h1 n)
  have hζ0' : ∀ n, 0 ≤ ∫ ω, (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * ζ n ω ∂P := fun n ↦
    integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.2 (hq _).le) (hζ0 n ω)
  have hV0' : ∀ n, 0 ≤ ∫ ω, (∏ i ∈ range n, (1 + a i))⁻¹ * V n ω ∂P := fun n ↦
    integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.2 (hq _).le) (hV0 n ω)
  have hB := (robbinsSiegmund_rescaled hV hβ hζ hV0 hβ0 hζ0 hVi hβi ha0 hβs hrec).1
  set B := ∫ ω, V 0 ω ∂P + ∑' i, ∫ ω, β i ω ∂P
  have hB0 : 0 ≤ B := (hV0' 0).trans (by simpa using hB 0)
  refine ⟨?_, ⟨Real.exp (∑' i, a i) * B, ?_⟩, ?_⟩
  · have hβn : ∑' n, eLpNorm (β n) 1 P ≠ ∞ := by
      have h : ∀ n, eLpNorm (β n) 1 P = ENNReal.ofReal (∫ ω, β n ω ∂P) := fun n ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm (hβi n).1,
          ← ofReal_integral_norm_eq_lintegral_eNorm (hβi n)]
        simp_rw [Real.norm_of_nonneg (hβ0 n _)]
      simp_rw [h, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hβ0 n)) hβs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hβn] with ω h
    exact h.of_norm
  · rintro _ ⟨n, rfl⟩
    have h : (∏ i ∈ range n, (1 + a i))⁻¹ * ∫ ω, V n ω ∂P ≤ B := by
      rw [← integral_const_mul]
      linarith [hB n, sum_nonneg fun i (_ : i ∈ range n) ↦ hζ0' i]
    exact ((inv_mul_le_iff₀ (hq n)).1 h).trans (mul_le_mul_of_nonneg_right (hle n) hB0)
  · have hz : Summable fun n ↦ ∫ ω, (∏ i ∈ range (n + 1), (1 + a i))⁻¹ * ζ n ω ∂P :=
      summable_of_sum_range_le (c := B) hζ0' fun n ↦ by linarith [hB n, hV0' n]
    refine (hz.mul_left (Real.exp (∑' i, a i))).of_nonneg_of_le
      (fun n ↦ integral_nonneg (hζ0 n)) fun n ↦ ?_
    have h := hζ0' n
    rw [integral_const_mul] at h ⊢
    exact ((inv_mul_le_iff₀ (hq _)).1 le_rfl).trans (mul_le_mul_of_nonneg_right (hle _) h)

/-- **The Robbins–Siegmund theorem, integrable form: convergence.** Under the hypotheses of
`TauCeti.robbinsSiegmund_integrable`, `V n` converges to a real limit almost everywhere. -/
theorem ae_tendsto_of_robbinsSiegmund_integrable [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P) (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a)
    (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, ∃ l, Tendsto (V · ω) atTop (𝓝 l) := by
  obtain ⟨h1, -, p, hp⟩ := prod_range_one_add_bounds ha0 ha
  filter_upwards [(robbinsSiegmund_integrable hV hβ hζ hV0 hβ0 hζ0 hVi hβi ha0 ha hβs hrec).1,
    (robbinsSiegmund_rescaled hV hβ hζ hV0 hβ0 hζ0 hVi hβi ha0 hβs hrec).2] with ω hβω h
  obtain ⟨l, hl⟩ := (h hβω).2
  refine ⟨p * l, (hp.mul hl).congr fun n ↦ ?_⟩
  have hq : ∏ i ∈ range n, (1 + a i) ≠ 0 := (zero_lt_one.trans_le (h1 n)).ne'
  field_simp

/-- **The Robbins–Siegmund theorem, integrable form: summability.** Under the hypotheses of
`TauCeti.robbinsSiegmund_integrable`, `∑ₙ ζ n < ∞` almost everywhere. -/
theorem ae_summable_of_robbinsSiegmund_integrable [IsFiniteMeasure P] (hV : StronglyAdapted ℱ V)
    (hβ : StronglyAdapted ℱ β) (hζ : StronglyAdapted ℱ ζ) (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hβ0 : ∀ n ω, 0 ≤ β n ω) (hζ0 : ∀ n ω, 0 ≤ ζ n ω) (hVi : ∀ n, Integrable (V n) P)
    (hβi : ∀ n, Integrable (β n) P) (ha0 : ∀ n, 0 ≤ a n) (ha : Summable a)
    (hβs : Summable fun n ↦ ∫ ω, β n ω ∂P)
    (hrec : ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + a n) * V n ω + β n ω - ζ n ω) :
    ∀ᵐ ω ∂P, Summable (ζ · ω) := by
  obtain ⟨h1, hle, -⟩ := prod_range_one_add_bounds ha0 ha
  filter_upwards [(robbinsSiegmund_integrable hV hβ hζ hV0 hβ0 hζ0 hVi hβi ha0 ha hβs hrec).1,
    (robbinsSiegmund_rescaled hV hβ hζ hV0 hβ0 hζ0 hVi hβi ha0 hβs hrec).2] with ω hβω h
  refine ((h hβω).1.mul_left (Real.exp (∑' i, a i))).of_nonneg_of_le (hζ0 · ω) fun n ↦ ?_
  have hq := zero_lt_one.trans_le (h1 (n + 1))
  exact ((inv_mul_le_iff₀ hq).1 le_rfl).trans
    (mul_le_mul_of_nonneg_right (hle _) (mul_nonneg (inv_nonneg.2 hq.le) (hζ0 n ω)))

end Factor

end TauCeti
