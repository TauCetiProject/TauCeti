/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Function.HardySpace.Space
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Singular integrals on the atomic Hardy space `H¹_q(X)`

This file proves the Coifman–Weiss (1977) boundedness of singular integral operators from the
atomic Hardy space `H¹_q(X)` into `L¹(μ; F)`, on a pseudometric measure space `(X, d, μ)`
with `[OpensMeasurableSpace X]`, for functions valued in real Banach spaces `E` and `F`
(covering both complex-valued operators and Hilbert-space-valued kernels).

The argument separates into two clean steps:

1. **Extension from atoms via weak type `(1, 1)`**
   (`TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`): if a linear operator `T` from
   `L¹(μ; E)` into `F`-valued functions satisfies a weak-type `(1, 1)` inequality and is
   uniformly bounded from `(1, q)`-atoms into `L¹(μ; F)` with constant `C_at`, then
   `‖T f‖₁ ≤ C_at * ‖f‖_{H¹_q}` for every `f ∈ H¹_q(X)`. For any atomic decomposition
   `f = ∑ λ_j a_j`, the partial sums converge to `f` in `L¹`, so their images converge to
   `T f` in measure by the weak-type bound, while `∑ λ_j T a_j` converges absolutely in
   `L¹(μ; F)`; uniqueness of limits in measure identifies the two limits almost everywhere.
2. **Uniform `L¹` bound on atoms for Calderón–Zygmund operators**
   (`TauCeti.eLpNorm_one_le_of_isHardyAtom_of_hormander`): on a σ-finite space with a doubling
   measure `IsDoubling μ D` (`1 ≤ D`), let `T : Lp E 2 μ →L[ℝ] Lp F 2 μ` be a bounded linear
   operator whose off-support kernel `K : X → X → E →L[ℝ] F` satisfies the Hörmander integral
   condition with constant `H`. Then for every `2 ≤ q` and every `(1, q)`-atom `a`,
   `‖T a‖₁ ≤ D^(1/2) * ‖T‖ + H`. On `2B` this follows from Cauchy–Schwarz, doubling, and the
   `L²` bound; off `2B` it follows from the cancellation `∫ a = 0` and Tonelli's theorem; for
   a constant atom when `μ(univ) < ∞`, it follows directly from Cauchy–Schwarz and `1 ≤ D`.

Combining the two steps gives the full Coifman–Weiss `H¹_q(X) → L¹(μ; F)` theorem
(`TauCeti.eLpNorm_one_le_of_calderonZygmund`) for arbitrary Banach-space (in particular,
Hilbert-space) targets `F`.

## Main declarations

* `TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`: abstract `H¹_q → L¹` bound from
  weak-type `(1, 1)` and a uniform `L¹` bound on `(1, q)`-atoms.
* `TauCeti.eLpNorm_one_le_of_isHardyAtom_of_hormander`: uniform `L¹` bound on `(1, q)`-atoms
  (`2 ≤ q`) for an `L²`-bounded operator with a Hörmander kernel on a doubling space.
* `TauCeti.eLpNorm_one_le_of_calderonZygmund`: full `H¹_q(X) → L¹(μ; F)` bound for a
  Calderón–Zygmund operator with values in any Banach space `F`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section WeakTypeExtension

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} {q : ℝ≥0∞}

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_sum_range {u : ℕ → X → E} (hu : ∀ n, Integrable (u n) μ) (N : ℕ) :
    Integrable (fun x ↦ ∑ n ∈ Finset.range N, u n x) μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    exact (ih.add (hu N)).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_range_succ])

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [CompleteSpace E] [CompleteSpace F] in
/-- Helper: a linear operator on `L¹` commutes a.e. with finite sums of integrable functions. -/
private theorem apply_finset_sum_ae {T : (X → E) → (X → F)}
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    {u : ℕ → X → E} (hu : ∀ n, Integrable (u n) μ) (N : ℕ) :
    T (fun x ↦ ∑ n ∈ Finset.range N, u n x) =ᵐ[μ] fun x ↦ ∑ n ∈ Finset.range N, T (u n) x := by
  induction N with
  | zero =>
    have h0 : T 0 =ᵐ[μ] 0 := by
      have h := hsmul 0 (0 : X → E) (integrable_zero _ _ _)
      simpa using h
    exact h0
  | succ N ih =>
    have hsum_int : Integrable (fun x ↦ ∑ n ∈ Finset.range N, u n x) μ :=
      integrable_sum_range hu N
    have hstep : T (fun x ↦ ∑ n ∈ Finset.range (N + 1), u n x) =ᵐ[μ]
        T (fun x ↦ ∑ n ∈ Finset.range N, u n x) + T (u N) := by
      have heq : (fun x ↦ ∑ n ∈ Finset.range (N + 1), u n x) =
          (fun x ↦ ∑ n ∈ Finset.range N, u n x) + u N := by
        ext x; simp [Finset.sum_range_succ]
      rw [heq]
      exact hadd _ _ hsum_int (hu N)
    filter_upwards [hstep, ih] with x h1 h2
    rw [Finset.sum_range_succ, h1, Pi.add_apply, h2]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedSpace ℝ F] [CompleteSpace F] in
/-- A weak-type `(1, 1)` operator maps a.e.-zero functions to a.e.-zero functions. -/
private theorem ae_eq_zero_of_weakType_zero {T : (X → E) → (X → F)} {C₁ : ℝ≥0∞}
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞, 0 < t → t ≠ ∞ →
      t * μ {x | t ≤ ‖T f x‖ₑ} ≤ C₁ * eLpNorm f 1 μ)
    {f : X → E} (hfae : f =ᵐ[μ] 0) : T f =ᵐ[μ] 0 := by
  have hint : Integrable f μ := (integrable_zero _ _ _).congr hfae.symm
  have hsub : ∀ n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖T f x‖ₑ} = 0 := by
    intro n
    have ht_pos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
    have ht_ne : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
    have hw := hweak f hint _ ht_pos ht_ne
    rw [eLpNorm_congr_ae hfae, eLpNorm_zero, mul_zero] at hw
    have h0 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖T f x‖ₑ} = 0 :=
      le_antisymm hw bot_le
    exact (mul_eq_zero.1 h0).resolve_left ht_pos.ne'
  have hunion : μ (⋃ n : ℕ, {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖T f x‖ₑ}) = 0 :=
    measure_iUnion_null hsub
  have hcompl : ∀ᵐ x ∂μ, x ∉ ⋃ n : ℕ, {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖T f x‖ₑ} := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hunion
  filter_upwards [hcompl] with x hx
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
  apply hx
  refine mem_iUnion.2 ⟨n, ?_⟩
  rw [mem_ofPred_eq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have hinv : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
  rw [hinv]
  exact ENNReal.ofReal_le_ofReal hn.le

/-- Partial sums of an atomic decomposition converge to `f` in `L¹` seminorm. -/
private theorem tendsto_eLpNorm_partial_sum_sub (hq : 1 ≤ q) {f : X → E} (d : AtomicDecomp f q μ) :
    Tendsto (fun N ↦ eLpNorm ((fun x ↦ ∑ n ∈ Finset.range N, (d.coeff n : ℝ) • d.atom n x) - f)
      1 μ) atTop (𝓝 0) := by
  have h1 := (d.hasSum_toL1 hq).tendsto_sum_nat
  have hsub : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, (d.integrable_term hq n).toL1 _) -
      (d.integrable hq).toL1 f) atTop (𝓝 0) := by
    simpa [sub_self] using h1.sub (tendsto_const_nhds (x := (d.integrable hq).toL1 f))
  have h2 : Tendsto (fun N ↦ ‖(∑ n ∈ Finset.range N, (d.integrable_term hq n).toL1 _) -
      (d.integrable hq).toL1 f‖ₑ) atTop (𝓝 0) := by
    have hcomp := (continuous_eNorm.tendsto (0 : Lp E 1 μ)).comp hsub
    rwa [eNorm_zero] at hcomp
  refine h2.congr fun N ↦ ?_
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.range N)
    (fun n ↦ (d.integrable_term hq n).toL1 _)
  have hterm_ae : ∀ n, ⇑((d.integrable_term hq n).toL1 _) =ᵐ[μ]
      fun x ↦ (d.coeff n : ℝ) • d.atom n x := fun n ↦ (d.integrable_term hq n).coeFn_toL1
  filter_upwards [Lp.coeFn_sub (∑ n ∈ Finset.range N, (d.integrable_term hq n).toL1 _)
    ((d.integrable hq).toL1 f), hsum_ae, ae_all_iff.2 hterm_ae,
    (d.integrable hq).coeFn_toL1] with x hsub hsum hterms hfeq
  rw [hsub, Pi.sub_apply, hsum, hfeq, Pi.sub_apply]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ hterms n

omit [CompleteSpace F] in
/-- Partial sums of an atomic decomposition converge in measure under a weak-type `(1, 1)`
operator. -/
private theorem tendstoInMeasure_partial_sum_of_weakType
    {T : (X → E) → (X → F)} {C₁ : ℝ≥0∞} (hq : 1 ≤ q) (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞, 0 < t → t ≠ ∞ →
      t * μ {x | t ≤ ‖T f x‖ₑ} ≤ C₁ * eLpNorm f 1 μ)
    {f : X → E} (d : AtomicDecomp f q μ) :
    TendstoInMeasure μ
      (fun N ↦ T (fun x ↦ ∑ n ∈ Finset.range N, (d.coeff n : ℝ) • d.atom n x)) atTop (T f) := by
  let u : ℕ → X → E := fun n x ↦ (d.coeff n : ℝ) • d.atom n x
  let s : ℕ → X → E := fun N x ↦ ∑ n ∈ Finset.range N, u n x
  have hu_int : ∀ n, Integrable (u n) μ := d.integrable_term hq
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hε_top
  have hL1_diff : Tendsto (fun N ↦ eLpNorm (s N - f) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_partial_sum_sub hq d
  have hbound : ∀ N, μ {x | ε ≤ ‖T (s N) x - T f x‖ₑ} ≤
      (ε⁻¹ * C₁) * eLpNorm (s N - f) 1 μ := by
    intro N
    have hsN_int : Integrable (s N) μ := integrable_sum_range hu_int N
    have hsub_ae : T (s N - f) =ᵐ[μ] T (s N) - T f := by
      have hneg : T (-f) =ᵐ[μ] -T f := by
        have h := hsmul (-1 : ℝ) f (d.integrable hq)
        simpa using h
      have heq : s N - f = s N + (-f) := sub_eq_add_neg _ _
      rw [heq]
      filter_upwards [hadd (s N) (-f) hsN_int (d.integrable hq).neg, hneg] with x h1 h2
      simp [h1, h2, sub_eq_add_neg]
    have hmeas_eq : μ {x | ε ≤ ‖T (s N) x - T f x‖ₑ} = μ {x | ε ≤ ‖T (s N - f) x‖ₑ} := by
      refine measure_congr ?_
      filter_upwards [hsub_ae] with x hx
      exact ⟨fun h ↦ by rwa [← Pi.sub_apply, ← hx] at h,
        fun h ↦ by rwa [hx, Pi.sub_apply] at h⟩
    rw [hmeas_eq]
    have hw := hweak (s N - f) (hsN_int.sub (d.integrable hq)) ε hε hε_top
    calc μ {x | ε ≤ ‖T (s N - f) x‖ₑ}
        = ε⁻¹ * (ε * μ {x | ε ≤ ‖T (s N - f) x‖ₑ}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε.ne' hε_top, one_mul]
      _ ≤ ε⁻¹ * (C₁ * eLpNorm (s N - f) 1 μ) := by gcongr
      _ = (ε⁻¹ * C₁) * eLpNorm (s N - f) 1 μ := by rw [mul_assoc]
  have hconst_ne : ε⁻¹ * C₁ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε.ne') hC₁
  have hmul : Tendsto (fun N ↦ (ε⁻¹ * C₁) * eLpNorm (s N - f) 1 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL1_diff (Or.inr hconst_ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le) hbound

omit [CompleteSpace E] [CompleteSpace F] in
/-- Termwise `L¹` bound on `T ((d.coeff n : ℝ) • d.atom n)`. -/
private theorem eLpNorm_apply_term_le {T : (X → E) → (X → F)} {C_at : ℝ≥0∞} (hq : 1 ≤ q)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → E} (d : AtomicDecomp f q μ) (n : ℕ) :
    eLpNorm (T (fun x ↦ (d.coeff n : ℝ) • d.atom n x)) 1 μ ≤ C_at * (d.coeff n : ℝ≥0∞) := by
  have hsm : T (fun x ↦ (d.coeff n : ℝ) • d.atom n x) =ᵐ[μ] (d.coeff n : ℝ) • T (d.atom n) := by
    by_cases hn : d.coeff n = 0
    · have hu0 : (fun x ↦ (d.coeff n : ℝ) • d.atom n x) = (0 : ℝ) • (0 : X → E) := by
        rw [zero_smul]; ext x; simp [hn]
      have h0 : T (fun x ↦ (d.coeff n : ℝ) • d.atom n x) =ᵐ[μ] 0 := by
        rw [hu0]; simpa using hsmul 0 (0 : X → E) (integrable_zero _ _ _)
      filter_upwards [h0] with x hx
      rw [hx, Pi.smul_apply, hn, NNReal.coe_zero, zero_smul]; rfl
    · exact hsmul (d.coeff n : ℝ) (d.atom n) ((d.isAtom n hn).integrable hq)
  rw [eLpNorm_congr_ae hsm, eLpNorm_const_smul]
  by_cases hn : d.coeff n = 0
  · simp [hn]
  · have hc : ‖(d.coeff n : ℝ)‖ₑ = (d.coeff n : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hc, mul_comm]
    gcongr; exact hatom (d.atom n) (d.isAtom n hn)

/-- Per-decomposition `L¹` bound for a weak-type `(1, 1)` operator bounded on atoms. -/
private theorem eLpNorm_one_le_of_atomicDecomp_of_weakType
    {T : (X → E) → (X → F)} {C₁ C_at : ℝ≥0∞} (hq : 1 ≤ q) (hC₁ : C₁ ≠ ∞) (hCat : C_at ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞, 0 < t → t ≠ ∞ →
      t * μ {x | t ≤ ‖T f x‖ₑ} ≤ C₁ * eLpNorm f 1 μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → E} (d : AtomicDecomp f q μ) :
    eLpNorm (T f) 1 μ ≤ C_at * ∑' n, (d.coeff n : ℝ≥0∞) := by
  let u : ℕ → X → E := fun n x ↦ (d.coeff n : ℝ) • d.atom n x
  have hu_int : ∀ n, Integrable (u n) μ := d.integrable_term hq
  have hTu_bound : ∀ n, eLpNorm (T (u n)) 1 μ ≤ C_at * (d.coeff n : ℝ≥0∞) :=
    eLpNorm_apply_term_le hq hsmul hatom d
  have hTu_int : ∀ n, Integrable (T (u n)) μ := fun n ↦ by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_pos zero_lt_one]
    exact (hTu_bound n).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCat) ENNReal.coe_lt_top)
  -- Sum `v n = (T (u n)).toL1` in `L¹(μ; F)` and identify its limit with `T f` in measure.
  let v : ℕ → Lp F 1 μ := fun n ↦ (hTu_int n).toL1 _
  have hv_norm : ∀ n, ‖v n‖ₑ ≤ C_at * (d.coeff n : ℝ≥0∞) := fun n ↦ by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hTu_int n).coeFn_toL1]
    exact hTu_bound n
  have hv_tsum_ne_top : ∑' n, ‖v n‖ₑ ≠ ∞ := by
    have hle : ∑' n, ‖v n‖ₑ ≤ C_at * ∑' n, (d.coeff n : ℝ≥0∞) := by
      rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hv_norm
    refine (hle.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCat) ?_)).ne
    rw [← ENNReal.coe_tsum d.summable_coeff]
    exact ENNReal.coe_lt_top
  have hv_summ : Summable v := Summable.of_eNorm hv_tsum_ne_top
  let g : Lp F 1 μ := ∑' n, v n
  have hTs_eq : ∀ N, T (fun x ↦ ∑ n ∈ Finset.range N, u n x) =ᵐ[μ]
      ⇑(∑ n ∈ Finset.range N, v n) := by
    intro N
    have h1 := apply_finset_sum_ae hadd hsmul hu_int N
    have h2 := Lp.coeFn_fun_finsetSum (Finset.range N) v
    have h3 : ∀ n, ⇑(v n) =ᵐ[μ] T (u n) := fun n ↦ (hTu_int n).coeFn_toL1
    filter_upwards [h1, h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
    rw [hx1, hx2]
    exact Finset.sum_congr rfl fun n _ ↦ (hx3 n).symm
  have htim_g : TendstoInMeasure μ (fun N ↦ T (fun x ↦ ∑ n ∈ Finset.range N, u n x))
      atTop (⇑g) := by
    have hLp := tendstoInMeasure_of_tendsto_Lp hv_summ.hasSum.tendsto_sum_nat
    rw [tendstoInMeasure_iff_eNorm] at hLp ⊢
    intro ε hε hε_top
    refine (hLp ε hε hε_top).congr fun N ↦ ?_
    refine measure_congr ?_
    filter_upwards [hTs_eq N] with x hx
    exact ⟨fun h ↦ by rwa [hx], fun h ↦ by rwa [← hx]⟩
  have htim_Tf := tendstoInMeasure_partial_sum_of_weakType hq hC₁ hadd hsmul hweak d
  have hTf_eq_g : T f =ᵐ[μ] ⇑g := tendstoInMeasure_ae_unique htim_Tf htim_g
  rw [eLpNorm_congr_ae hTf_eq_g, ← Lp.eNorm_def]
  have hg_le : ‖g‖ₑ ≤ ∑' n, ‖v n‖ₑ := by
    have htend : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, v n‖ₑ) atTop (𝓝 ‖g‖ₑ) :=
      (continuous_eNorm.tendsto g).comp hv_summ.hasSum.tendsto_sum_nat
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    exact (eNorm_sum_le (Finset.range N) v).trans (sum_le_tsum (Finset.range N))
  calc ‖g‖ₑ ≤ ∑' n, ‖v n‖ₑ := hg_le
    _ ≤ ∑' n, (C_at * (d.coeff n : ℝ≥0∞)) := tsum_le_tsum hv_norm
    _ = C_at * ∑' n, (d.coeff n : ℝ≥0∞) := ENNReal.tsum_mul_left

/-- **Extension from atoms via weak type `(1, 1)`**.

Let `T : (X → E) → (X → F)` be a linear operator on `L¹(μ; E)` (up to a.e. equality) that
satisfies a weak-type `(1, 1)` bound with finite constant `C₁`, and maps every `(1, q)`-atom
to `L¹(μ; F)` with norm at most `C_at`. Then for every `f` with finite atomic norm
`eAtomicNorm f q μ ≠ ∞`, `eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ`. -/
theorem eLpNorm_one_le_mul_eAtomicNorm_of_weakType
    {T : (X → E) → (X → F)} {C₁ C_at : ℝ≥0∞} (hq : 1 ≤ q) (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞, 0 < t → t ≠ ∞ →
      t * μ {x | t ≤ ‖T f x‖ₑ} ≤ C₁ * eLpNorm f 1 μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → E} (hf : eAtomicNorm f q μ ≠ ∞) :
    eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ := by
  by_cases hCat : C_at = ∞
  · subst hCat
    by_cases hf0 : eAtomicNorm f q μ = 0
    · have hTf0 := ae_eq_zero_of_weakType_zero hweak ((eAtomicNorm_eq_zero_iff hq).1 hf0)
      rw [eLpNorm_congr_ae hTf0, eLpNorm_zero]
      exact bot_le
    · rw [ENNReal.top_mul hf0]
      exact le_top
  obtain ⟨d₀, _⟩ := exists_atomicDecomp_lt hf.lt_top
  have hmain := fun d : AtomicDecomp f q μ ↦
    eLpNorm_one_le_of_atomicDecomp_of_weakType hq hC₁ hCat hadd hsmul hweak hatom d
  by_cases hCat0 : C_at = 0
  · subst hCat0
    have h0 := hmain d₀
    simpa using h0
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat)]
    refine le_eAtomicNorm fun d ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat), mul_comm]
    exact hmain d

end WeakTypeExtension

section CalderonZygmund

variable {X E F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} {D : ℝ≥0} {q : ℝ≥0∞}

omit [OpensMeasurableSpace X] [CompleteSpace E] [CompleteSpace F] in
/-- Near-field `L¹` bound on `2B` for an `L²`-bounded operator acting on a ball
`(1, 2)`-atom. -/
private theorem setLIntegral_two_ball_le_of_isDoubling
    (hD : IsDoubling μ D) (T : Lp E 2 μ →L[ℝ] Lp F 2 μ)
    {x₀ : X} {r : ℝ} (hμB : μ (ball x₀ r) < ∞) {a : X → E} (ha2 : MemLp a 2 μ)
    (hnorm2 : eLpNorm a 2 μ ≤ μ (ball x₀ r) ^ (1 / (2 : ℝ≥0∞).toReal - 1)) :
    ∫⁻ x in ball x₀ (2 * r), ‖(T (ha2.toLp a)) x‖ₑ ∂μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ := by
  set B := ball x₀ r
  set B2 := ball x₀ (2 * r)
  have hTa_meas : AEStronglyMeasurable (T (ha2.toLp a)) μ := Lp.aestronglyMeasurable _
  by_cases hμB0 : μ B = 0
  · have hμB2 : μ B2 = 0 := by
      have h := hD.measure_ball_two_mul_le x₀ r
      rw [hμB0, mul_zero] at h
      exact le_antisymm h bot_le
    rw [Measure.restrict_eq_zero.2 hμB2, lintegral_zero_measure]
    exact bot_le
  have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (hTa_meas.restrict (s := B2))
  rw [eLpNorm_one_eq_lintegral_eNorm hTa_meas.restrict, Measure.restrict_apply_univ] at hcs
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at hcs
  have hTa2 : eLpNorm (T (ha2.toLp a)) 2 (μ.restrict B2) ≤ ‖T‖ₑ * eLpNorm a 2 μ := by
    calc eLpNorm (T (ha2.toLp a)) 2 (μ.restrict B2)
        ≤ eLpNorm (T (ha2.toLp a)) 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ‖T (ha2.toLp a)‖ₑ := (Lp.eNorm_def _).symm
      _ ≤ ‖T‖ₑ * ‖ha2.toLp a‖ₑ := ContinuousLinearMap.le_opENorm T _
      _ = ‖T‖ₑ * eLpNorm a 2 μ := by rw [Lp.eNorm_def, eLpNorm_congr_ae ha2.coeFn_toLp]
  have ha2_bound : eLpNorm a 2 μ ≤ (μ B) ^ (-(1 / 2 : ℝ)) := by
    have h2 : (1 / (2 : ℝ≥0∞).toReal - 1) = -(1 / 2 : ℝ) := by norm_num
    rwa [h2] at hnorm2
  have hB2_le : (μ B2) ^ (1 / 2 : ℝ) ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * (μ B) ^ (1 / 2 : ℝ) := by
    calc (μ B2) ^ (1 / 2 : ℝ)
        ≤ ((D : ℝ≥0∞) * μ B) ^ (1 / 2 : ℝ) := by
          gcongr; exact hD.measure_ball_two_mul_le x₀ r
      _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * (μ B) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  calc ∫⁻ x in B2, ‖(T (ha2.toLp a)) x‖ₑ ∂μ
      ≤ eLpNorm (T (ha2.toLp a)) 2 (μ.restrict B2) * (μ B2) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (‖T‖ₑ * (μ B) ^ (-(1 / 2 : ℝ))) *
          ((D : ℝ≥0∞) ^ (1 / 2 : ℝ) * (μ B) ^ (1 / 2 : ℝ)) := by
        gcongr; exact hTa2.trans (by gcongr)
    _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ *
          ((μ B) ^ (-(1 / 2 : ℝ)) * (μ B) ^ (1 / 2 : ℝ)) := by ring
    _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ := by
        rw [← ENNReal.rpow_add _ _ hμB0 hμB.ne, neg_add_cancel, ENNReal.rpow_zero, mul_one]

/-- Far-field `L¹` bound off `2B` via cancellation `∫_B a = 0`, Hörmander's condition, and
Tonelli's theorem. -/
private theorem setLIntegral_compl_two_ball_le_of_hormander [SigmaFinite μ]
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) (K : X → X → E →L[ℝ] F) {H : ℝ≥0∞}
    {x₀ : X} {r : ℝ} (hμB : μ (ball x₀ r) < ∞)
    {a : X → E} (ha2 : MemLp a 2 μ) (ha_int : Integrable a μ)
    (ha1 : eLpNorm a 1 μ ≤ 1)
    (hsupp : ∀ᵐ y ∂μ, y ∉ ball x₀ r → a y = 0) (hmean : ∫ y, a y ∂μ = 0)
    (hK_meas : AEMeasurable (Function.uncurry fun x y ↦ ‖K x y - K x x₀‖ₑ)
      ((μ.restrict (ball x₀ (2 * r))ᶜ).prod (μ.restrict (ball x₀ r))))
    (hrep : ∀ᵐ x ∂(μ.restrict (ball x₀ (2 * r))ᶜ),
      (T (ha2.toLp a)) x = ∫ y in ball x₀ r, K x y (a y) ∂μ ∧
      IntegrableOn (fun y ↦ K x y (a y)) (ball x₀ r) μ)
    (hhorm : ∀ y ∈ ball x₀ r, ∫⁻ x in (ball x₀ (2 * r))ᶜ, ‖K x y - K x x₀‖ₑ ∂μ ≤ H) :
    ∫⁻ x in (ball x₀ (2 * r))ᶜ, ‖(T (ha2.toLp a)) x‖ₑ ∂μ ≤ H := by
  set B := ball x₀ r
  set B2 := ball x₀ (2 * r)
  have hmeanB : ∫ y in B, a y ∂μ = 0 := by
    have hind : B.indicator a =ᵐ[μ] a := by
      filter_upwards [hsupp] with y hy
      by_cases hys : y ∈ B
      · simp [hys]
      · simp [hys, hy hys]
    rw [← integral_indicator measurableSet_ball, integral_congr_ae hind, hmean]
  have hpt : ∀ᵐ x ∂(μ.restrict B2ᶜ),
      ‖(T (ha2.toLp a)) x‖ₑ ≤ ∫⁻ y in B, ‖K x y - K x x₀‖ₑ * ‖a y‖ₑ ∂μ := by
    filter_upwards [hrep] with x ⟨hx_rep, hx_int⟩
    have hzero : ∫ y in B, K x x₀ (a y) ∂μ = 0 := by
      rw [ContinuousLinearMap.integral_comp_comm (K x x₀) ha_int.integrableOn, hmeanB, map_zero]
    have hsub : (T (ha2.toLp a)) x = ∫ y in B, (K x y - K x x₀) (a y) ∂μ := by
      rw [hx_rep, ← sub_zero (∫ y in B, K x y (a y) ∂μ), ← hzero,
        ← integral_sub hx_int ((K x x₀).integrable_comp ha_int.integrableOn)]
      rfl
    rw [hsub]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    exact lintegral_mono fun y ↦ ContinuousLinearMap.le_opENorm (K x y - K x x₀) (a y)
  have hprod_meas : AEMeasurable (Function.uncurry fun x y ↦ ‖K x y - K x x₀‖ₑ * ‖a y‖ₑ)
      ((μ.restrict B2ᶜ).prod (μ.restrict B)) :=
    hK_meas.mul ha_int.aestronglyMeasurable.restrict.eNorm.comp_snd
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hμB⟩
  calc ∫⁻ x in B2ᶜ, ‖(T (ha2.toLp a)) x‖ₑ ∂μ
      ≤ ∫⁻ x in B2ᶜ, ∫⁻ y in B, ‖K x y - K x x₀‖ₑ * ‖a y‖ₑ ∂μ ∂μ := lintegral_mono_ae hpt
    _ = ∫⁻ y in B, ∫⁻ x in B2ᶜ, ‖K x y - K x x₀‖ₑ * ‖a y‖ₑ ∂μ ∂μ :=
        lintegral_lintegral_swap hprod_meas
    _ = ∫⁻ y in B, (∫⁻ x in B2ᶜ, ‖K x y - K x x₀‖ₑ ∂μ) * ‖a y‖ₑ ∂μ := by
        congr 1; ext y; exact lintegral_mul_const' _ _ eNorm_ne_top
    _ ≤ ∫⁻ y in B, H * ‖a y‖ₑ ∂μ := by
        refine setLIntegral_mono_ae' measurableSet_ball ?_
        exact ae_of_all _ fun y hy ↦ by gcongr; exact hhorm y hy
    _ = H * ∫⁻ y in B, ‖a y‖ₑ ∂μ :=
        lintegral_const_mul'' H ha_int.aestronglyMeasurable.restrict.eNorm
    _ ≤ H * ∫⁻ y, ‖a y‖ₑ ∂μ := by gcongr; exact Measure.restrict_le_self
    _ = H * eLpNorm a 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm ha_int.aestronglyMeasurable]
    _ ≤ H * 1 := by gcongr
    _ = H := mul_one H

/-- **Uniform `L¹` bound on `(1, q)`-atoms (`2 ≤ q`) for a Calderón–Zygmund operator**.

Let `μ` be a σ-finite doubling measure with constant `D ≥ 1`, `T : Lp E 2 μ →L[ℝ] Lp F 2 μ`
a bounded linear operator, and `K : X → X → E →L[ℝ] F` an off-support kernel satisfying the
Hörmander integral condition with constant `H`. Then for every `2 ≤ q` and every
`(1, q)`-atom `a`,
`eLpNorm (T a) 1 μ ≤ D^(1/2) * ‖T‖ₑ + H`.

Notice `F` is an arbitrary real Banach space, so this covers both scalar operators (`F = ℝ, ℂ`)
and Hilbert-space-valued kernels (`F = 𝓗`). -/
theorem eLpNorm_one_le_of_isHardyAtom_of_hormander [SigmaFinite μ]
    (hD : IsDoubling μ D) (hD1 : 1 ≤ D) (hq : 2 ≤ q)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) (K : X → X → E →L[ℝ] F) {H : ℝ≥0∞}
    (hK_meas : ∀ x₀ : X, ∀ r : ℝ,
      AEMeasurable (Function.uncurry fun x y ↦ ‖K x y - K x x₀‖ₑ)
        ((μ.restrict (ball x₀ (2 * r))ᶜ).prod (μ.restrict (ball x₀ r))))
    (hrep : ∀ (x₀ : X) (r : ℝ), 0 < r → μ (ball x₀ r) < ∞ →
      ∀ (a : X → E) (ha2 : MemLp a 2 μ), (∀ᵐ y ∂μ, y ∉ ball x₀ r → a y = 0) →
        (∀ᵐ x ∂(μ.restrict (ball x₀ (2 * r))ᶜ),
          (T (ha2.toLp a)) x = ∫ y in ball x₀ r, K x y (a y) ∂μ ∧
          IntegrableOn (fun y ↦ K x y (a y)) (ball x₀ r) μ))
    (hhorm : ∀ (x₀ : X) (r : ℝ), 0 < r → ∀ y ∈ ball x₀ r,
      ∫⁻ x in (ball x₀ (2 * r))ᶜ, ‖K x y - K x x₀‖ₑ ∂μ ≤ H)
    {a : X → E} (ha : IsHardyAtom a q μ) :
    eLpNorm (T ((ha.mono_exponent hq |>.memLp (by positivity)).toLp a)) 1 μ ≤
      (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ + H := by
  have ha2_atom : IsHardyAtom a 2 μ := ha.mono_exponent hq
  have ha2 : MemLp a 2 μ := ha2_atom.memLp (by positivity)
  have h1q : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq
  rcases ha2_atom with @⟨x₀, r, hr, hμB, _, hsupp, hnorm2, hmean⟩ | @⟨c₀, hμ_fin, hae, hnorm_c⟩
  · -- Case 1: Ball atom on `B = ball x₀ r`. Split the `L¹` norm into `2B` and `(2B)ᶜ`.
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← lintegral_add_compl _ (measurableSet_ball (x := x₀) (ε := 2 * r))]
    exact add_le_add
      (setLIntegral_two_ball_le_of_isDoubling hD T hμB ha2 hnorm2)
      (setLIntegral_compl_two_ball_le_of_hormander T K hμB ha2 (ha.integrable h1q)
        (ha.eLpNorm_one_le_one h1q) hsupp hmean (hK_meas x₀ r)
        (hrep x₀ r hr hμB a ha2 hsupp) (hhorm x₀ r hr))
  · -- Case 2: Constant atom `a =ᵐ[μ] c₀` when `μ univ < ∞`.
    by_cases hμ0 : μ univ = 0
    · have hzero : ∀ g : X → ℝ≥0∞, ∫⁻ x, g x ∂μ = 0 := fun g ↦ by
        have hμz : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
        rw [hμz, lintegral_zero_measure]
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), hzero]
      exact bot_le
    have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) (Lp.aestronglyMeasurable (T (ha2.toLp a)))
    have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
    rw [hexp] at hcs
    have ha2_eq : eLpNorm a 2 μ = ‖c₀‖ₑ * (μ univ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae hae, eLpNorm_const' (c := c₀) (by norm_num) (by norm_num)]
      norm_num
    have hTa2 : eLpNorm (T (ha2.toLp a)) 2 μ ≤ ‖T‖ₑ * (‖c₀‖ₑ * (μ univ) ^ (1 / 2 : ℝ)) := by
      rw [← Lp.eNorm_def, ← ha2_eq]
      calc ‖T (ha2.toLp a)‖ₑ ≤ ‖T‖ₑ * ‖ha2.toLp a‖ₑ := ContinuousLinearMap.le_opENorm T _
        _ = ‖T‖ₑ * eLpNorm a 2 μ := by rw [Lp.eNorm_def, eLpNorm_congr_ae ha2.coeFn_toLp]
    have hD_ge : (1 : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by simp
        _ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by gcongr; exact_mod_cast hD1
    calc eLpNorm (T (ha2.toLp a)) 1 μ
        ≤ eLpNorm (T (ha2.toLp a)) 2 μ * (μ univ) ^ (1 / 2 : ℝ) := hcs
      _ ≤ (‖T‖ₑ * (‖c₀‖ₑ * (μ univ) ^ (1 / 2 : ℝ))) * (μ univ) ^ (1 / 2 : ℝ) := by gcongr
      _ = ‖T‖ₑ * (‖c₀‖ₑ * ((μ univ) ^ (1 / 2 : ℝ) * (μ univ) ^ (1 / 2 : ℝ))) := by ring
      _ = ‖T‖ₑ * (‖c₀‖ₑ * μ univ) := by
          rw [← ENNReal.rpow_add _ _ hμ0 hμ_fin.ne]
          norm_num
      _ ≤ ‖T‖ₑ * 1 := by gcongr
      _ = 1 * ‖T‖ₑ := by rw [mul_one, one_mul]
      _ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ := by gcongr
      _ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ + H := le_self_add

/-- **Coifman–Weiss theorem: Calderón–Zygmund operators map `H¹_q(X)` to `L¹(μ; F)`**
(for `2 ≤ q`, including `H¹(X) = H¹_∞(X)`, and for any real Banach space `F`, including `ℂ`
and any separable Hilbert space `𝓗`). -/
theorem eLpNorm_one_le_of_calderonZygmund [SigmaFinite μ]
    (hD : IsDoubling μ D) (hD1 : 1 ≤ D) (hq : 2 ≤ q)
    (T : Lp E 2 μ →L[ℝ] Lp F 2 μ) (T_ext : (X → E) → (X → F))
    (K : X → X → E →L[ℝ] F) {C₁ H : ℝ≥0∞} (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T_ext (f + g) =ᵐ[μ] T_ext f + T_ext g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T_ext (c • f) =ᵐ[μ] c • T_ext f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞, 0 < t → t ≠ ∞ →
      t * μ {x | t ≤ ‖T_ext f x‖ₑ} ≤ C₁ * eLpNorm f 1 μ)
    (hagree : ∀ (f : X → E) (hf2 : MemLp f 2 μ), Integrable f μ →
      T_ext f =ᵐ[μ] T (hf2.toLp f))
    (hK_meas : ∀ x₀ : X, ∀ r : ℝ,
      AEMeasurable (Function.uncurry fun x y ↦ ‖K x y - K x x₀‖ₑ)
        ((μ.restrict (ball x₀ (2 * r))ᶜ).prod (μ.restrict (ball x₀ r))))
    (hrep : ∀ (x₀ : X) (r : ℝ), 0 < r → μ (ball x₀ r) < ∞ →
      ∀ (a : X → E) (ha2 : MemLp a 2 μ), (∀ᵐ y ∂μ, y ∉ ball x₀ r → a y = 0) →
        (∀ᵐ x ∂(μ.restrict (ball x₀ (2 * r))ᶜ),
          (T (ha2.toLp a)) x = ∫ y in ball x₀ r, K x y (a y) ∂μ ∧
          IntegrableOn (fun y ↦ K x y (a y)) (ball x₀ r) μ))
    (hhorm : ∀ (x₀ : X) (r : ℝ), 0 < r → ∀ y ∈ ball x₀ r,
      ∫⁻ x in (ball x₀ (2 * r))ᶜ, ‖K x y - K x x₀‖ₑ ∂μ ≤ H)
    {f : X → E} (hf : eAtomicNorm f q μ ≠ ∞) :
    eLpNorm (T_ext f) 1 μ ≤ ((D : ℝ≥0∞) ^ (1 / 2 : ℝ) * ‖T‖ₑ + H) * eAtomicNorm f q μ := by
  have h1q : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq
  refine eLpNorm_one_le_mul_eAtomicNorm_of_weakType h1q hC₁ hadd hsmul hweak ?_ hf
  intro a ha
  have ha2 : MemLp a 2 μ := (ha.mono_exponent hq).memLp (by positivity)
  rw [eLpNorm_congr_ae (hagree a ha2 (ha.integrable h1q))]
  exact eLpNorm_one_le_of_isHardyAtom_of_hormander hD hD1 hq T K hK_meas hrep hhorm ha

end CalderonZygmund

end TauCeti
