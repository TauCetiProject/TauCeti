/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.Atom
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Extension of weak-type `(1, 1)` operators from atoms to `H¹_q(X)`

This file proves the abstract extension step of Coifman and Weiss (1977)
(`TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`): on a pseudometric measure space
`(X, d, μ)` with `[OpensMeasurableSpace X]` and real Banach spaces `E` and `F`, if a linear
operator `T` on `L¹(μ; E)` is assumed to satisfy a weak-type `(1, 1)` bound and is uniformly
bounded from `(1, q)`-atoms into `L¹(μ; F)` with constant `C_at`, then
`‖T f‖₁ ≤ C_at * ‖f‖_{H¹_q}` for every `f` with finite atomic `(1, q)`-norm.

For any atomic decomposition `f = ∑ λ_j a_j`, the partial sums converge to `f` in `L¹`, so
their images converge to `T f` in measure by the assumed weak-type `(1, 1)` bound, while
`∑ λ_j T a_j` converges absolutely in `L¹(μ; F)`; uniqueness of limits in measure identifies
the two limits almost everywhere.

The Calderón–Zygmund application (verifying the uniform `L¹` bound on atoms from `L²`
boundedness and Hörmander's kernel condition on a doubling space) lives in
`TauCeti.MeasureTheory.Integral.CalderonZygmund.HardySpace`.

## Main declarations

* `TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`: abstract `H¹_q → L¹` bound from an
  assumed weak-type `(1, 1)` inequality and a uniform `L¹` bound on `(1, q)`-atoms.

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

omit [CompleteSpace F] in
/-- Helper: the images `T (∑_{n < N} (d.coeff n : ℝ) • d.atom n)` converge to `T f` in
measure under a weak-type `(1, 1)` bound. -/
private theorem tendstoInMeasure_partial_sum_of_weakType
    {T : (X → E) → (X → F)} {C₁ : ℝ≥0∞} (hq : 1 ≤ q) (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {f : X → E} (d : AtomicDecomp f q μ) :
    TendstoInMeasure μ
      (fun N ↦ T (fun x ↦ ∑ n ∈ Finset.range N, (d.coeff n : ℝ) • d.atom n x)) atTop (T f) := by
  let u : ℕ → X → E := fun n x ↦ (d.coeff n : ℝ) • d.atom n x
  let s : ℕ → X → E := fun N x ↦ ∑ n ∈ Finset.range N, u n x
  have hu_int : ∀ n, Integrable (u n) μ := d.integrable_term hq
  have hs_int : ∀ N, Integrable (s N) μ :=
    fun N ↦ integrable_finsetSum (Finset.range N) fun n _ ↦ hu_int n
  have hf_int : Integrable f μ := d.integrable hq
  have hL1_diff : Tendsto (fun N ↦ ∫⁻ x, ‖(s N - f) x‖ₑ ∂μ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N ↦
        ‖(∑ n ∈ Finset.range N, (hu_int n).toL1 _) - hf_int.toL1 f‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, eNorm_zero] using
        (continuous_eNorm.tendsto (0 : Lp E 1 μ)).comp
          (tendsto_sub_nhds_zero_iff.2 (d.hasSum_toL1 hq).tendsto_sum_nat)
    refine hnorm.congr fun N ↦ ?_
    have hdiff_ae : ⇑((∑ n ∈ Finset.range N, (hu_int n).toL1 _) - hf_int.toL1 f) =ᵐ[μ] s N - f := by
      filter_upwards [Lp.coeFn_sub (∑ n ∈ Finset.range N, (hu_int n).toL1 _) (hf_int.toL1 f),
        Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ (hu_int n).toL1 _),
        ae_all_iff.2 fun n ↦ (hu_int n).coeFn_toL1, hf_int.coeFn_toL1] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h4, Pi.sub_apply]
      exact congrArg (· - f x) (Finset.sum_congr rfl fun n _ ↦ h3 n)
    rw [Lp.eNorm_def, eLpNorm_congr_ae hdiff_ae,
      eLpNorm_one_eq_lintegral_eNorm ((hs_int N).sub hf_int).aestronglyMeasurable]
  rw [tendstoInMeasure_iff_eNorm]; intro ε hε hε_top
  have hε2_pos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hbound : ∀ N, μ {x | ε ≤ ‖T (s N) x - T f x‖ₑ} ≤
      ((ε / 2)⁻¹ * C₁) * ∫⁻ x, ‖(s N - f) x‖ₑ ∂μ := fun N ↦ by
    have hTdiff : T (s N - f) =ᵐ[μ] T (s N) - T f := by
      have hneg : T (-f) =ᵐ[μ] -T f := by simpa [neg_one_smul] using hsmul (-1 : ℝ) f hf_int
      rw [sub_eq_add_neg]
      filter_upwards [hadd (s N) (-f) (hs_int N) hf_int.neg, hneg] with x h1 h2
      rw [h1, Pi.add_apply, h2, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]
    refine (measure_mono_ae (t := {x | ε / 2 < ‖T (s N - f) x‖ₑ}) <| hTdiff.mono fun x hx hle ↦ by
      simp only [Set.mem_ofPred_eq] at hle ⊢
      rw [hx, Pi.sub_apply]; exact (ENNReal.half_lt_self hε.ne' hε_top).trans_le hle).trans ?_
    rw [mul_assoc, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hε2_pos.ne')
        (Or.inl (ENNReal.div_ne_top hε_top (by norm_num))), mul_comm]
    exact hweak (s N - f) ((hs_int N).sub hf_int) (ε / 2)
  have hmul : Tendsto (fun N ↦ ((ε / 2)⁻¹ * C₁) * ∫⁻ x, ‖(s N - f) x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL1_diff
      (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε2_pos.ne') hC₁))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le) hbound

omit [CompleteSpace F] in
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
      rw [hx, Pi.smul_apply, hn, NNReal.coe_zero, zero_smul, Pi.zero_apply]
    · exact hsmul (d.coeff n : ℝ) (d.atom n) ((d.isHardyAtom n hn).integrable hq)
  rw [eLpNorm_congr_ae hsm, eLpNorm_const_smul]
  by_cases hn : d.coeff n = 0
  · simp [hn]
  · have hc : ‖(d.coeff n : ℝ)‖ₑ = (d.coeff n : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hc, mul_comm]
    gcongr; exact hatom (d.atom n) (d.isHardyAtom n hn)

/-- Per-decomposition `L¹` bound for a weak-type `(1, 1)` operator bounded on atoms. -/
private theorem eLpNorm_one_le_of_atomicDecomp_of_weakType
    {T : (X → E) → (X → F)} {C₁ C_at : ℝ≥0∞} (hq : 1 ≤ q) (hC₁ : C₁ ≠ ∞) (hCat : C_at ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → E} (d : AtomicDecomp f q μ) :
    eLpNorm (T f) 1 μ ≤ C_at * ∑' n, (d.coeff n : ℝ≥0∞) := by
  let u : ℕ → X → E := fun n x ↦ (d.coeff n : ℝ) • d.atom n x
  have hTu_bound : ∀ n, eLpNorm (T (u n)) 1 μ ≤ C_at * (d.coeff n : ℝ≥0∞) :=
    eLpNorm_apply_term_le hq hsmul hatom d
  have hTu_int : ∀ n, Integrable (T (u n)) μ := fun n ↦
    memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2 <|
      (hTu_bound n).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCat) ENNReal.coe_lt_top)
  let v : ℕ → Lp F 1 μ := fun n ↦ (hTu_int n).toL1 _
  have hv_norm : ∀ n, ‖v n‖ₑ ≤ C_at * (d.coeff n : ℝ≥0∞) := fun n ↦ by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hTu_int n).coeFn_toL1]; exact hTu_bound n
  have hv_summ : Summable v := Summable.of_eNorm <| by
    refine (((tsum_le_tsum hv_norm).trans_eq ENNReal.tsum_mul_left).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCat) ?_)).ne
    rw [← ENNReal.coe_tsum d.summable_coeff]; exact ENNReal.coe_lt_top
  have hTs_eq : ∀ N, T (fun x ↦ ∑ n ∈ Finset.range N, u n x) =ᵐ[μ]
      ⇑(∑ n ∈ Finset.range N, v n) := fun N ↦ by
    induction N with
    | zero =>
      have h0 : T 0 =ᵐ[μ] 0 := by simpa using hsmul 0 (0 : X → E) (integrable_zero _ _ _)
      exact h0.trans (Lp.coeFn_zero F 1 μ).symm
    | succ N ih =>
      have hstep : T (fun x ↦ ∑ n ∈ Finset.range (N + 1), u n x) =ᵐ[μ]
          T (fun x ↦ ∑ n ∈ Finset.range N, u n x) + T (u N) := by
        rw [show (fun x ↦ ∑ n ∈ Finset.range (N + 1), u n x) =
            (fun x ↦ ∑ n ∈ Finset.range N, u n x) + u N by ext x; simp [Finset.sum_range_succ]]
        exact hadd _ _ (integrable_finsetSum (Finset.range N) fun n _ ↦ d.integrable_term hq n)
          (d.integrable_term hq N)
      filter_upwards [hstep, ih, (hTu_int N).coeFn_toL1,
        Lp.coeFn_add (∑ n ∈ Finset.range N, v n) (v N)] with x h1 h2 h3 h4
      rw [Finset.sum_range_succ, h4, Pi.add_apply, h1, Pi.add_apply, h2, h3]
  have htim_g : TendstoInMeasure μ (fun N ↦ T (fun x ↦ ∑ n ∈ Finset.range N, u n x))
      atTop (⇑(∑' n, v n)) := by
    have hLp := tendstoInMeasure_of_tendsto_Lp hv_summ.hasSum.tendsto_sum_nat
    rw [tendstoInMeasure_iff_eNorm] at hLp ⊢
    intro ε hε hε_top
    refine (hLp ε hε hε_top).congr fun N ↦ measure_congr ?_
    filter_upwards [hTs_eq N] with x hx; exact ⟨fun h ↦ by rwa [hx], fun h ↦ by rwa [← hx]⟩
  have hTf_eq_g : T f =ᵐ[μ] ⇑(∑' n, v n) := tendstoInMeasure_ae_unique
    (tendstoInMeasure_partial_sum_of_weakType hq hC₁ hadd hsmul hweak d) htim_g
  rw [eLpNorm_congr_ae hTf_eq_g, ← Lp.eNorm_def]
  exact ((hv_summ.hasSum.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl).trans
    (tsum_le_tsum hv_norm)).trans_eq ENNReal.tsum_mul_left

/-- **Extension from atoms via weak type `(1, 1)`**.

Let `T : (X → E) → (X → F)` be a linear operator on `L¹(μ; E)` (up to a.e. equality) that is
assumed to satisfy a weak-type `(1, 1)` bound with finite constant `C₁`, and maps every
`(1, q)`-atom to `L¹(μ; F)` with norm at most `C_at`. Then for every `f` with finite atomic
norm `eAtomicNorm f q μ ≠ ∞`, `eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ`. -/
theorem eLpNorm_one_le_mul_eAtomicNorm_of_weakType
    {T : (X → E) → (X → F)} {C₁ C_at : ℝ≥0∞} (hq : 1 ≤ q) (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g)
    (hsmul : ∀ (c : ℝ) f, Integrable f μ → T (c • f) =ᵐ[μ] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * μ {x | t < ‖T f x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 μ ≤ C_at)
    {f : X → E} (hf : eAtomicNorm f q μ ≠ ∞) :
    eLpNorm (T f) 1 μ ≤ C_at * eAtomicNorm f q μ := by
  by_cases hCat : C_at = ∞
  · subst hCat
    by_cases hf0 : eAtomicNorm f q μ = 0
    · have hfae : f =ᵐ[μ] 0 := (eAtomicNorm_eq_zero_iff hq).1 hf0
      have hsub : ∀ n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ‖T f x‖ₑ} = 0 := fun n ↦ by
        have ht_pos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
        have hw := hweak f ((integrable_zero _ _ _).congr hfae.symm) (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        have hzero : ∫⁻ x, ‖f x‖ₑ ∂μ = 0 := by
          have h0e : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun _ ↦ 0 :=
            hfae.mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, eNorm_zero]
          rw [lintegral_congr_ae h0e, lintegral_zero]
        rw [hzero, mul_zero] at hw
        exact (mul_eq_zero.1 (le_antisymm hw bot_le)).resolve_left ht_pos.ne'
      have hTf0 : T f =ᵐ[μ] 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hsub)] with x hx
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
        apply hx
        refine mem_iUnion.2 ⟨n, ?_⟩
        rw [mem_ofPred_eq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        calc (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add
                (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
                Nat.cast_add, Nat.cast_one]
          _ < ENNReal.ofReal ‖T f x‖ := (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.2 hne)).2 hn
      rw [eLpNorm_congr_ae hTf0, eLpNorm_zero]; exact bot_le
    · rw [ENNReal.top_mul hf0]; exact le_top
  obtain ⟨d₀, _⟩ := exists_atomicDecomp_lt hf.lt_top
  have hmain := fun d : AtomicDecomp f q μ ↦
    eLpNorm_one_le_of_atomicDecomp_of_weakType hq hC₁ hCat hadd hsmul hweak hatom d
  by_cases hCat0 : C_at = 0
  · subst hCat0; simpa using hmain d₀
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat)]
    refine le_eAtomicNorm fun d ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat), mul_comm]
    exact hmain d

end WeakTypeExtension

end TauCeti
