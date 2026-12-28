/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Normed.Module.FiniteDimension.MatrixEntries

/-!
# Integrability of `log⁺ ‖A‖` from the matrix entries

Let `μ` be a finite measure and let `A` be an almost everywhere strongly measurable function with
values in the operators on a finite-dimensional real normed space with a basis `b`. If the
logarithm of each entry of the matrix of `A(x)` in `b` is integrable, then `log⁺ ‖A‖` is integrable
(`MeasureTheory.AEStronglyMeasurable.integrable_posLog_norm_of_integrable_log_repr`). It is
dominated by a constant plus `∑_{k,l} |log A(x)_{kl}|`, because the operator norm is at most a
constant multiple of the sum of the absolute values of the entries. The entries may have any sign.
-/

public section

open Module

namespace MeasureTheory.AEStronglyMeasurable

/-- Each entry of a finite real matrix, of any sign, has norm at most
`exp (∑_{k,l} |log a_{kl}|)`. -/
private theorem norm_le_exp_sum_abs_log {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℝ)
    (k : ι) (l : κ) : ‖a k l‖ ≤ Real.exp (∑ k, ∑ l, |Real.log (a k l)|) := by
  rw [Real.norm_eq_abs]
  refine (Real.le_exp_log _).trans ?_
  rw [Real.log_abs]
  exact Real.exp_le_exp.2 <| (le_abs_self _).trans <|
    (Finset.single_le_sum (f := fun l ↦ |Real.log (a k l)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun k ↦ ∑ l, |Real.log (a k l)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

/-- **Integrability of `log⁺ ‖A‖` from the entries.** Let `μ` be a finite measure and let `A` be
almost everywhere strongly measurable. If, in a basis `b`, the logarithm of each entry of the
matrix of `A(x)` is integrable, then `log⁺ ‖A‖` is integrable. The entries may have any sign. -/
theorem integrable_posLog_norm_of_integrable_log_repr {Ω E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (b : Basis ι ℝ E)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    Integrable (fun x ↦ Real.posLog ‖A x‖) μ := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  obtain ⟨K, hK, hnorm⟩ := b.exists_opNorm_le_mul_sum_norm_repr b
  set c := K * (Fintype.card ι * Fintype.card ι)
  have hsum : Integrable (fun x ↦ ∑ k, ∑ l, |Real.log (b.repr (A x (b l)) k)|) μ :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hlog k l).abs
  refine Integrable.mono' ((integrable_const (Real.posLog c)).add hsum)
    (Real.continuous_posLog.comp_aestronglyMeasurable hA.norm) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  set S := ∑ k, ∑ l, |Real.log (b.repr (A x (b l)) k)|
  -- Every entry is at most `exp S`, so `‖A x‖ ≤ c * exp S`.
  have hle : ‖A x‖ ≤ c * Real.exp S := by
    refine (hnorm (A x)).trans ?_
    calc K * ∑ i, ∑ k, ‖b.repr (A x (b i)) k‖ ≤ K * ∑ _i : ι, ∑ _k : ι, Real.exp S := by
          gcongr with i _ k
          exact norm_le_exp_sum_abs_log (fun k l ↦ b.repr (A x (b l)) k) k i
      _ = c * Real.exp S := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
          ring
  have hS : Real.posLog (Real.exp S) = S := by
    have h1 : 1 ≤ |Real.exp S| := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp <|
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Real.posLog_eq_log h1, Real.log_exp]
  calc Real.posLog ‖A x‖ ≤ Real.posLog (c * Real.exp S) :=
        Real.posLog_le_posLog (by linarith [norm_nonneg (A x)]) hle
    _ ≤ Real.posLog c + Real.posLog (Real.exp S) := Real.posLog_mul
    _ = _ := by rw [hS, Pi.add_apply]

end MeasureTheory.AEStronglyMeasurable
