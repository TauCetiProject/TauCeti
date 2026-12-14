/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.Uniqueness
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Extending periodic Fourier multipliers

An operator-valued symbol on the integers defines a bounded map on Bochner `Lᵖ` of the
circle exactly when its action on vector-valued trigonometric polynomials has a uniform
bound. For `1 ≤ p < ∞`, the extension is unique and keeps the same bound. Its Fourier
coefficients are obtained by applying the symbol to the input coefficients.

The circle has arbitrary positive period and Haar probability measure. The Banach fibres
need not be reflexive. The construction uses `Finsupp.lsum` for finite Fourier synthesis
and `LinearMap.extendOfNorm` for extension from its dense range.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public noncomputable section

open MeasureTheory AddCircle
open scoped ENNReal NNReal

namespace LinearMap

variable {T : ℝ} [Fact (0 < T)] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A periodic multiplier specified by its Fourier coefficients acts on a single mode by
applying its symbol to the amplitude. -/
theorem apply_fourierModeLp_of_fourierCoeff
    (A : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp F p (haarAddCircle (T := T)))
    {m : ℤ → E →L[ℂ] F}
    (hA : ∀ f n, AddCircle.fourierCoeff (A f) n = m n (AddCircle.fourierCoeff f n))
    (n : ℤ) (x : E) :
    A (TauCeti.fourierModeLp p n x) = TauCeti.fourierModeLp p n (m n x) := by
  apply Lp.ext
  refine ((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun k ↦ ?_
  rw [hA, TauCeti.fourierCoeff_fourierModeLp, TauCeti.fourierCoeff_fourierModeLp]
  split_ifs with h <;> simp_all

end LinearMap

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Finite polynomial tests for a periodic multiplier have the same constant whether
written with function seminorms or with norms of finite Fourier synthesis in `Lp`. -/
theorem periodicMultiplier_polynomial_bound_iff (m : ℤ → E →L[ℂ] F) (C : ℝ≥0) :
    (∀ (s : Finset ℤ) (c : ℤ → E),
      ‖∑ n ∈ s, fourierModeLp (T := T) p n (m n (c n))‖ ≤
        C * ‖∑ n ∈ s, fourierModeLp (T := T) p n (c n)‖) ↔
    ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • m n (c n)) p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
          p haarAddCircle := by
  apply forall_congr'
  intro s
  apply forall_congr'
  intro c
  have hin : (∑ n ∈ s, fourierModeLp (T := T) p n (c n) :
      Lp E p haarAddCircle) =ᵐ[haarAddCircle]
        fun t ↦ ∑ n ∈ s, AddCircle.fourier n t • c n := by
    filter_upwards [Lp.coeFn_finsetSum s (fun n ↦ fourierModeLp (T := T) p n (c n)),
      ae_all_iff.mpr (fun n ↦ coeFn_fourierModeLp (T := T) (p := p) n (c n))]
      with t ht hm
    simpa only [Finset.sum_apply, hm] using ht
  have hout : (∑ n ∈ s, fourierModeLp (T := T) p n (m n (c n)) :
      Lp F p haarAddCircle) =ᵐ[haarAddCircle]
        fun t ↦ ∑ n ∈ s, AddCircle.fourier n t • m n (c n) := by
    filter_upwards [Lp.coeFn_finsetSum s (fun n ↦ fourierModeLp (T := T) p n (m n (c n))),
      ae_all_iff.mpr (fun n ↦ coeFn_fourierModeLp (T := T) (p := p) n (m n (c n)))]
      with t ht hm
    simpa only [Finset.sum_apply, hm] using ht
  rw [← eLpNorm_congr_ae hin, ← eLpNorm_congr_ae hout, ← Lp.eNorm_def, ← Lp.eNorm_def,
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (norm_nonneg _))).symm

/-- A uniform finite Fourier polynomial bound gives a unique periodic multiplier on all
of Bochner `Lᵖ`, without increasing the constant. The conclusion specifies every Fourier
coefficient, including the constant mode. -/
theorem exists_periodicMultiplier_extension (hp : p ≠ ∞) (m : ℤ → E →L[ℂ] F)
    (C : ℝ≥0)
    (hbound : ∀ (s : Finset ℤ) (c : ℤ → E),
      ‖∑ n ∈ s, fourierModeLp (T := T) p n (m n (c n))‖ ≤
        C * ‖∑ n ∈ s, fourierModeLp (T := T) p n (c n)‖) :
    ∃ A : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp F p (haarAddCircle (T := T)),
      ‖A‖ ≤ C ∧
      (∀ f n, AddCircle.fourierCoeff (A f) n = m n (AddCircle.fourierCoeff f n)) ∧
      ∀ B : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp F p (haarAddCircle (T := T)),
        (∀ f n, AddCircle.fourierCoeff (B f) n = m n (AddCircle.fourierCoeff f n)) → B = A := by
  classical
  let e : (ℤ →₀ E) →ₗ[ℂ] Lp E p (haarAddCircle (T := T)) :=
    Finsupp.lsum ℂ fun n ↦ (fourierModeLp p n).toLinearMap
  let b : (ℤ →₀ E) →ₗ[ℂ] Lp F p (haarAddCircle (T := T)) :=
    Finsupp.lsum ℂ fun n ↦ (fourierModeLp p n).toLinearMap.comp (m n).toLinearMap
  have hd : DenseRange e := by
    have hle : Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
        ∃ (n : ℤ) (x : E), fourierModeLp p n x = f} ≤ LinearMap.range e := by
      apply Submodule.span_le.mpr
      rintro f ⟨n, x, rfl⟩
      exact ⟨Finsupp.single n x, by simp [e, Finsupp.lsum_single]⟩
    exact (dense_span_fourierModeLp hp).mono hle
  have hb (a : ℤ →₀ E) : ‖b a‖ ≤ C * ‖e a‖ := by
    simpa only [e, b, Finsupp.lsum_apply, Finsupp.sum,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using hbound a.support a
  have he (a : ℤ →₀ E) (n : ℤ) : AddCircle.fourierCoeff (e a) n = a n := by
    rw [← fourierCoeffCLM_apply]
    simpa [e, Finsupp.lsum_apply, Finsupp.sum, fourierCoeff_fourierModeLp] using
      (fun ha : a n = 0 ↦ ha.symm)
  have hbcoeff (a : ℤ →₀ E) (n : ℤ) : AddCircle.fourierCoeff (b a) n = m n (a n) := by
    rw [← fourierCoeffCLM_apply]
    simpa [b, Finsupp.lsum_apply, Finsupp.sum, fourierCoeff_fourierModeLp] using
      (fun ha : a n = 0 ↦ by simp [ha])
  let A := b.extendOfNorm e
  have hA (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
      AddCircle.fourierCoeff (A f) n = m n (AddCircle.fourierCoeff f n) := by
    simp only [← fourierCoeffCLM_apply]
    refine hd.induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    simp only [A, LinearMap.extendOfNorm_eq hd ⟨C, hb⟩,
      fourierCoeffCLM_apply, hbcoeff, he]
  refine ⟨A, LinearMap.opNorm_extendOfNorm_le hd C.coe_nonneg hb, hA, ?_⟩
  intro B hB
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact ((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun n ↦ (hB f n).trans (hA f n).symm

end TauCeti

namespace ContinuousLinearMap

variable {T : ℝ} [Fact (0 < T)] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator norm of a periodic multiplier is characterized by its finite polynomial
estimates, with exactly the same constant. -/
theorem norm_le_iff_periodicMultiplier
    (A : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp F p (haarAddCircle (T := T)))
    (hp : p ≠ ∞) {m : ℤ → E →L[ℂ] F}
    (hA : ∀ f n, AddCircle.fourierCoeff (A f) n = m n (AddCircle.fourierCoeff f n))
    (C : ℝ≥0) :
    ‖A‖ ≤ C ↔ ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • m n (c n)) p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
          p haarAddCircle := by
  rw [← TauCeti.periodicMultiplier_polynomial_bound_iff, A.norm_le_iff_fourierModeLp hp C]
  have hmode (n : ℤ) (x : E) :
      A (TauCeti.fourierModeLp p n x) = TauCeti.fourierModeLp p n (m n x) :=
    A.toLinearMap.apply_fourierModeLp_of_fourierCoeff hA n x
  simp only [map_sum, hmode]

end ContinuousLinearMap
