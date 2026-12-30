/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev series of Lipschitz functions

A Lipschitz function `f` on `[-1, 1]` with values in a finite-dimensional real normed space has
absolutely summable Chebyshev coefficients `a_k`, so that its Chebyshev series converges to `f` on
`[-1, 1]` and the Chebyshev projections `f_n` converge to `f` uniformly there.

For the summability, `g θ = f (cos θ)` is Lipschitz and `2π`-periodic, and its derivative, which
exists almost everywhere, is bounded. By Parseval's identity for `g'` the Fourier coefficients of
`g`, which are `a_k / 2` for `k ≥ 1`, satisfy `∑ k² |a_k|² < ∞`, so Cauchy–Schwarz
with the sequence `1 / k` gives absolute summability.

## Main results

* `LipschitzOnWith.summable_norm_chebyshevCoeff`: the Chebyshev coefficients of a Lipschitz
  function are absolutely summable.
* `LipschitzOnWith.hasSum_chebyshevCoeff`: absolute, pointwise and uniform convergence of the
  Chebyshev series of a Lipschitz function.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 3.1.
-/

public section

open Filter MeasureTheory Polynomial Real Set
open scoped NNReal Topology

namespace TauCeti

/-- The scalar case of `LipschitzOnWith.summable_norm_chebyshevCoeff`, by Parseval's identity for
the derivative of `θ ↦ f (cos θ)`. -/
private theorem summable_norm_chebyshevCoeff_real {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-1) 1)) : Summable fun k ↦ ‖chebyshevCoeff f k‖ := by
  let g (θ : ℝ) : ℂ := f (Real.cos θ)
  have hg : LipschitzWith L g := by
    simpa only [one_mul, mul_one, lipschitzOnWith_univ, Function.comp_def, g] using
      (Complex.isometry_ofReal.lipschitzWith.comp_lipschitzOnWith hf).comp
        (Real.lipschitzWith_cos.lipschitzOnWith (s := univ)) (fun θ _ ↦ Real.cos_mem_Icc θ)
  have hint := (hf.continuousOn.comp_continuous Real.continuous_cos Real.cos_mem_Icc)
    |>.intervalIntegrable (μ := volume) 0 π
  -- The Fourier coefficients of `g` at positive frequencies are half the Chebyshev coefficients.
  have hc {k : ℕ} (hk : k ≠ 0) :
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos g k‖ = 2⁻¹ * ‖chebyshevCoeff f k‖ := by
    have hmap := Complex.ofRealCLM.map_chebyshevCoeff hint k
    simp only [Complex.ofRealCLM_apply] at hmap
    unfold g
    rw [(IntervalIntegrable.fourierCoeffOn_comp_cos_eq_half_chebyshevCoeff
      (g := fun x ↦ (f x : ℂ)) (hg.continuous.intervalIntegrable _ _) hk).1,
      ← hmap, norm_smul, Complex.norm_real]
    norm_num
  -- Parseval's identity for the bounded derivative of `g`.
  have hP := hasSum_sq_frequency_mul_sq_fourierCoeffOn Real.two_pi_pos
    (hg.lipschitzOnWith.absolutelyContinuousOnInterval)
    (hg.ae_differentiableAt_real.mono fun t ht _ ↦ ht.hasDerivAt) (by simp [g])
    (.of_bound (measurable_deriv g).aestronglyMeasurable L
      (.of_forall fun t ↦ norm_deriv_le_of_lipschitz hg))
  have hs := hP.summable.comp_injective Nat.cast_injective
  have hsq : Summable fun k : ℕ ↦
      ((k : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos g k‖) ^ 2 := by
    refine hs.congr fun k ↦ ?_
    rw [Function.comp_apply, sub_zero, Int.cast_natCast, mul_div_cancel_left₀ _ (by positivity),
      mul_pow]
  have hinv : Summable fun k : ℕ ↦ (1 / (k : ℝ)) ^ 2 := by
    simp_rw [one_div_pow]
    exact Real.summable_one_div_nat_pow.2 one_lt_two
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).2
    ((summable_mul_of_summable_sq hsq hinv).mul_left 2)).congr fun k ↦ ?_
  rw [hc k.succ_ne_zero]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- **The Chebyshev coefficients of a Lipschitz function are absolutely summable**, for functions
on `[-1, 1]` with values in a finite-dimensional real normed space. -/
theorem _root_.LipschitzOnWith.summable_norm_chebyshevCoeff [FiniteDimensional ℝ E] {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-1) 1)) : Summable fun k ↦ ‖chebyshevCoeff f k‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hint : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π :=
    (hf.continuousOn.comp_continuous Real.continuous_cos Real.cos_mem_Icc).intervalIntegrable _ _
  -- Reduce to the coordinates of `f` in a basis.
  let e := (Module.finBasis ℝ E).equivFunL
  rw [summable_norm_iff, ← e.summable, Pi.summable]
  intro i
  let φ : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (φ := fun _ ↦ ℝ) i).comp (e : E →L[ℝ] _)
  exact (summable_norm_chebyshevCoeff_real (φ.lipschitzWith.comp_lipschitzOnWith hf)).of_norm.congr
    fun k ↦ (φ.map_chebyshevCoeff hint k).symm

/-- **Convergence of the Chebyshev series of a Lipschitz function.** Let `f` be Lipschitz on
`[-1, 1]` with values in a finite-dimensional real normed space. Its Chebyshev coefficients `a_k`
are absolutely summable, `∑ a_k T_k(x) = f x` for every `x ∈ [-1, 1]`, and the Chebyshev
projections converge to `f` uniformly on `[-1, 1]`. -/
theorem _root_.LipschitzOnWith.hasSum_chebyshevCoeff [FiniteDimensional ℝ E] {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-1) 1)) :
    Summable (fun k ↦ ‖chebyshevCoeff f k‖) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        HasSum (fun k : ℕ ↦ (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k) (f x)) ∧
      TendstoUniformlyOn (chebyshevProj f) f atTop (Icc (-1) 1) :=
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs := hf.summable_norm_chebyshevCoeff
  ⟨hs, fun _ hx ↦ hf.continuousOn.hasSum_chebyshevCoeff_of_summable hs.of_norm hx,
    hf.continuousOn.tendstoUniformlyOn_chebyshevProj_of_summable hs.of_norm⟩

end TauCeti
