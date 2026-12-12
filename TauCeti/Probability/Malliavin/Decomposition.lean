/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos
public import TauCeti.Probability.Malliavin.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# The Wiener–Itô chaos decomposition

For an isonormal Gaussian process `W` on a real inner product space `H`, the Wiener chaoses span
a dense subspace of the space `gaussianL2 W P` of square-integrable functionals of `W`, and every
such functional is the sum in `L²(P)` of its chaos components `Jₙ F`.

The proof follows Nualart. The generating function of the Hermite polynomials gives, pointwise,
`∑ₙ :W(h)ⁿ: / n! = exp (W h - ‖h‖² / 2)`. The terms lie in mutually orthogonal chaoses and have
squared norms `‖h‖^(2n) / n!`, so the series also converges in `L²(P)`; a subsequence of its
partial sums converges almost everywhere, so its sum in `L²(P)` is the class of
`exp (W h - ‖h‖² / 2)`. Hence every exponential `exp (W h)` lies in the closure of the sum of the
chaoses, and the exponentials are total in `gaussianL2 W P`. The expansion then follows from the
orthogonality of the chaoses.

## Main results

* `TauCeti.hasSum_wickPower_div_factorial`: `∑ₙ :W(h)ⁿ: / n! = exp (W h - ‖h‖² / 2)` pointwise,
  for `‖h‖ ≠ 0`.
* `TauCeti.IsIsonormal.ae_hasSum_wickPower_div_factorial`: the same identity almost surely, for
  every `h`.
* `TauCeti.IsIsonormal.hasSum_toL2_wickPower_div_factorial`: the same series converges in `L²(P)`.
* `TauCeti.IsIsonormal.closure_iSup_wienerChaos`: **the Wiener–Itô decomposition**, the chaoses
  span a dense subspace of `gaussianL2 W P`.
* `TauCeti.IsIsonormal.hasSum_chaosProj`: every `F ∈ gaussianL2 W P` is the sum of its chaos
  components, `F = ∑ₙ Jₙ F` in `L²(P)`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, Theorem 1.1.1,
  p. 6 (the decomposition and the expansion), and (1.3), p. 5 (the generating function).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 2.2.4, p. 27.
-/

public section

open MeasureTheory Filter Finset
open scoped RealInnerProductSpace Nat

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Norm

variable {H : Type*} [Norm H]

/-- **The generating function of the Wick powers.** At an index of nonzero norm,
`∑ₙ :W(h)ⁿ: / n! = exp (W h - ‖h‖² / 2)` at every point. -/
theorem hasSum_wickPower_div_factorial (W : H → Ω → ℝ) {h : H} (hh : ‖h‖ ≠ 0) (ω : Ω) :
    HasSum (fun n ↦ wickPower W n h ω / n !) (Real.exp (W h ω - ‖h‖ ^ 2 / 2)) := by
  have hx : W h ω / ‖h‖ * ‖h‖ = W h ω := div_mul_cancel₀ _ hh
  convert Polynomial.hasSum_hermite_generating_function_real (W h ω / ‖h‖) ‖h‖ using 2 with n
  · rw [wickPower_eq_mul_hermite, mul_comm]
  · rw [hx]

end Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-- For an isonormal process, `∑ₙ :W(h)ⁿ: / n! = exp (W h - ‖h‖² / 2)` almost surely, for every
`h`; at `h = 0` this uses `W 0 = 0` almost surely. -/
theorem ae_hasSum_wickPower_div_factorial (hW : IsIsonormal W P) (h : H) :
    ∀ᵐ ω ∂P, HasSum (fun n ↦ wickPower W n h ω / n !) (Real.exp (W h ω - ‖h‖ ^ 2 / 2)) := by
  rcases eq_or_ne h 0 with rfl | hh
  · filter_upwards [hW.ae_eq_zero] with ω hω
    simp only [wickPower_of_norm_eq_zero W _ norm_zero, hω, Pi.zero_apply, norm_zero]
    rw [show Real.exp (0 - 0 ^ 2 / 2) = 0 ^ 0 / ((0 ! : ℕ) : ℝ) by simp]
    exact hasSum_single 0 fun n hn ↦ by simp [hn]
  · exact .of_forall (hasSum_wickPower_div_factorial W (norm_ne_zero_iff.2 hh))

/-- **The exponential as a chaos series.** For an isonormal process, the series
`∑ₙ :W(h)ⁿ: / n!` converges in `L²(P)` to the class of `exp (W h - ‖h‖² / 2)`. Its terms lie in
the chaoses of the orders `n` and have squared norms `‖h‖^(2n) / n!`. -/
theorem hasSum_toL2_wickPower_div_factorial (hW : IsIsonormal W P) (h : H) :
    HasSum (fun n ↦ (n ! : ℝ)⁻¹ • toL2 P (wickPower W n h))
      (toL2 P fun ω ↦ Real.exp (W h ω - ‖h‖ ^ 2 / 2)) := by
  have := hW.isProbabilityMeasure
  set f : ℕ → Lp ℝ 2 P := fun n ↦ (n ! : ℝ)⁻¹ • toL2 P (wickPower W n h) with hf
  have hmem (n : ℕ) : f n ∈ wienerChaos W P n :=
    Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P n h)
  have hnorm (n : ℕ) : ‖f n‖ ^ 2 = (‖h‖ ^ 2) ^ n / n ! := by
    have hw : ‖toL2 P (wickPower W n h)‖ ^ 2 = n ! * (‖h‖ ^ 2) ^ n := by
      simpa using hW.inner_toL2_wickPower n n h h
    simp only [hf, norm_smul, mul_pow, hw, norm_inv, Real.norm_natCast]
    field_simp
  -- The terms are orthogonal with summable squared norms.
  obtain ⟨S, hS⟩ : Summable f :=
    (hW.orthogonalFamily_wienerChaos.summable_iff_norm_sq_summable
      fun n ↦ (⟨f n, hmem n⟩ : wienerChaos W P n)).2 <|
        (Real.summable_pow_div_factorial (‖h‖ ^ 2)).congr fun n ↦ by
          rw [← Submodule.norm_coe]
          exact (hnorm n).symm
  -- The partial sums converge to `S` in measure and almost surely to the exponential.
  have hmemLp (n : ℕ) : MemLp ((n ! : ℝ)⁻¹ • wickPower W n h) 2 P :=
    (hW.memLp_wickPower n h (by simp)).const_smul _
  have hpartial (N : ℕ) : ∑ n ∈ range N, f n =ᵐ[P]
      fun ω ↦ ∑ n ∈ range N, wickPower W n h ω / n ! := by
    have hsum : ∑ n ∈ range N, f n = toL2 P (∑ n ∈ range N, (n ! : ℝ)⁻¹ • wickPower W n h) := by
      simp only [hf, toL2_finsetSum fun n _ ↦ hmemLp n, toL2_smul]
    rw [hsum]
    filter_upwards [(memLp_finsetSum' _ fun n _ ↦ hmemLp n).coeFn_toL2] with ω hω
    rw [hω]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have h₁ := tendstoInMeasure_of_tendsto_Lp hS.tendsto_sum_nat
  have h₂ : TendstoInMeasure P (fun N ↦ ⇑(∑ n ∈ range N, f n)) atTop
      fun ω ↦ Real.exp (W h ω - ‖h‖ ^ 2 / 2) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N ↦ Lp.aestronglyMeasurable _) ?_
    filter_upwards [ae_all_iff.2 hpartial, hW.ae_hasSum_wickPower_div_factorial h] with ω hω hsum
    simpa only [hω] using hsum.tendsto_sum_nat
  rwa [← Lp.toL2_coeFn S, toL2_congr_ae (tendstoInMeasure_ae_unique h₁ h₂)] at hS

/-- **The Wiener–Itô decomposition.** For an isonormal process, the Wiener chaoses span a dense
subspace of the square-integrable functionals of `W`. -/
theorem closure_iSup_wienerChaos (hW : IsIsonormal W P) :
    (⨆ n, wienerChaos W P n).topologicalClosure = gaussianL2 W P := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _
    (iSup_le (wienerChaos_le_gaussianL2 hW.isonormalSigma_le)) (isClosed_gaussianL2
      hW.isonormalSigma_le)) ?_
  rw [← hW.closure_span_exp]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨h, rfl⟩
  -- `exp (W h) = exp (‖h‖² / 2) exp (W h - ‖h‖² / 2)`, and the second factor is a chaos series.
  have hmem := (hW.hasSum_toL2_wickPower_div_factorial h).mem
    (Submodule.isClosed_topologicalClosure _) fun n ↦ Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem n
        (Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P n h)))
  have heq : (hW.memLp_exp h (p := 2) ENNReal.ofNat_ne_top).toLp (fun ω ↦ Real.exp (W h ω)) =
      Real.exp (‖h‖ ^ 2 / 2) • toL2 P fun ω ↦ Real.exp (W h ω - ‖h‖ ^ 2 / 2) := by
    rw [← MemLp.toL2_eq_toLp, ← toL2_smul]
    congr 1
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, ← Real.exp_add, add_sub_cancel]
  simp only [SetLike.mem_coe]
  rw [heq]
  exact Submodule.smul_mem _ _ hmem

/-- **The chaos expansion.** For an isonormal process, every square-integrable functional `F` of
`W` is the sum in `L²(P)` of its chaos components, `F = ∑ₙ Jₙ F`. -/
theorem hasSum_chaosProj (hW : IsIsonormal W P) {F : Lp ℝ 2 P} (hF : F ∈ gaussianL2 W P) :
    HasSum (fun n ↦ chaosProj W P n F) F := by
  simpa only [chaosProj_def] using
    hW.orthogonalFamily_wienerChaos.hasSum_starProjection (hW.closure_iSup_wienerChaos ▸ hF)

end IsIsonormal

end TauCeti
