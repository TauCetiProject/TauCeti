/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Basic
public import TauCeti.Probability.Malliavin.Exponential
public import TauCeti.Probability.Malliavin.Wick.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.Probability.Malliavin.Wick.Coordinates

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

* `TauCeti.IsIsonormal.hasSum_toL2_wickPower_div_factorial`: the series `∑ₙ :W(h)ⁿ: / n!`
  converges in `L²(P)` to `exp (W h - ‖h‖² / 2)`.
* `TauCeti.IsIsonormal.closure_iSup_wienerChaos`: **the Wiener–Itô decomposition**, the chaoses
  span a dense subspace of `gaussianL2 W P`.
* `TauCeti.IsIsonormal.hasSum_chaosProj`: every `F ∈ gaussianL2 W P` is the sum of its chaos
  components, `F = ∑ₙ Jₙ F` in `L²(P)`; `TauCeti.IsIsonormal.hasSum_norm_sq_chaosProj` is
  Parseval's identity `‖F‖² = ∑ₙ ‖Jₙ F‖²`.
* `TauCeti.IsIsonormal.summable_smul_chaosProj_iff`: a diagonal series `∑ₙ aₙ Jₙ F` converges in
  `L²(P)` exactly when `∑ₙ aₙ² ‖Jₙ F‖² < ∞`, and `TauCeti.IsIsonormal.chaosProj_tsum_smul`: its
  sum has the chaos components `aₘ Jₘ F`; `TauCeti.IsIsonormal.norm_tsum_smul_chaosProj_le`
  bounds it by `C ‖F‖` when `|aₙ| ≤ C`.
* `TauCeti.IsIsonormal.eq_of_forall_chaosProj_eq`: a functional of `W` is determined by its chaos
  components.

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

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

/-- The chaos component of order `n` of the Wick exponential `exp (W h - ‖h‖² / 2)` is
`:W(h)ⁿ: / n!`. -/
theorem chaosProj_toL2_wickExp (hW : IsIsonormal W P) (n : ℕ) (h : H) :
    chaosProj W P n (toL2 P (wickExp W h)) = (n ! : ℝ)⁻¹ • toL2 P (wickPower W n h) := by
  have hmem (m : ℕ) : (m ! : ℝ)⁻¹ • toL2 P (wickPower W m h) ∈ wienerChaos W P m :=
    Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P m h)
  simpa only [← wickExp_def] using
    hW.chaosProj_of_hasSum (hW.hasSum_toL2_wickPower_div_factorial h) hmem n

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

/-! ### Diagonal series in the chaos components -/

/-- The chaos components of `F` are pairwise orthogonal. -/
theorem pairwise_inner_chaosProj (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    Pairwise fun m n ↦ ⟪chaosProj W P m F, chaosProj W P n F⟫ = 0 := fun m n hmn ↦
  (hW.isOrtho_wienerChaos hmn).inner_eq (chaosProj_apply_mem W P m F) (chaosProj_apply_mem W P n F)

/-- The squared norms of the chaos components of `F` are summable. -/
theorem summable_norm_sq_chaosProj (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    Summable fun n ↦ ‖chaosProj W P n F‖ ^ 2 :=
  (hW.orthogonalFamily_wienerChaos.summable_norm_sq_starProjection F).congr fun n ↦ by
    rw [chaosProj_def]

/-- **Parseval's identity for the chaos expansion.** For a functional `F` of `W`,
`‖F‖² = ∑ₙ ‖Jₙ F‖²`. -/
theorem hasSum_norm_sq_chaosProj (hW : IsIsonormal W P) {F : Lp ℝ 2 P} (hF : F ∈ gaussianL2 W P) :
    HasSum (fun n ↦ ‖chaosProj W P n F‖ ^ 2) (‖F‖ ^ 2) :=
  hasSum_norm_sq_of_pairwise_inner_eq_zero (hW.pairwise_inner_chaosProj F) (hW.hasSum_chaosProj hF)

/-- A series `∑ₙ aₙ Jₙ F` converges in `L²(P)` exactly when `∑ₙ aₙ² ‖Jₙ F‖² < ∞`. -/
theorem summable_smul_chaosProj_iff (hW : IsIsonormal W P) {a : ℕ → ℝ} {F : Lp ℝ 2 P} :
    (Summable fun n ↦ a n • chaosProj W P n F) ↔
      Summable fun n ↦ a n ^ 2 * ‖chaosProj W P n F‖ ^ 2 := by
  rw [summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero
    (pairwise_inner_smul_eq_zero (hW.pairwise_inner_chaosProj F) a)]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- For bounded coefficients `aₙ` the series `∑ₙ aₙ Jₙ F` converges in `L²(P)`. -/
theorem summable_smul_chaosProj_of_abs_le (hW : IsIsonormal W P) {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, |a n| ≤ C) (F : Lp ℝ 2 P) : Summable fun n ↦ a n • chaosProj W P n F :=
  hW.summable_smul_chaosProj_iff.2 <|
    ((hW.summable_norm_sq_chaosProj F).mul_left (C ^ 2)).of_nonneg_of_le (fun n ↦ by positivity)
      fun n ↦ by gcongr ?_ * _; exact sq_le_sq' (abs_le.1 (ha n)).1 (abs_le.1 (ha n)).2

/-- A convergent series `∑ₙ aₙ Jₙ F` has the chaos components `aₘ Jₘ F`. -/
theorem chaosProj_tsum_smul (hW : IsIsonormal W P) {a : ℕ → ℝ} {F : Lp ℝ 2 P}
    (h : Summable fun n ↦ a n • chaosProj W P n F) (m : ℕ) :
    chaosProj W P m (∑' n, a n • chaosProj W P n F) = a m • chaosProj W P m F :=
  hW.chaosProj_of_hasSum h.hasSum
    (fun n ↦ Submodule.smul_mem _ _ (chaosProj_apply_mem W P n F)) m

/-- The sum of a series `∑ₙ aₙ Jₙ F` is a functional of `W`. -/
theorem tsum_smul_chaosProj_mem_gaussianL2 (hW : IsIsonormal W P) (a : ℕ → ℝ) (F : Lp ℝ 2 P) :
    ∑' n, a n • chaosProj W P n F ∈ gaussianL2 W P := by
  by_cases h : Summable fun n ↦ a n • chaosProj W P n F
  · exact h.hasSum.mem (isClosed_gaussianL2 hW.isonormalSigma_le) fun n ↦ Submodule.smul_mem _ _
      (wienerChaos_le_gaussianL2 hW.isonormalSigma_le n (chaosProj_apply_mem W P n F))
  · rw [tsum_eq_zero_of_not_summable h]
    exact zero_mem _

/-- If `|aₙ| ≤ C` for all `n`, then `‖∑ₙ aₙ Jₙ F‖ ≤ C ‖F‖`. -/
theorem norm_tsum_smul_chaosProj_le (hW : IsIsonormal W P) {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, |a n| ≤ C) (F : Lp ℝ 2 P) : ‖∑' n, a n • chaosProj W P n F‖ ≤ C * ‖F‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (ha 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs := hasSum_norm_sq_of_pairwise_inner_eq_zero
    (pairwise_inner_smul_eq_zero (hW.pairwise_inner_chaosProj F) a)
    (hW.summable_smul_chaosProj_of_abs_le ha F).hasSum
  refine hs.tsum_eq ▸ Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  calc ∑ n ∈ s, ‖a n • chaosProj W P n F‖ ^ 2
      ≤ ∑ n ∈ s, C ^ 2 * ‖chaosProj W P n F‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs]
        gcongr
        exact ha n
    _ ≤ (C * ‖F‖) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
        gcongr
        simpa only [chaosProj_def] using
          hW.orthogonalFamily_wienerChaos.sum_norm_sq_starProjection_le F s

/-- On the chaos of order `n` the series `∑ₘ aₘ Jₘ F` reduces to `aₙ F`. -/
theorem tsum_smul_chaosProj_of_mem_wienerChaos (hW : IsIsonormal W P) (a : ℕ → ℝ) {n : ℕ}
    {F : Lp ℝ 2 P} (hF : F ∈ wienerChaos W P n) : ∑' m, a m • chaosProj W P m F = a n • F := by
  rw [tsum_eq_single n fun m hm ↦ ?_, chaosProj_eq_self_iff.2 hF]
  rw [hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos hm hF, smul_zero]

/-- A functional of `W` is determined by its chaos components. -/
theorem eq_of_forall_chaosProj_eq (hW : IsIsonormal W P) {F G : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) (hG : G ∈ gaussianL2 W P)
    (h : ∀ n, chaosProj W P n F = chaosProj W P n G) : F = G :=
  (hW.hasSum_chaosProj hF).unique (by simpa only [h] using hW.hasSum_chaosProj hG)

open ProbabilityTheory

/-- Pullback along an orthonormal family of Gaussian coordinates commutes with the
projection onto the Wiener chaos of order `n`. -/
theorem chaosProj_compMeasurePreserving (hW : IsIsonormal W P)
    {ι : Type*} [Fintype ι] {k : ι → H}
    (hk : Orthonormal ℝ k) (n : ℕ)
    (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    chaosProj W P n (Lp.compMeasurePreservingₗᵢ ℝ (wVec W k)
        ((hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)) g) =
      Lp.compMeasurePreservingₗᵢ ℝ (wVec W k)
        ((hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k))
        (chaosProj (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) (stdGaussian _) n g) := by
  have hV := (hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)
  set K : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι)) →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (wVec W k) hV with hK
  set W' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun v x ↦ ⟪v, x⟫
  have hW' : IsIsonormal W' (stdGaussian _) := isIsonormal_inner_stdGaussian
  have hsum : HasSum (fun m ↦ K (chaosProj W' (stdGaussian _) m g)) (K g) :=
    (hW'.hasSum_chaosProj (F := g) (by simp [W'])).mapL K.toContinuousLinearMap
  refine hW.chaosProj_of_hasSum hsum (fun m ↦ ?_) n
  -- Pullback preserves each chaos since it sends Wick powers to Wick powers of the same order.
  refine wienerChaos_le (K := (wienerChaos W P m).comap K.toLinearMap)
    ((isClosed_wienerChaos W P m).preimage K.continuous) (fun u ↦ ?_)
    (chaosProj_apply_mem W' _ m g)
  have hw := hW'.memLp_wickPower m u (p := 2) ENNReal.ofNat_ne_top
  have hKw : K (toL2 _ (wickPower W' m u)) = toL2 P (wickPower W m (∑ i, u i • k i)) := by
    rw [← toL2_congr_ae (hW.isLinearRandomField.wickPower_inner_wVec_ae_eq hk m u)]
    rw [hK, Lp.compMeasurePreservingₗᵢ_apply]
    exact hw.aestronglyMeasurable.compMeasurePreserving_toL2 hV
  rw [Submodule.mem_comap]
  exact hKw ▸ toL2_wickPower_mem_wienerChaos W P m _

end IsIsonormal

end TauCeti
