/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.BigOStar
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# The inverse-square sum over zeta zero ordinates

`TauCeti.zetaOrdinateInvSqSum` sums `1 / γ²` over the positive ordinates of nontrivial
zeros of the Riemann zeta function, with multiplicity. The series converges unconditionally.
Zeros occur in conjugate pairs, so the sum over both signs is twice the positive sum.

`TauCeti.BrentPlattTrudgianRecord` records the numerical evaluation of the positive sum.
Assuming this record gives the upper bound `0.023105` used by Mossinghoff and Trudgian and
the bound `0.04621` for the two-sided tail in Kadiri's zero-free region argument.

## References

* R. P. Brent, D. J. Platt and T. S. Trudgian, *Accurate estimation of sums over zeros of the
  Riemann zeta-function*, Math. Comp. 90 (2021), Corollary 1.
* M. J. Mossinghoff and T. S. Trudgian, *Nonnegative trigonometric polynomials and a
  zero-free region for the Riemann zeta-function*, J. Number Theory 157 (2015), §3.
* H. Kadiri, *Une région explicite sans zéros pour la fonction ζ de Riemann*,
  Acta Arith. 117 (2005), Lemme 4.3.
-/

public section

open Complex Set

namespace TauCeti

open LFunctions

/-- The inverse squares of the ordinates are summable over all nontrivial zeta zeros,
counted with multiplicity. -/
theorem LFunctions.summable_zetaZeroMult_div_im_sq :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 := by
  have hs := riemannZeta_zeros_summable_ordinate
  simp only [← zetaZeroMult_def] at hs
  refine (hs.mul_left 2).of_norm_bounded_eventually ?_
  -- Outside a finite window, the regularized weight loses at most a factor of two.
  filter_upwards [(zetaZerosWithinHeight 1).finite_toSet.eventually_cofinite_notMem] with ρ hρ
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hm : zetaZeroMult ρ = 0
  · simp [hm]
  have h : 1 < |ρ.im| := lt_of_not_ge fun h ↦ hρ (mem_zetaZerosWithinHeight.mpr ⟨hm, h⟩)
  have hsquare : 1 < ρ.im ^ 2 := (one_lt_sq_iff_one_lt_abs _).mpr h
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity), mul_assoc,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The sum of `1 / γ²` over the zeros `ρ = β + iγ` of `ζ` in the open critical strip with
`γ > 0`. The completed zeta multiplicity vanishes outside the strip. -/
noncomputable def zetaOrdinateInvSqSum : ℝ :=
  ∑' ρ : {ρ : ℂ // 0 < ρ.im}, (zetaZeroMult ρ.val : ℝ) / ρ.val.im ^ 2

/-- The positive-ordinate sum in terms of the multiplicities of the completed zeta function. -/
theorem zetaOrdinateInvSqSum_def :
    zetaOrdinateInvSqSum =
      ∑' ρ : {ρ : ℂ // 0 < ρ.im}, (zetaZeroMult ρ.val : ℝ) / ρ.val.im ^ 2 := (rfl)

/-- Equivalently, the multiplicities can be read from the orders of `riemannZeta` itself
in the open strip. -/
theorem zetaOrdinateInvSqSum_eq_tsum_meromorphicOrderAt :
    zetaOrdinateInvSqSum =
      ∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im},
        (((meromorphicOrderAt riemannZeta ρ.val).untop₀).toNat : ℝ) / ρ.val.im ^ 2 := by
  rw [zetaOrdinateInvSqSum_def]
  refine tsum_subtype_eq_of_indicator_eq
    (g := fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / ρ.im ^ 2)
    (g' := fun ρ : ℂ ↦ (((meromorphicOrderAt riemannZeta ρ).untop₀).toNat : ℝ) / ρ.im ^ 2)
    fun ρ ↦ ?_
  simp only [indicator, mem_ofPred_eq]
  by_cases h : ρ.re ∈ Ioo (0 : ℝ) 1
  · have h₁ : ρ ≠ 1 := by rintro rfl; simp at h
    have hm : MeromorphicOn riemannZeta univ := meromorphic_riemannZeta.meromorphicOn
    rw [← hm.divisor_apply (mem_univ ρ),
      hm.divisor_eq_analyticOrderNatAt (analyticOn_riemannZeta ρ h₁) (mem_univ ρ),
      zetaZeroMult_eq_analyticOrderNatAt_riemannZeta (Gammaℝ_ne_zero_of_re_pos h.1)]
    simp [h.1, h.2]
  · have hm := not_ne_iff.mp (mt re_mem_Ioo_of_zetaZeroMult_ne_zero h)
    simp [hm, ← and_assoc, ← mem_Ioo, h]

/-- Counting both signs of the ordinate doubles the positive-ordinate sum. -/
theorem tsum_zetaZeroMult_div_im_sq :
    ∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) / ρ.im ^ 2 = 2 * zetaOrdinateInvSqSum := by
  let S := {ρ : ℂ | 0 < ρ.im}
  let f := fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) / ρ.im ^ 2
  rw [← summable_zetaZeroMult_div_im_sq.tsum_subtype_add_tsum_subtype_compl S,
    two_mul, zetaOrdinateInvSqSum_def]
  congr 1
  refine (tsum_subtype Sᶜ f).trans (Eq.trans ?_ (tsum_subtype S f).symm)
  rw [← conjCLE.toEquiv.tsum_eq (Sᶜ.indicator f)]
  refine tsum_congr fun ρ ↦ ?_
  rcases lt_trichotomy ρ.im 0 with h | h | h
  · simp [S, f, h, h.not_gt]
  · simp [S, f, h]
  · simp [S, f, h, h.not_gt]

/-- Brent, Platt and Trudgian's numerical evaluation of the positive-ordinate sum
with absolute error at most `5 · 10⁻²⁸` (Corollary 1). -/
def BrentPlattTrudgianRecord : Prop :=
  BigOStar zetaOrdinateInvSqSum 0.0231049931154189707889338104 (5 / 10 ^ 28)

/-- The explicit error statement recorded for the sum. -/
theorem brentPlattTrudgianRecord_def : BrentPlattTrudgianRecord =
    BigOStar zetaOrdinateInvSqSum 0.0231049931154189707889338104 (5 / 10 ^ 28) := (rfl)

/-- The positive-ordinate bound used by Mossinghoff and Trudgian. -/
theorem BrentPlattTrudgianRecord.zetaOrdinateInvSqSum_le (h : BrentPlattTrudgianRecord) :
    zetaOrdinateInvSqSum ≤ 0.023105 := by
  rw [brentPlattTrudgianRecord_def, bigOStar_iff_sub_le_and_le_add] at h
  exact h.2.trans (by norm_num)

/-- A bound for the contribution from both signs above any absolute height cutoff,
including the endpoints, as needed at height `10` in Kadiri's argument. -/
theorem BrentPlattTrudgianRecord.tsum_zetaZeroMult_div_im_sq_le (h : BrentPlattTrudgianRecord)
    (T : ℝ) :
    ∑' ρ : {ρ : ℂ // T ≤ |ρ.im|}, (zetaZeroMult ρ.val : ℝ) / ρ.val.im ^ 2 ≤ 0.04621 := by
  refine (summable_zetaZeroMult_div_im_sq.tsum_subtype_le _ {ρ : ℂ | T ≤ |ρ.im|}
    (fun ρ ↦ by positivity)).trans ?_
  rw [tsum_zetaZeroMult_div_im_sq]
  linarith [h.zetaOrdinateInvSqSum_le]

end TauCeti
