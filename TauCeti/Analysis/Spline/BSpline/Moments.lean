/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Integral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Spline.BSpline.DualFunctional
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Minimum energy for prescribed B-spline moments

Interpolation at distinct sites prescribes the integrals of the penalized derivative against
B-splines on those sites. The unique minimum-energy solution of these moment equations in
`L²` belongs to the span of the B-splines. This is the Hilbert space step of R. A. DeVore
and G. G. Lorentz, *Constructive Approximation*, Chapter 5, Theorem 6.1, pp. 152–153.

The knots may repeat as long as no entire B-spline span collapses. The local coefficient
bound `Monotone.eNorm_coeff_le_eLpNorm` gives linear independence even modulo null sets,
so Mathlib's `Matrix.posDef_gram_of_linearIndependent` applies to the moment system.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace

namespace Monotone

variable {t : ℕ → ℝ} {n k : ℕ} {a b : ℝ}

/-- Nondegenerate B-splines are linearly independent in `Lᵖ` on any interval containing
their knot spans. The representatives `B i` need only agree almost everywhere. -/
theorem linearIndependent_bSpline_of_ae_eq (ht : Monotone t)
    (hs : ∀ i : Fin n, Icc (t i) (t (i + k + 1)) ⊆ Icc a b)
    (hnd : ∀ i : Fin n, t i < t (i + k + 1)) {p : ℝ≥0∞}
    {B : Fin n → Lp ℝ p (volume.restrict (Icc a b))}
    (hB : ∀ i, ⇑(B i) =ᵐ[volume.restrict (Icc a b)] bSpline t k i) :
    LinearIndependent ℝ B := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hz : (fun x ↦ ∑ i : Fin n, bSpline t k i x • c i) =ᵐ[volume.restrict (Icc a b)] 0 := by
    have he := Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • B i)
    filter_upwards [he, Lp.eq_zero_iff_ae_eq_zero.mp hc,
      ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul_ae_eq_of_ae_eq (c i) (hB i))] with x hx hx₀ h
    simpa only [h, Pi.smul_apply, smul_eq_mul, mul_comm (c _)] using hx.symm.trans hx₀
  have hj := ht.eNorm_coeff_le_eLpNorm k (p := 1) le_rfl c (hnd j)
  rw [eLpNorm_eq_zero_of_ae_zero (hz.filter_mono
    (ae_mono (Measure.restrict_mono (hs j) le_rfl))), mul_zero] at hj
  simpa using hj

/-- A spline with prescribed moments against the first `n` B-splines minimizes the integral
of the square among all functions with those moments, uniquely up to equality almost everywhere.
The integration interval must contain the nondegenerate knot spans. -/
theorem exists_sum_mul_bSpline_isLeast (ht : Monotone t)
    (hs : ∀ i : Fin n, Icc (t i) (t (i + k + 1)) ⊆ Icc a b)
    (hnd : ∀ i : Fin n, t i < t (i + k + 1)) (y : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, let u := fun x ↦ ∑ i, c i * bSpline t k i x
      MemLp u 2 (volume.restrict (Icc a b)) ∧
      (∀ i : Fin n, ∫ x in Icc a b, u x * bSpline t k i x = y i) ∧
      ∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Icc a b)) →
        (∀ i : Fin n, ∫ x in Icc a b, v x * bSpline t k i x = y i) →
        (∫ x in Icc a b, u x ^ 2) ≤ ∫ x in Icc a b, v x ^ 2 ∧
        ((∫ x in Icc a b, v x ^ 2) = ∫ x in Icc a b, u x ^ 2 →
          v =ᵐ[volume.restrict (Icc a b)] u) := by
  let μ := volume.restrict (Icc a b)
  have hB (i : Fin n) : MemLp (bSpline t k i) 2 μ := by
    refine MemLp.of_bound (integrable_bSpline t k i).aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bSpline_nonneg ht k i x)]
    exact (Finset.single_le_sum (f := fun j ↦ bSpline t k j x)
      (fun j _ ↦ bSpline_nonneg ht k j x) (Finset.mem_range.mpr i.isLt)).trans
        (ht.sum_bSpline_le_one k n x)
  let B (i : Fin n) := (hB i).toLp (bSpline t k i)
  have hli := ht.linearIndependent_bSpline_of_ae_eq hs hnd (B := B) fun i ↦ (hB i).coeFn_toLp
  -- Solve the moment equations in the span.
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.posDef_gram_of_linearIndependent hli).isUnit y
  let u := fun x ↦ ∑ i, c i * bSpline t k i x
  have hu : MemLp u 2 μ := memLp_finsetSum _ fun i _ ↦ (hB i).const_mul (c i)
  have he : hu.toLp u = ∑ i, c i • B i := by
    apply Lp.ext
    exact hu.coeFn_toLp.trans (Lp.coeFn_finsetSum_smul_toLp hB c).symm
  have hy (i : Fin n) : ⟪B i, hu.toLp u⟫_ℝ = y i := by
    rw [he, inner_sum]
    simpa only [Matrix.mulVec, dotProduct, Matrix.gram_apply, inner_smul_right,
      mul_comm (c _)] using congrFun hc i
  have hpair (i : Fin n) {w : ℝ → ℝ} (hw : MemLp w 2 μ) :
      ⟪B i, hw.toLp w⟫_ℝ = ∫ x in Icc a b, w x * bSpline t k i x := by
    rw [L2.toLp_inner_of_ae_eq (hB i) hw.coeFn_toLp]
    simp only [Real.inner_apply, mul_comm (bSpline t k i _), μ]
  refine ⟨c, hu, fun i ↦ (hpair i hu).symm.trans (hy i), fun v hv hvy ↦ ?_⟩
  -- Every feasible perturbation is orthogonal to the solution.
  have horth : ⟪hu.toLp u, hv.toLp v - hu.toLp u⟫_ℝ = 0 := by
    rw [he, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, inner_sub_right, ← he, hy, hpair i hv, hvy]
    simp
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp only [add_sub_cancel, ← sq, hu.norm_toLp_sq, hv.norm_toLp_sq,
    Real.norm_eq_abs, sq_abs] at hpy
  refine ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans_eq hpy.symm, fun h ↦ ?_⟩
  have hz : ‖hv.toLp v - hu.toLp u‖ ^ 2 = 0 :=
    add_eq_left.mp (hpy.symm.trans h)
  exact (hv.toLp_eq_toLp_iff hu).mp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz)))

end Monotone
