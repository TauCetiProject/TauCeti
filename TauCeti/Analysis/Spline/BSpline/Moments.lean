/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Integral
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Spline.BSpline.DualFunctional
import TauCeti.MeasureTheory.Function.L2Space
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
open scoped InnerProductSpace

namespace Monotone

variable {t : ℕ → ℝ} {n k : ℕ} {a b : ℝ}

/-- A spline with prescribed moments against the first `n` B-splines minimizes the integral
of the square among all square-integrable functions on `[a, b]` with those moments, uniquely up
to equality almost everywhere. The interval must contain the nondegenerate knot spans. -/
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
  have hB (i : Fin n) : MemLp (bSpline t k i) 2 μ := memLp_bSpline t k i 2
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
  -- Equal moments identify the solution as the projection of every competitor.
  let S := Submodule.span ℝ (range B)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range B)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have hproj : S.starProjection (hv.toLp v) = hu.toLp u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, he.symm⟩)
      (Submodule.mem_orthogonal_span_range_iff.2 fun i ↦ ?_)
    rw [inner_sub_right, hpair i hv, hvy, hy, sub_self]
  have hsq {w : ℝ → ℝ} (hw : MemLp w 2 μ) :
      ‖hw.toLp w‖ ^ 2 = ∫ x in Icc a b, w x ^ 2 := by
    simp only [hw.norm_toLp_sq, Real.norm_eq_abs, sq_abs, μ]
  rw [← hsq hu, ← hsq hv, ← hproj, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine ⟨S.norm_starProjection_apply_le _, fun h ↦ (hv.toLp_eq_toLp_iff hu).mp ?_⟩
  exact (S.eq_starProjection_of_norm_le
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)).trans hproj

end Monotone
