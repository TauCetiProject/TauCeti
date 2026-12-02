/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.QuadraticForm.SecondMoment
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.DotProduct

/-!
# Hutchinson variance for random signs

For symmetric matrices, `iIndepFun.variance_dotProduct_mulVec_rademacherMeasure` computes the
variance of the trace estimator for independent coordinates with law `rademacherMeasure`.
It uses `iIndepFun.integral_norm_sum_mul_star_mul_sq_of_distinct_unordered_pairs`.

See Avron and Toledo, *Randomized algorithms for estimating the trace of an implicit symmetric
positive semi-definite matrix*, J. ACM 58 (2011), Article 8, Lemma 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z : Ω → ι → ℝ}

/-- For symmetric `A`, Hutchinson's trace estimator with independent Rademacher coordinates
has variance twice the sum of the squares of the off-diagonal entries (Avron–Toledo, Lemma 1). -/
theorem variance_dotProduct_mulVec_rademacherMeasure [Fintype ι]
    (hind : iIndepFun (fun i ω ↦ z ω i) μ)
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    variance (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω)) μ =
      2 * ((∑ i, ∑ j, A i j ^ 2) - ∑ i, A i i ^ 2) := by
  classical
  let := hind.isProbabilityMeasure
  let _ := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let s : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hm (i : ι) := (hz i).aemeasurable
  have hnorm (i : ι) : ∀ᵐ ω ∂μ, ‖z ω i‖ = 1 :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz i).map_eq).mono fun ω hω ↦ by
      rcases hω with hω | hω <;> simp [hω]
  have hsquare (i : ι) : ∫ ω, ‖z ω i‖ ^ 2 ∂μ = 1 := by
    rw [integral_congr_ae ((hnorm i).mono fun ω hω ↦ by rw [hω, one_pow])]; simp
  have hmean (i : ι) : ∫ ω, z ω i ∂μ = 0 :=
    (hz i).integral_eq.trans integral_id_rademacherMeasure
  have hint (i : ι) : Integrable (fun ω ↦ ‖z ω i‖ ^ 2) μ :=
    (hz i).integrable_comp (f := fun x ↦ ‖x‖ ^ 2) (integrable_rademacherMeasure _)
  have htrace : ∫ ω, z ω ⬝ᵥ (A *ᵥ z ω) ∂μ = A.trace := by
    have h := (TauCeti.integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_indepFun
      (fun _ _ hij ↦ hind.indepFun hij)
      (fun i ↦ (hz i).integrable (integrable_rademacherMeasure _)) hint hmean A).2
    simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq, Matrix.trace, Matrix.diag_apply,
      hsquare, mul_one] using h
  have hc : ∀ᵐ ω ∂μ, z ω ⬝ᵥ (A *ᵥ z ω) - A.trace =
      ∑ p ∈ s, (2 • A) p.1 p.2 * (z ω p.1 * z ω p.2) := by
    filter_upwards [ae_all_iff.2 hnorm] with ω hw
    calc
      _ = ∑ p ∈ (Finset.univ : Finset ι).offDiag, A p.1 p.2 * (z ω p.1 * z ω p.2) := by
        simpa only [star_trivial, Matrix.trace, Matrix.diag_apply, RCLike.ofReal_real_eq_id,
          id_eq, mul_one, hw, one_pow, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
          using A.star_dotProduct_mulVec_sub_sum_diag_eq (z ω) (fun _ ↦ 1)
      _ = _ := by
        rw [TauCeti.sum_offDiag_eq_sum_lt_add_swap, Finset.univ_product_univ]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        -- Symmetry makes the two orientations contribute the same term.
        rw [Prod.fst_swap, Prod.snd_swap, hA.apply p.1 p.2, mul_comm (z ω p.2),
          Matrix.smul_apply, two_nsmul, add_mul]
  have hlt (p : ι × ι) (hp : p ∈ s) : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hsecond := (hind.precomp Subtype.val_injective)
    |>.integral_norm_sum_mul_star_mul_sq_of_distinct_unordered_pairs
      (X := fun i ω ↦ z ω i) (t := Set.univ)
      (fun i ↦ (memLp_two_iff_integrable_sq_norm (hm i).aestronglyMeasurable).2 (hint i))
      (fun i ↦ hmean i) (2 • A) s (fun _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)
      (fun p hp ↦ (hlt p hp).ne) (fun p hp hswap ↦ (hlt p hp).not_gt (hlt p.swap hswap))
  have hsplit := TauCeti.sum_symmetric_pairs (fun i j ↦ A i j ^ 2)
    (fun i j ↦ congrArg (· ^ 2) (hA.apply j i))
  rw [variance_eq_integral (by fun_prop), htrace, hsplit, add_sub_cancel_left,
    ← Finset.sum_subtype s (by simp [s]) (fun p ↦ A p.1 p.2 ^ 2)]
  have hc_sq := hc.mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω
  simp only [hsquare, mul_one] at hsecond
  simp only [star_trivial, Real.norm_eq_abs, sq_abs, Matrix.smul_apply, two_nsmul] at hc_sq hsecond
  rw [integral_congr_ae hc_sq, hsecond, two_nsmul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

end ProbabilityTheory.iIndepFun
