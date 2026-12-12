/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Lp.Dual
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Dual type implies cotype

The diagonal pairing of two finite families is bounded by the product of their
Rademacher second moments. Consequently, type of the real continuous dual implies
cotype of the original space at the conjugate exponent, with the same constant.
No reflexivity or completeness is needed. The endpoint exponents are included.

The argument pairs vectors with weighted norming functionals and averages matching
signs. Scalar sequence-space duality then recovers the finite coordinate norm.
For a complex space one can apply the result to its underlying real space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, the dual type argument for finite cotype.
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The diagonal dual pairing is bounded by the product of the Rademacher second moments
of the two families. -/
theorem norm_sum_apply_le_rademacherSecondMoment_mul
    (f : ι → StrongDual ℝ E) (x : ι → E) :
    ‖∑ i, f i (x i)‖ ≤ rademacherSecondMoment f * rademacherSecondMoment x := by
  have hpair := sum_bilinear_rademacherCoeff_eq_expect (ContinuousLinearMap.coeLM ℝ)
    (fun ε : ι → ℤˣ ↦ ∑ i, ε i • f i) x
  rw [rademacherCoeff_sum_units_smul] at hpair
  simp only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] at hpair
  rw [hpair]
  refine (RCLike.norm_expect_le (K := ℝ)).trans ((expect_le_expect fun ε _ ↦
    (∑ i, ε i • f i).le_opNorm (∑ i, ε i • x i)).trans ?_)
  have hcs := expect_mul_sq_le_sq_mul_sq univ
    (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • f i‖) (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • x i‖)
  have hf := rademacherSecondMoment_nonneg f
  have hx := rademacherSecondMoment_nonneg x
  rw [← rademacherSecondMoment_sq f, ← rademacherSecondMoment_sq x] at hcs
  exact le_of_sq_le_sq (by simpa only [mul_pow] using hcs) (mul_nonneg hf hx)

/-- If the real continuous dual has type `p`, then the original space has cotype at the
Hölder conjugate exponent `q`, with the same constant. This includes `p = 1`, `q = ∞`. -/
theorem HasType.hasCotype_of_dual {p q : ℝ≥0∞}
    [p.HolderConjugate q] {C : ℝ≥0} (h : HasType (StrongDual ℝ E) p C) :
    HasCotype E q C := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  apply hasCotype_iff.2
  intro n x
  choose f hf hfx using fun i ↦ exists_dual_vector'' ℝ (x i)
  have hbound (s : Finset (Fin n)) (c : lp (fun _ : Fin n ↦ ℝ) p) :
      ‖∑ i ∈ s, c i * ‖x i‖‖ ≤ (C * rademacherSecondMoment x) * ‖c‖ := by
    let g : Fin n → StrongDual ℝ E := fun i ↦ if i ∈ s then c i • f i else 0
    have hg : ‖WithLp.toLp p g‖ ≤ ‖c‖ := by
      rw [← equiv_lpPiLp_norm c]
      apply PiLp.norm_mono
      intro i
      dsimp [g]
      split_ifs
      · simpa only [norm_smul, mul_one, coe_equiv_lpPiLp, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left (hf i) (norm_nonneg (c i))
      · simp
    have heq : ∑ i, g i (x i) = ∑ i ∈ s, c i * ‖x i‖ := by
      trans ∑ i : Fin n, if i ∈ s then c i * ‖x i‖ else 0
      · apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [g, hi, hfx]
      · simp
    calc
      _ = ‖∑ i, g i (x i)‖ := congrArg norm heq.symm
      _ ≤ rademacherSecondMoment g * rademacherSecondMoment x :=
        norm_sum_apply_le_rademacherSecondMoment_mul g x
      _ ≤ (C * ‖c‖) * rademacherSecondMoment x :=
        mul_le_mul_of_nonneg_right
          ((h.rademacherSecondMoment_le g).trans (mul_le_mul_of_nonneg_left hg C.coe_nonneg))
          (rademacherSecondMoment_nonneg x)
      _ = _ := by ring
  obtain ⟨hx, hnorm⟩ := lp.exists_memℓp_and_norm_le_of_forall_norm_sum_mul_le
    (p := q) (q := p) (x := fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖) (A := 1) zero_le_one
    (mul_nonneg C.coe_nonneg (rademacherSecondMoment_nonneg x))
    (fun i ↦ by simp) hbound
  rw [one_mul, ← equiv_lpPiLp_norm] at hnorm
  have heq : Equiv.lpPiLp (⟨fun i ↦ ‖x i‖, hx⟩ : lp (fun _ : Fin n ↦ ℝ) q) =
      WithLp.toLp q (fun i ↦ ‖x i‖) := (WithLp.ext_iff q).2 (coe_equiv_lpPiLp _)
  simpa only [heq, PiLp.norm_norm] using hnorm

end TauCeti
