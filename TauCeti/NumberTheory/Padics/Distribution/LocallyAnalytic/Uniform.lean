/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.ClassC
import Mathlib.Algebra.GroupWithZero.Action.Regular

/-!
# Uniform convergence and locally analytic convergence on `ℤ_p`

For nontrivial coefficients on which multiplication by `p` is injective, the continuous map
`TauCeti.LocallyAnalytic.eval` has dense range and the inductive limit topology is strictly
finer than the topology induced by the uniform norm. For a nonzero vector `e`, Mahler terms
with coefficient `p^n • e` tend uniformly to zero, but their degrees can be chosen so that
their `C¹` norms tend to infinity. When the scalar norm is multiplicative, take

`fₙ(x) = binom(x, p^(2n)) • (p^n • e)`.

Its `C¹` norm is `p^(n+1) ‖e‖`, so it escapes every bounded
set in each fixed analytic stage. Continuity of the inclusion into `C^r` for every `r ≥ 0`
gives the obstruction to convergence directly, without any regularity theorem for inductive
limits. For coefficients in a normed space over `ℚ_p`, the scalar norm hypothesis follows
from `PadicInt.normSMulClass_of_continuousSMul`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Remark 3.41.
* P. Colmez, *Fonctions d'une variable p-adique*, §I.5.1 and §II.1.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti.LocallyAnalytic

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E]
  [Module ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]

variable [IsBoundedSMul ℤ_[p] E] (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]
  [SMulCommClass ℤ_[p] S E] in
/-- Multiplying the coefficient by `p^n` gives uniform convergence to zero independently of
the degrees of the Mahler terms. -/
theorem tendsto_eval_mahlerTerm_pow_smul (e : E) (k : ℕ → ℕ) :
    Tendsto (fun n : ℕ ↦ eval S (mahlerTerm p S ((p : ℤ_[p]) ^ n • e) (k n))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [eval_mahlerTerm, PadicInt.norm_mahlerTerm]
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (PadicInt.norm_p_lt_one (p := p))).smul_const e

variable (S : Type*) [SeminormedRing S] [Module S E] [IsBoundedSMul S E] [SMulCommClass ℤ_[p] S E]

variable [IsBoundedSMul ℤ_[p] E] in
private theorem not_tendsto_mahlerTerm_of_tendsto_weight_mul_norm {a : ℕ → E} {k : ℕ → ℕ}
    (h : Tendsto (fun n ↦ ClassC.weight p 1 (k n) * ‖a n‖) atTop atTop)
    (f : LocallyAnalytic p S E) :
    ¬ Tendsto (fun n ↦ mahlerTerm p S (a n) (k n)) atTop (𝓝 f) := by
  intro hf
  apply not_tendsto_nhds_of_tendsto_atTop h ‖toClassC S 1 f‖
  simpa only [Function.comp_apply, toClassC_mahlerTerm, ClassC.norm_mahlerTerm] using
    (((continuous_toClassC S 1).tendsto f).comp hf).norm

section

variable [NormSMulClass ℤ_[p] E]

/-- The degrees `p^(2n)` force the `C¹` norms to grow geometrically despite the factor `p^n`. -/
theorem norm_toClassC_one_mahlerTerm_pow_smul (e : E) (n : ℕ) :
    ‖toClassC S 1 (mahlerTerm p S ((p : ℤ_[p]) ^ n • e) (p ^ (2 * n)))‖ =
      (p : ℝ) ^ (n + 1) * ‖e‖ := by
  rw [toClassC_mahlerTerm, ClassC.norm_mahlerTerm, ClassC.weight_def]
  rw [Nat.length_digits _ _ hp.out.one_lt (pow_ne_zero _ hp.out.ne_zero),
    Nat.log_pow hp.out.one_lt, NNReal.coe_one, one_mul, Real.rpow_natCast]
  rw [norm_smul, norm_pow, PadicInt.norm_p, inv_pow, ← mul_assoc]
  rw [show 2 * n + 1 = n + 1 + n by omega, pow_add, mul_inv_cancel_right₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)

private theorem tendsto_norm_toClassC_one_mahlerTerm_pow_smul {e : E} (he : e ≠ 0) :
    Tendsto (fun n : ℕ ↦
      ‖toClassC S 1 (mahlerTerm p S ((p : ℤ_[p]) ^ n • e) (p ^ (2 * n)))‖) atTop atTop := by
  simp only [norm_toClassC_one_mahlerTerm_pow_smul]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact ((tendsto_pow_atTop_atTop_of_one_lt hp').comp
    (tendsto_add_atTop_nat 1)).atTop_mul_const (norm_pos_iff.mpr he)

/-- The scaled Mahler terms eventually leave the image of any bounded subset of any fixed
analytic stage. -/
theorem eventually_mahlerTerm_pow_smul_notMem_image_ofStage {e : E} (he : e ≠ 0)
    {h : ℕ} {s : Set (AnalyticStage p h E)} (hs : Bornology.IsBounded s) :
    ∀ᶠ n : ℕ in atTop, mahlerTerm p S ((p : ℤ_[p]) ^ n • e) (p ^ (2 * n)) ∉
      ofStage S h '' s := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hs
  obtain ⟨C, hC⟩ := AnalyticStage.exists_norm_toClassC_le p E S 1
  simp only [NNReal.coe_one, one_mul, Real.rpow_natCast] at hC
  let A := C * (p : ℝ) ^ h
  filter_upwards [(tendsto_norm_toClassC_one_mahlerTerm_pow_smul (p := p) S he).eventually
    (eventually_gt_atTop (|A| * B))] with n hn
  rintro ⟨c, hc, heq⟩
  rw [← heq, toClassC_ofStage] at hn
  exact hn.not_ge ((hC h c).trans (mul_le_mul (le_abs_self A) (hB c hc)
    (norm_nonneg _) (abs_nonneg _)))

/-- Although uniformly null, the scaled Mahler terms have no locally analytic limit. -/
theorem not_tendsto_mahlerTerm_pow_smul {e : E} (he : e ≠ 0) (f : LocallyAnalytic p S E) :
    ¬ Tendsto (fun n : ℕ ↦ mahlerTerm p S ((p : ℤ_[p]) ^ n • e) (p ^ (2 * n))) atTop (𝓝 f) := by
  refine not_tendsto_mahlerTerm_of_tendsto_weight_mul_norm S ?_ f
  simpa only [toClassC_mahlerTerm, ClassC.norm_mahlerTerm] using
    tendsto_norm_toClassC_one_mahlerTerm_pow_smul (p := p) S he

end

variable (p E) in
/-- For nontrivial coefficients on which multiplication by `p` is injective, the inductive
limit topology on locally analytic functions is strictly finer than the topology induced by
the uniform norm. -/
theorem instTopologicalSpace_lt_induced_eval [IsBoundedSMul ℤ_[p] E] [Nontrivial E]
    (hpE : IsSMulRegular E (p : ℤ_[p])) :
    instTopologicalSpace (p := p) (E := E) S <
      TopologicalSpace.induced (eval (p := p) (E := E) S) inferInstance := by
  refine lt_of_le_of_ne (continuous_iff_le_induced.mp (continuous_eval S)) fun h ↦ ?_
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hi : IsInducing (eval (p := p) (E := E) S) := ⟨h⟩
  choose k hk using fun n : ℕ ↦ exists_nat_gt ((n : ℝ) / ‖(p : ℤ_[p]) ^ n • e‖)
  have hdiv : Tendsto (fun n ↦ ClassC.weight p 1 (k n) * ‖(p : ℤ_[p]) ^ n • e‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have hpos := norm_pos_iff.mpr (fun h ↦ he ((hpE.pow n).right_eq_zero_of_smul h))
    refine ((div_lt_iff₀ hpos).mp ((hk n).trans ?_)).le
    rw [ClassC.weight_def, NNReal.coe_one, one_mul, Real.rpow_natCast]
    exact_mod_cast Nat.lt_base_pow_length_digits (m := k n) hp.out.one_lt
  apply not_tendsto_mahlerTerm_of_tendsto_weight_mul_norm S hdiv 0
  rw [hi.tendsto_nhds_iff, map_zero]
  exact tendsto_eval_mahlerTerm_pow_smul S e k

end TauCeti.LocallyAnalytic
