/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.List
public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
import TauCeti.Algebra.Group.ForwardDiff.Polarization
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Mixed differences and the modulus of smoothness

The modulus of smoothness `ω_n(f, t)_p` is the supremum of the `Lᵖ` seminorms of the differences
`Δ_h^n f` with a single step `h`, `‖h‖ ≤ t`. It also controls the mixed differences
`Δ_{h₁} ⋯ Δ_{hₙ} f` along `n` different steps of norm at most `t`: with `ρ = min 1 p`,

`‖Δ_{h₁} ⋯ Δ_{hₙ} f‖_p ^ ρ ≤ 2 ^ n ω_n(f, n t)_p ^ ρ ≤ 2 ^ n n ^ n ω_n(f, t)_p ^ ρ`.

This follows from Kemperman's identity, which writes a mixed difference as a signed sum of `2 ^ n`
translates of differences with a single step `-∑_{j ∈ J} eⱼ`, where `(j + 1) • eⱼ = hⱼ`. The bounds
also need `‖eⱼ‖ ≤ ‖hⱼ‖ / (j + 1)`, so they hold on every normed group in which each `h` is `m` times
an element of norm at most `‖h‖ / m`, for every `m ≠ 0`. This includes real normed spaces and the
torus. Mixed differences appear when several first-order operations, such as mollification errors
or derivatives of mollifications, are applied in turn.

## Main declarations

* `MeasureTheory.Measure.eLpNorm_fwdDiffList_rpow_min_le_of_forall_exists_nsmul_eq`: the bound by
  `ω_n(f, n t)_p`, and `MeasureTheory.Measure.eLpNorm_fwdDiffList_rpow_min_le` on a real normed
  space.
* `MeasureTheory.Measure.eLpNorm_fwdDiffList_rpow_min_le_pow_mul_of_forall_exists_nsmul_eq`: the
  bound by `ω_n(f, t)_p`, and `MeasureTheory.Measure.eLpNorm_fwdDiffList_rpow_min_le_pow_mul` on a
  real normed space.

## References

* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 5, §4.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal fwdDiff

namespace MeasureTheory.Measure

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] {μ : Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

/-- **Mixed differences are controlled by the modulus of smoothness.** For `n` steps of norm at
most `t` and `ρ = min 1 p`, `‖Δ_{h₁} ⋯ Δ_{hₙ} f‖_p ^ ρ ≤ 2 ^ n ω_n(f, n t)_p ^ ρ`, provided every
`h` is `m` times an element of norm at most `‖h‖ / m`, for each `m ≠ 0`. -/
theorem eLpNorm_fwdDiffList_rpow_min_le_of_forall_exists_nsmul_eq (f : G → F) {l : List G} {t : ℝ}
    (hl : ∀ h ∈ l, ‖h‖ ≤ t)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    eLpNorm (fwdDiffList l f) p μ ^ (min 1 p).toReal ≤
      2 ^ l.length * μ.modulusOfSmoothness p l.length f (l.length * t) ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  choose e he hen using fun j : Fin l.length ↦ hdiv ((j : ℕ) + 1) (Nat.succ_ne_zero _) (l.get j)
  have hsum : fwdDiffList l f = ∑ J : Finset (Fin l.length), fun x ↦ (-1 : ℤ) ^ J.card •
      Δ_[-∑ j ∈ J, e j]^[l.length] f (x + ∑ j ∈ J, l.get j) := by
    ext x
    conv_lhs => rw [← List.ofFn_get l]
    rw [fwdDiffList_ofFn_eq_sum_fwdDiff_iter he, Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_rpow_min_le hp _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    (μ.modulusOfSmoothness p l.length f (l.length * t) ^ (min 1 p).toReal) fun J _ ↦ ?_).trans_eq ?_
  · gcongr
    have hsign : eLpNorm (fun x ↦ (-1 : ℤ) ^ J.card •
        Δ_[-∑ j ∈ J, e j]^[l.length] f (x + ∑ j ∈ J, l.get j)) p μ =
          eLpNorm (Δ_[-∑ j ∈ J, e j]^[l.length] f) p μ := by
      rw [← eLpNorm_comp_add_right (Δ_[-∑ j ∈ J, e j]^[l.length] f) (∑ j ∈ J, l.get j)]
      rcases neg_one_pow_eq_or ℤ J.card with h | h
      · simp only [h, one_smul]
      · simp only [h, neg_smul, one_smul]
        exact eLpNorm_neg (fun x ↦ Δ_[_]^[l.length] f (x + _)) _ _
    rw [hsign]
    refine eLpNorm_fwdDiff_iter_le_modulusOfSmoothness ?_
    -- each of the at most `n` summands of the step has norm at most `t`
    have ht (j : Fin l.length) : ‖e j‖ ≤ t :=
      (hen j).trans ((div_le_self (norm_nonneg _) (by simp)).trans (hl _ (l.get_mem j)))
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg J.subset_univ fun _ _ _ ↦ norm_nonneg _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ t fun j _ ↦ ht j
  · simp [nsmul_eq_mul]

/-- **Mixed differences are controlled by the modulus of smoothness** at the length of the steps:
for `n` steps of norm at most `t`, `0 ≤ t`, and `ρ = min 1 p`,
`‖Δ_{h₁} ⋯ Δ_{hₙ} f‖_p ^ ρ ≤ 2 ^ n n ^ n ω_n(f, t)_p ^ ρ`, provided every `h` is `m` times an
element of norm at most `‖h‖ / m`, for each `m ≠ 0`. -/
theorem eLpNorm_fwdDiffList_rpow_min_le_pow_mul_of_forall_exists_nsmul_eq (f : G → F)
    {l : List G} {t : ℝ} (ht : 0 ≤ t) (hl : ∀ h ∈ l, ‖h‖ ≤ t)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    eLpNorm (fwdDiffList l f) p μ ^ (min 1 p).toReal ≤
      2 ^ l.length * l.length ^ l.length *
        μ.modulusOfSmoothness p l.length f t ^ (min 1 p).toReal := by
  rcases eq_or_ne l.length 0 with h0 | h0
  · obtain rfl := List.length_eq_zero_iff.1 h0
    simp [modulusOfSmoothness_order_zero ht]
  refine (eLpNorm_fwdDiffList_rpow_min_le_of_forall_exists_nsmul_eq f hl hdiv).trans ?_
  rw [mul_assoc]
  gcongr
  exact modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq f _ h0 t (hdiv _ h0)

variable [NormedSpace ℝ G]

/-- **Mixed differences are controlled by the modulus of smoothness** on a real normed space. For
`n` steps of norm at most `t` and `ρ = min 1 p`,
`‖Δ_{h₁} ⋯ Δ_{hₙ} f‖_p ^ ρ ≤ 2 ^ n ω_n(f, n t)_p ^ ρ`. -/
theorem eLpNorm_fwdDiffList_rpow_min_le (f : G → F) {l : List G} {t : ℝ}
    (hl : ∀ h ∈ l, ‖h‖ ≤ t) :
    eLpNorm (fwdDiffList l f) p μ ^ (min 1 p).toReal ≤
      2 ^ l.length * μ.modulusOfSmoothness p l.length f (l.length * t) ^ (min 1 p).toReal :=
  eLpNorm_fwdDiffList_rpow_min_le_of_forall_exists_nsmul_eq f hl fun _ hn h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

/-- **Mixed differences are controlled by the modulus of smoothness** at the length of the steps,
on a real normed space: for `n` steps of norm at most `t`, `0 ≤ t`, and `ρ = min 1 p`,
`‖Δ_{h₁} ⋯ Δ_{hₙ} f‖_p ^ ρ ≤ 2 ^ n n ^ n ω_n(f, t)_p ^ ρ`. -/
theorem eLpNorm_fwdDiffList_rpow_min_le_pow_mul (f : G → F) {l : List G} {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ h ∈ l, ‖h‖ ≤ t) :
    eLpNorm (fwdDiffList l f) p μ ^ (min 1 p).toReal ≤
      2 ^ l.length * l.length ^ l.length *
        μ.modulusOfSmoothness p l.length f t ^ (min 1 p).toReal :=
  eLpNorm_fwdDiffList_rpow_min_le_pow_mul_of_forall_exists_nsmul_eq f ht hl fun _ hn h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

end MeasureTheory.Measure
