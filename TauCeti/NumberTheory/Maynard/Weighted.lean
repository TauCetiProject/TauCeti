/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Polymath's logarithmic upper bound for Maynard's variational problem

On a fibre of length `a`, use the reciprocal of `a + (k - 1) x` as a weight in
Cauchy–Schwarz. Its integral is independent of the length. At each point the
sum of the denominators over all coordinates is exactly `k`.

## References

* D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals
  containing many primes*, Corollary 6.4.
-/

public section

namespace TauCeti.SieveMaynard

open MeasureTheory Set Finset Real

private theorem reciprocal_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Icc (0 : ℝ) a, (a + b * x)⁻¹ = log (1 + b) / b := by
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_comp_add_mul (fun x : ℝ ↦ x⁻¹) hb.ne',
    mul_zero, add_zero, integral_inv_of_pos ha (by positivity),
    show (a + b * a) / a = 1 + b by field_simp, smul_eq_mul, div_eq_inv_mul]

private theorem weighted_square {u x w l : ℝ} (hw : 0 < w) (hl : 0 < l) :
    2 * u * x ≤ l * (w * x ^ 2) + (u ^ 2 / l) * w⁻¹ := by
  field_simp
  nlinarith only [sq_nonneg (l * w * x - u)]

private theorem fibre_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hi : IntegrableOn (fun x ↦ (a + b * x) * f x ^ 2) (Icc 0 a)) :
    (∫ x in Icc (0 : ℝ) a, f x) ^ 2 ≤
      log (1 + b) / b * ∫ x in Icc (0 : ℝ) a, (a + b * x) * f x ^ 2 := by
  let l := log (1 + b) / b
  let u := ∫ x in Icc (0 : ℝ) a, f x
  have hl : 0 < l := div_pos (log_pos (by linarith only [hb])) hb
  have hw (x : ℝ) (hx : x ∈ Icc 0 a) : 0 < a + b * x :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hx.1)
  by_cases hf : IntegrableOn f (Icc 0 a)
  · have hc : ContinuousOn (fun x ↦ (a + b * x)⁻¹) (Icc 0 a) :=
      ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ (hw x hx).ne'
    have hv := hc.integrableOn_Icc (μ := volume)
    have hn := integral_mono_ae (hf.const_mul (2 * u))
      ((hi.const_mul l).add (hv.const_mul (u ^ 2 / l)))
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ weighted_square (hw x hx) hl)
    simp only [Pi.add_apply, integral_add (hi.const_mul l) (hv.const_mul (u ^ 2 / l)),
      integral_const_mul, reciprocal_integral ha hb] at hn
    change 2 * u * u ≤ l * _ + u ^ 2 / l * l at hn
    rw [div_mul_cancel₀ _ hl.ne'] at hn
    change u ^ 2 ≤ l * _
    linarith only [hn]
  rw [integral_undef hf, zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg hl.le (integral_nonneg_of_ae (ae_restrict_of_forall_mem
    measurableSet_Icc fun x hx ↦ mul_nonneg (hw x hx).le (sq_nonneg _)))

private theorem unit_fibre_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 < b)
    {f : ℝ → ℝ} (hs : ∀ x, a < x → f x = 0)
    (hi : IntegrableOn (fun x ↦ (a + b * x) * f x ^ 2) (Icc 0 1)) :
    (∫ x in Icc (0 : ℝ) 1, f x) ^ 2 ≤
      log (1 + b) / b * ∫ x in Icc (0 : ℝ) 1, (a + b * x) * f x ^ 2 := by
  have hsub : Icc 0 a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ha
  have hz : ∀ x ∈ Icc (0 : ℝ) 1 \ Icc 0 a, f x = 0 :=
    fun x hx ↦ hs x (lt_of_not_ge fun h ↦ hx.2 ⟨hx.1.1, h⟩)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub hz,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      (f := fun x ↦ (a + b * x) * f x ^ 2) (fun x hx ↦ by simp [hz x hx])]
  rcases lt_or_ge 0 a with h | h
  · exact fibre_bound h hb (hi.mono_set hsub)
  simp [← restrict_Ioc_eq_restrict_Icc, Ioc_eq_empty_of_le h]

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

private noncomputable def weight (m : Fin k) (t : Fin k → ℝ) :=
  1 - (∑ i, t i) + k * t m

private theorem fibre_update (hk : 1 < (k : ℝ)) (m : Fin k)
    (hs : ∀ t, t ∉ coordinateSimplex (Fin k) → F t = 0)
    (t : Fin k → ℝ) (ht : 0 ≤ t)
    (hi : IntegrableOn (fun x ↦ weight m (Function.update t m x) *
      F (Function.update t m x) ^ 2) (Icc (0 : ℝ) 1)) :
    (∫ x in Icc (0 : ℝ) 1, F (Function.update t m x)) ^ 2 ≤
      log k / (k - 1 : ℝ) * ∫ x in Icc (0 : ℝ) 1,
        weight m (Function.update t m x) * F (Function.update t m x) ^ 2 := by
  let a := 1 - ∑ i ∈ univ \ {m}, t i
  have ha : a ≤ 1 := sub_le_self _ (sum_nonneg fun i _ ↦ ht i)
  have hw (x : ℝ) : weight m (Function.update t m x) = a + (k - 1 : ℝ) * x := by
    rw [weight, sum_update_of_mem (mem_univ m), Function.update_self]
    unfold a
    ring
  simp only [hw] at hi ⊢
  have hz (x : ℝ) (hx : a < x) : F (Function.update t m x) = 0 := by
    apply hs
    intro h
    have h' := ((mem_coordinateSimplex _ _).mp h).2
    rw [sum_update_of_mem (mem_univ m)] at h'
    exact hx.not_ge (le_sub_iff_add_le.mpr h')
  simpa only [add_sub_cancel] using unit_fibre_bound ha (sub_pos.mpr hk) hz hi

private theorem weighted_integrable (m : Fin k)
    (hi : IntegrableOn (fun t ↦ F t ^ 2) (Icc (0 : Fin k → ℝ) 1)) :
    IntegrableOn (fun t ↦ weight m t * F t ^ 2) (Icc (0 : Fin k → ℝ) 1) :=
  hi.continuousOn_mul (by unfold weight; fun_prop) isCompact_Icc

private theorem weighted_bound (hk : 1 < (k : ℝ)) (m : Fin k)
    (hs : ∀ t, t ∉ coordinateSimplex (Fin k) → F t = 0)
    (hi : IntegrableOn (fun t ↦ weight m t * F t ^ 2) (Icc (0 : Fin k → ℝ) 1)) :
    maynardJ k m F ≤ log k / (k - 1 : ℝ) *
      ∫ t in Icc (0 : Fin k → ℝ) 1, weight m t * F t ^ 2 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have ht : ∀ᵐ t ∂Measure.pi (fun _ : Fin k ↦ μ), 0 ≤ t := by
    have h := ae_restrict_mem (μ := volume) (measurableSet_Icc
      (a := (0 : Fin k → ℝ)) (b := 1))
    simp only [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Pi.zero_apply,
      Pi.one_apply] at h
    exact h.mono fun _ hx i ↦ (hx i (Set.mem_univ i)).1
  unfold maynardJ
  simp only [IntegrableOn, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Pi.zero_apply,
    Pi.one_apply, intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc] at hi ⊢
  have hp := integrable_comp_update_prod (fun _ ↦ μ) m hi
  rw [← integral_integral_update_pi (fun _ ↦ μ) m hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hp.integral_prod_left.const_mul _) ?_
  filter_upwards [ht, hp.prod_right_ae] with t h ht'
  exact fibre_update hk m hs t h ht'

private theorem weight_sum (t : Fin k → ℝ) : ∑ m, weight m t = k := by
  simp only [weight, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Polymath's upper bound holds for the totalized ratio of every test function
supported on the simplex, without any measurability or non-vanishing condition. -/
theorem maynardRatio_le_log (hk : 2 ≤ k)
    (hs : ∀ t, t ∉ coordinateSimplex (Fin k) → F t = 0) :
    maynardRatio k F ≤ k / (k - 1 : ℝ) * log k := by
  have hk' : 1 < (k : ℝ) := by exact_mod_cast show 1 < k from hk
  have hn : 0 ≤ maynardI k F := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hn.eq_or_lt with hz | h
  · rw [maynardRatio, ← hz, div_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk'.le))
      (log_nonneg hk'.le)
  have hi : IntegrableOn (fun t ↦ F t ^ 2) (Icc (0 : Fin k → ℝ) 1) := by
    by_contra hf
    exact h.ne' (integral_undef hf)
  refine (div_le_iff₀ h).2 ((Finset.sum_le_sum fun m _ ↦
    weighted_bound hk' m hs (weighted_integrable m hi)).trans ?_)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun m _ ↦ weighted_integrable m hi)]
  simp_rw [← Finset.sum_mul, weight_sum, integral_const_mul]
  unfold maynardI
  exact le_of_eq (by ring)

/-- Polymath, Corollary 6.4. The upper bound grows logarithmically in the dimension. -/
theorem maynardM_le_log (hk : 2 ≤ k) : maynardM k ≤ k / (k - 1 : ℝ) * log k := by
  have h : 1 < (k : ℝ) := by exact_mod_cast show 1 < k from hk
  refine Real.sSup_le ?_ (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr h.le)) (log_nonneg h.le))
  rintro r ⟨F, hF, rfl⟩
  exact maynardRatio_le_log hk hF.1

end TauCeti.SieveMaynard
