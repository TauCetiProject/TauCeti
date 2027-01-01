/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation for bilateral dyadic series

For a family of extended nonnegative coefficients bounded by one, a bilateral sum weighted by
powers of two is controlled by a root of another such sum with a faster growing weight. This
estimate is used to interpolate between Lebesgue norms of square functions. This is
Gérard–Meyer–Oru, Lemme 4.

## References

* P. Gérard, Y. Meyer, F. Oru, *Inégalités de Sobolev précisées*, Séminaire EDP (Polytechnique)
  1996–1997, exp. no. 4, Lemme 4 ((3.3), p. IV-4).
-/

public section

noncomputable section

open scoped ENNReal NNReal

private theorem tsum_dyadic_low_le {β : ℝ} (a : ℤ → ℝ≥0∞)
    (ha : ∀ j, a j ≤ 1) (k : ℤ) :
    (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) ≤
      (2 : ℝ≥0∞) ^ ((k : ℝ) * β) * (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ := by
  let f : ℤ → ℝ≥0∞ := fun j ↦ if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0
  have hinj : Function.Injective (fun l : ℕ ↦ k - (l : ℤ)) := by
    intro x y h
    dsimp only at h
    omega
  have hrange : ∀ j ∉ Set.range (fun l : ℕ ↦ k - (l : ℤ)), f j = 0 := by
    intro j hj
    have : ¬ j ≤ k := by
      intro h
      apply hj
      refine ⟨(k - j).toNat, ?_⟩
      dsimp only
      omega
    simp [f, this]
  have heq : ∑' l : ℕ, f (k - (l : ℤ)) = ∑' j : ℤ, f j :=
    hinj.tsum_eq (fun j hj ↦ by
      by_contra hn
      exact hj (hrange j hn))
  have hgoal : ∑' l : ℕ, f (k - (l : ℤ)) =
      ∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0 := by
    simpa only [f] using heq
  rw [← hgoal, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l ↦ ?_
  have hl : k - (l : ℤ) ≤ k := by omega
  simp only [f, hl, ↓reduceIte]
  calc a (k - (l : ℤ)) * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β)
      ≤ 1 * (2 : ℝ≥0∞) ^ (((k - (l : ℤ) : ℤ) : ℝ) * β) := by
        gcongr
        exact ha _
    _ = (2 : ℝ≥0∞) ^ ((k : ℝ) * β) * ((2 : ℝ≥0∞) ^ (-β)) ^ l := by
        rw [one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1
        push_cast
        ring

private theorem two_rpow_neg_mul_le_mul_rpow_neg {β θ : ℝ} (hθ : 1 ≤ θ)
    {E : ℝ≥0∞} {k : ℤ}
    (hk : E ≤ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) :
    (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1)))) ≤
      (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-((θ - 1) / θ)) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  let r : ℝ := (θ - 1) / θ
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.2 hθ) hθ0.le
  have hpow := ENNReal.rpow_le_rpow hk hr
  have hinv : (((2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) ^ r)⁻¹ ≤ (E ^ r)⁻¹ :=
    ENNReal.inv_le_inv' hpow
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg] at hinv
  calc (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1))))
      = (2 : ℝ≥0∞) ^ (β * (θ - 1)) *
        (2 : ℝ≥0∞) ^ (-(((k : ℝ) + 1) * (β * θ) * r)) := by
        rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1
        dsimp [r]
        field_simp
        ring
    _ ≤ (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r) := by gcongr

private theorem tsum_dyadic_high_le {β θ : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ)
    (a : ℤ → ℝ≥0∞) (k : ℤ)
    (hE0 : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≠ 0)
    (hEt : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≠ ∞)
    (hk : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ≤
      (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ))) :
    (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) ≤
      (2 : ℝ≥0∞) ^ (β * (θ - 1)) *
        (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ^ θ⁻¹ := by
  set E := ∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))
  let r : ℝ := (θ - 1) / θ
  have hweight : (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1)))) ≤
      (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r) :=
    two_rpow_neg_mul_le_mul_rpow_neg hθ hk
  calc (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β))
      ≤ ∑' j : ℤ, ((2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r)) *
          (a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) := by
        refine tsum_le_tsum fun j ↦ ?_
        split_ifs with hj
        · exact zero_le
        · have hjk : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hj))
          have hmono : (2 : ℝ≥0∞) ^ (-((j : ℝ) * (β * (θ - 1)))) ≤
              (2 : ℝ≥0∞) ^ (-((k : ℝ) * (β * (θ - 1)))) := by
            apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
            have hc : 0 ≤ β * (θ - 1) := mul_nonneg hβ.le (sub_nonneg.2 hθ)
            nlinarith
          have hsplit : (2 : ℝ≥0∞) ^ ((j : ℝ) * β) =
              (2 : ℝ≥0∞) ^ (-((j : ℝ) * (β * (θ - 1)))) *
                (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ)) := by
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            congr 1
            ring
          rw [hsplit, ← mul_assoc, mul_comm (a j), mul_assoc]
          gcongr
          exact hmono.trans hweight
    _ = ((2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ (-r)) * E := ENNReal.tsum_mul_left
    _ = (2 : ℝ≥0∞) ^ (β * (θ - 1)) * E ^ θ⁻¹ := by
        rw [mul_assoc]
        congr 1
        calc E ^ (-r) * E = E ^ (-r) * E ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = E ^ (-r + 1) := (ENNReal.rpow_add _ _ hE0 hEt).symm
          _ = E ^ θ⁻¹ := by
            congr 1
            dsimp [r]
            field_simp
            ring

/-- Interpolating inequality for bilateral dyadic sums with coefficients at most one:
Gérard–Meyer–Oru, Lemme 4 ((3.3), p. IV-4). -/
theorem _root_.ENNReal.tsum_mul_two_rpow_le {β θ : ℝ} (hβ : 0 < β) (hθ : 1 ≤ θ)
    (a : ℤ → ℝ≥0∞) (ha : ∀ j, a j ≤ 1) :
    (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) ≤
      ((1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1))) *
        (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))) ^ θ⁻¹ := by
  set E := ∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * (β * θ))
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hK : (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1)) ≠ 0 := by
    intro h
    have hz := (add_eq_zero.1 h).2
    rw [ENNReal.rpow_eq_zero_iff] at hz
    norm_num at hz
  by_cases hEt : E = ∞
  · rw [hEt, ENNReal.top_rpow_of_pos (inv_pos.2 hθ0), ENNReal.mul_top hK]
    exact le_top
  by_cases hE0 : E = 0
  · have hz : ∀ j, a j = 0 := by
      intro j
      have h := tsum_eq_zero_iff.1 hE0 j
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · rw [ENNReal.rpow_eq_zero_iff] at h
        norm_num at h
    simp [hz]
  have hbase : 1 < (2 : ℝ≥0∞) ^ (β * θ) := by
    simpa using ENNReal.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (mul_pos hβ hθ0)
  obtain ⟨k, hk1, hk2⟩ := ENNReal.exists_mem_Ico_zpow hE0 hEt hbase
  have hconv (n : ℤ) : ((2 : ℝ≥0∞) ^ (β * θ)) ^ n =
      (2 : ℝ≥0∞) ^ ((n : ℝ) * (β * θ)) := by
    rw [← ENNReal.rpow_intCast, ← ENNReal.rpow_mul, mul_comm]
  rw [hconv] at hk1
  have hk2 : E ≤ (2 : ℝ≥0∞) ^ (((k : ℝ) + 1) * (β * θ)) := by
    have h := hk2.le
    rw [hconv] at h
    simpa using h
  have hlowk : (2 : ℝ≥0∞) ^ ((k : ℝ) * β) ≤ E ^ θ⁻¹ := by
    have h := ENNReal.rpow_le_rpow hk1 (inv_nonneg.2 hθ0.le)
    rw [← ENNReal.rpow_mul] at h
    convert h using 2
    field_simp
  have hsplit : (∑' j : ℤ, a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) =
      (∑' j : ℤ, if j ≤ k then a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β) else 0) +
      (∑' j : ℤ, if j ≤ k then 0 else a j * (2 : ℝ≥0∞) ^ ((j : ℝ) * β)) := by
    rw [← tsum_add]
    congr 1
    funext j
    split_ifs <;> simp
  rw [hsplit, add_mul]
  apply add_le_add
  · refine (tsum_dyadic_low_le a ha k).trans ?_
    rw [mul_comm]
    gcongr
  · exact tsum_dyadic_high_le hβ hθ a k hE0 hEt hk2

/-- For `β > 0`, the constant in `ENNReal.tsum_mul_two_rpow_le` is finite. -/
theorem _root_.ENNReal.inv_one_sub_two_rpow_add_two_rpow_ne_top {β θ : ℝ} (hβ : 0 < β) :
    (1 - (2 : ℝ≥0∞) ^ (-β))⁻¹ + (2 : ℝ≥0∞) ^ (β * (θ - 1)) ≠ ∞ := by
  apply ENNReal.add_ne_top.2
  refine ⟨ENNReal.inv_ne_top.2 ?_,
    ENNReal.rpow_ne_top_of_ne_zero (y := β * (θ - 1)) (by norm_num) (by norm_num)⟩
  have hlt : (2 : ℝ≥0∞) ^ (-β) < 1 := by
    have h := ENNReal.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) (show -β < 0 by linarith)
    simpa using h
  exact (tsub_pos_iff_lt.2 hlt).ne'

end
