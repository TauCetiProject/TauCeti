/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Data.Finsupp.ExponentVector
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import TauCeti.Data.Rat.NumDenDvd

/-!
# Lattice points in the convex hull of lattice points

Let `S` be a set of exponents `σ →₀ ℕ`, seen as points of the real vector space `σ → ℝ`. An
exponent `s` lies in the real convex hull of `S` exactly when some positive multiple `n • s` is a
sum of `n` elements of `S`, with repetitions allowed
(`TauCeti.exponentVector_mem_convexHull_image_iff`). So a condition on real convex combinations of
lattice points can be checked by integer arithmetic.
-/

public section

namespace TauCeti

variable {σ : Type*}

/-- A real convex combination of affinely independent exponents whose value is an exponent has
rational coefficients. -/
private theorem exists_rat_eq_of_affineIndependent {ι : Type*} [Fintype ι] {z : ι → σ →₀ ℕ}
    (hz : AffineIndependent ℝ fun i ↦ exponentVector (z i)) {w : ι → ℝ} (hw : ∑ i, w i = 1)
    {s : σ →₀ ℕ} (hs : ∑ i, w i • exponentVector (z i) = exponentVector s) :
    ∃ q : ι → ℚ, ∀ i, w i = q i := by
  -- Apply to the coefficients a `ℚ`-linear retraction `φ` of `ℚ ⊆ ℝ`: this preserves the two
  -- equations, which have only one solution.
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h ↦ by simpa using h)
  have hφq (q : ℚ) : φ q = q := by simpa using LinearMap.congr_fun hφ q
  have hφ1 : ∑ i, φ (w i) = 1 := by
    rw [← map_sum, hw]
    exact_mod_cast hφq 1
  refine ⟨fun i ↦ φ (w i), fun i ↦ sub_eq_zero.1 ?_⟩
  refine affineIndependent_iff.1 hz Finset.univ (fun i ↦ w i - φ (w i)) ?_ ?_ i
    (Finset.mem_univ i)
  · rw [Finset.sum_sub_distrib, hw, ← Rat.cast_sum, hφ1, Rat.cast_one, sub_self]
  · funext j
    have hj : ∑ i, w i * (z i j : ℝ) = s j := by simpa [Finset.sum_apply] using congrFun hs j
    have hj' : ∑ i, φ (w i) * (z i j : ℚ) = s j := by
      have h := congrArg φ hj
      rw [map_sum] at h
      calc ∑ i, φ (w i) * (z i j : ℚ) = ∑ i, φ (w i * (z i j : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm (w i), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
        _ = s j := by rw [h]; exact_mod_cast hφq (s j)
    have hj'' : ∑ i, (φ (w i) : ℝ) * (z i j : ℝ) = s j := by exact_mod_cast hj'
    simp [Finset.sum_apply, sub_mul, hj, hj'']

/-- An exponent `s` lies in the convex hull in `σ → ℝ` of a set `S` of exponents if and only if
`n • s` is a sum of `n` elements of `S` for some `n ≠ 0`. -/
theorem exponentVector_mem_convexHull_image_iff {S : Set (σ →₀ ℕ)} {s : σ →₀ ℕ} :
    exponentVector s ∈ convexHull ℝ (exponentVector '' S) ↔
      ∃ t : Multiset (σ →₀ ℕ), t ≠ 0 ∧ (∀ a ∈ t, a ∈ S) ∧ t.sum = t.card • s := by
  classical
  constructor
  · intro h
    obtain ⟨ι, _, y, w, hyS, hy, hw₀, hw₁, hws⟩ := eq_pos_convex_span_of_mem_convexHull h
    choose z hzS hzy using fun i ↦ hyS (Set.mem_range_self i)
    obtain rfl : (fun i ↦ exponentVector (z i)) = y := funext hzy
    obtain ⟨q, hq⟩ := exists_rat_eq_of_affineIndependent hy hw₁ hws
    -- Clear the denominators of the coefficients.
    obtain ⟨n, c, hn, hc⟩ := Finset.exists_nat_mul_eq_natCast Finset.univ (x := q) fun i _ ↦
      Rat.cast_nonneg.1 ((hw₀ i).le.trans_eq (hq i))
    have hcw (i) : (c i : ℝ) = n * w i := by
      rw [hq i]
      exact_mod_cast (hc i (Finset.mem_univ i)).symm
    have hcard : ∑ i, c i = n := by
      have : ((∑ i, c i : ℕ) : ℝ) = n := by
        rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ hcw i, ← Finset.mul_sum, hw₁, mul_one]
      exact_mod_cast this
    have hcard' : (∑ i, c i • ({z i} : Multiset (σ →₀ ℕ))).card = n := by simp [hcard]
    refine ⟨∑ i, c i • {z i}, fun h ↦ hn.ne' (by simpa [h] using hcard'.symm), fun a ha ↦ ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
      obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hi)
      exact hzS i
    · rw [hcard', ← exponentVector_inj, map_nsmul, ← hws, Multiset.sum_sum]
      simp [Multiset.sum_nsmul, map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, hcw, mul_smul,
        Finset.smul_sum]
  · rintro ⟨t, ht0, htS, hts⟩
    have hcard : (0 : ℝ) < t.card := by exact_mod_cast Multiset.card_pos.2 ht0
    have hs : exponentVector s =
        ∑ a ∈ t.toFinset, ((t.count a : ℝ) / t.card) • exponentVector a := by
      have h := congrArg exponentVector (hts.symm.trans (Finset.sum_multiset_count t))
      rw [map_nsmul, map_sum, ← Nat.cast_smul_eq_nsmul ℝ, ← eq_inv_smul_iff₀ hcard.ne'] at h
      rw [h, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_inv_mul]
    rw [hs]
    refine (convex_convexHull ℝ _).sum_mem (fun a _ ↦ by positivity) ?_ fun a ha ↦
      subset_convexHull ℝ _ (Set.mem_image_of_mem _ (htS a (Multiset.mem_toFinset.1 ha)))
    rw [← Finset.sum_div, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, div_self hcard.ne']

end TauCeti
