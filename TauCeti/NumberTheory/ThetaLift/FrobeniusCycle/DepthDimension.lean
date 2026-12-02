/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import TauCeti.LinearAlgebra.Submodule.WeightedCoordinates
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DeepCost

/-!
# Summed dimensions of deep forms

The costly-monomial theorem bounds the dimension of each deep-translate space by the number
of sufficiently costly coordinates. Each monomial is then charged at most its cost across all
positive depths. The first moment of each coordinate is computed by permuting the rows of the
exponents; this bounds the total charge by the divisor constant times the number of exponents.

This is the dimension estimate `New.FrobeniusCycle.sum_finrank_deepForms_le` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/Depth.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/Depth.lean
-/

public section

open Finset Module

namespace TauCeti.FrobeniusCycle

/-- The sum of one coordinate exponent over all monomials of degree `n` in each letter is
`n` times the number of monomials divided by the number of rows. The identity is stated
without division. -/
theorem Exponent.mul_sum_apply_eq {N k n : ℕ} {b : Fin k} {s : ZMod N} :
    k * (∑ β : Exponent N k n, β.val (b, s)) = n * Fintype.card (Exponent N k n) := by
  classical
  have hrow (c : Fin k) :
      ∑ β : Exponent N k n, β.val (c, s) = ∑ β : Exponent N k n, β.val (b, s) := by
    let e := Equiv.swap b c
    let f (β : Exponent N k n) : Exponent N k n :=
      ⟨Finsupp.equivMapDomain (e.symm.prodCongr (Equiv.refl _)) β.val, fun t ↦ by
        simpa [Finsupp.equivMapDomain_apply] using
          (Equiv.sum_comp e (fun i ↦ β.val (i, t))).trans (β.property t)⟩
    have hf (β : Exponent N k n) (x : Fin k × ZMod N) : (f β).val x = β.val (e x.1, x.2) := by
      rcases x with ⟨i, t⟩
      simp [f, Finsupp.equivMapDomain_apply]
    have hinv : Function.Involutive f := fun β ↦ Exponent.ext fun x ↦ by simp [hf, e]
    simpa [hf, e] using (Equiv.sum_comp hinv.toPerm (fun β ↦ β.val (b, s)))
  calc
    _ = ∑ c : Fin k, ∑ β : Exponent N k n, β.val (c, s) := by simp [hrow]
    _ = ∑ β : Exponent N k n, ∑ c, β.val (c, s) := sum_comm
    _ = ∑ _β : Exponent N k n, n := sum_congr rfl fun β _ ↦ β.property s
    _ = _ := by simp [mul_comm]

/-- The sum of weighted degrees of all monomials of degree `n` in each letter is the sum of
the variable weights multiplied by the number of monomials and by `n / k`. -/
theorem Exponent.sum_weight_eq {N k n : ℕ} [NeZero N] (w : Fin k × ZMod N → ℝ) :
    ∑ β : Exponent N k n, Finsupp.weight w β.val =
      (n / (k : ℝ)) * Fintype.card (Exponent N k n) * ∑ x, w x := by
  classical
  have h (x : Fin k × ZMod N) : ∑ β : Exponent N k n, (β.val x : ℝ) =
      (n / (k : ℝ)) * Fintype.card (Exponent N k n) := by
    have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt x.1.isLt)
    have hh := Exponent.mul_sum_apply_eq (n := n) (b := x.1) (s := x.2)
    rw [div_mul_eq_mul_div, eq_div_iff hk.ne', mul_comm (∑ β : Exponent N k n, (β.val x : ℝ))]
    exact_mod_cast hh
  calc
    _ = ∑ β : Exponent N k n, ∑ x, (β.val x : ℝ) * w x := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, nsmul_eq_mul]
    _ = _ := by rw [sum_comm, mul_sum]; simp_rw [← sum_mul, h]

variable {W K : Type*} [CommRing W] [IsLocalRing W] {N : ℕ}

section CommRing

variable [CommRing K]

private noncomputable def deepVariableWeight (T : FrobeniusCycle W K N) (r : ℕ)
    (x : Fin k × ZMod N) : ℝ :=
  if T.IsDeep r x then
    if 2 * r ≤ (x.1 : ℕ) then ((T.P : ℝ) ^ (2 * r))⁻¹ else (T.P : ℝ)⁻¹
  else 0

private theorem card_deep_rows_lt_twice (T : FrobeniusCycle W K N) (r : ℕ) (s : ZMod N) :
    #{b : Fin k | T.IsDeep r (b, s) ∧ (b : ℕ) < 2 * r} ≤ r := by
  classical
  let S := (univ : Finset (Fin k)).filter fun b ↦ T.IsDeep r (b, s) ∧ (b : ℕ) < 2 * r
  let m := if T.isEven s then r else 0
  have hm (b : Fin k) (hb : b ∈ S) : m ≤ (b : ℕ) ∧ (b : ℕ) < m + r := by
    obtain ⟨hd, hlt⟩ := (mem_filter.mp hb).2
    rw [T.isDeep_iff] at hd
    rcases hd with ⟨he, h⟩ | ⟨he, h⟩
    · simpa [m, he, two_mul] using And.intro h hlt
    · simpa [m, he] using h
  calc
    _ = S.card := rfl
    _ ≤ (range r).card := card_le_card_of_injOn (fun b ↦ (b : ℕ) - m)
      (fun b hb ↦ mem_range.mpr (Nat.sub_lt_left_of_lt_add (hm b hb).1 (hm b hb).2))
      (fun b hb c hc he ↦ by
        apply Fin.ext
        have hb' := (hm b hb).1
        have hc' := (hm c hc).1
        exact (Nat.sub_add_cancel hb').symm.trans
          ((congrArg (· + m) he).trans (Nat.sub_add_cancel hc')))
    _ = r := card_range _

private theorem sum_deepVariableWeight_le (T : FrobeniusCycle W K N) (r : ℕ) (s : ZMod N) :
    ∑ b : Fin k, T.deepVariableWeight r (b, s) ≤
      k * ((T.P : ℝ) ^ (2 * r))⁻¹ + r * (T.P : ℝ)⁻¹ := by
  classical
  let p := ((T.P : ℝ) ^ (2 * r))⁻¹
  let q := (T.P : ℝ)⁻¹
  let S := (univ : Finset (Fin k)).filter fun b ↦ T.IsDeep r (b, s) ∧ (b : ℕ) < 2 * r
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h (b : Fin k) : T.deepVariableWeight r (b, s) ≤
      p + if T.IsDeep r (b, s) ∧ (b : ℕ) < 2 * r then q else 0 := by
    unfold deepVariableWeight
    by_cases hd : T.IsDeep r (b, s)
    · rw [ite_eq_left hd]
      by_cases hb : (b : ℕ) < 2 * r
      · rw [ite_eq_right (not_le_of_gt hb), ite_eq_left ⟨hd, hb⟩]
        exact le_add_of_nonneg_left hp
      · rw [ite_eq_left (le_of_not_gt hb), ite_eq_right (fun h ↦ hb h.2), add_zero]
    · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd h.1), add_zero]
      exact hp
  calc
    _ ≤ ∑ b : Fin k, (p + if T.IsDeep r (b, s) ∧ (b : ℕ) < 2 * r then q else 0) :=
      sum_le_sum fun b _ ↦ h b
    _ = k * p + S.card * q := by
      have hfilter :
          (∑ b : Fin k, if T.IsDeep r (b, s) ∧ (b : ℕ) < 2 * r then q else 0) = ∑ _ ∈ S, q :=
        (sum_filter ..).symm
      rw [sum_add_distrib, hfilter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : S.card ≤ r := T.card_deep_rows_lt_twice r s
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hq)

private theorem sum_deep_weight_le (T : FrobeniusCycle W K N) {k n : ℕ} (r : ℕ) :
    ∑ β : Exponent N k n, Finsupp.weight (T.deepVariableWeight r) β.val ≤
      T.divisorConstant k n r * Fintype.card (Exponent N k n) := by
  have := T.neZero
  by_cases hk : k = 0
  · subst k
    simpa [Exponent.sum_weight_eq] using mul_nonneg (T.divisorConstant_nonneg 0 n r)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Exponent N 0 n)))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have h : ∑ x : Fin k × ZMod N, T.deepVariableWeight r x ≤
      N * (k * ((T.P : ℝ) ^ (2 * r))⁻¹ + r * (T.P : ℝ)⁻¹) := by
    rw [Fintype.sum_prod_type_right]
    simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using
      sum_le_sum fun s (_ : s ∈ (univ : Finset (ZMod N))) ↦ T.sum_deepVariableWeight_le (k := k) r s
  have hr : (r : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) r)
  rw [Exponent.sum_weight_eq, T.divisorConstant_def]
  calc
    _ ≤ (n / (k : ℝ)) * Fintype.card (Exponent N k n) *
        (N * (k * ((T.P : ℝ) ^ (2 * r))⁻¹ + r ^ 2 * (T.P : ℝ)⁻¹)) := by
      gcongr
      exact h.trans (by gcongr)
    _ = _ := by field_simp [hk'.ne', (Nat.cast_pos.mpr T.P_pos : (0 : ℝ) < T.P).ne']

end CommRing

/-- The total dimension of the spaces of degree-`n` forms whose translates all have depth
at least `d`, summed over `1 ≤ d ≤ M`, is bounded by the divisor constant times the number
of monomials. The bound is uniform in `M`. -/
theorem sum_finrank_deep_forms_le [Field K] (T : FrobeniusCycle W K N) [CharP K T.p] {k n r : ℕ}
    (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, (finrank K (T.deepForms k n r (d + 1)) : ℝ)) ≤
      T.divisorConstant k n r * Fintype.card (Exponent N k n) := by
  let w (β : Exponent N k n) := Finsupp.weight (T.deepVariableWeight r) β.val
  have hrank := Submodule.sum_finrank_le_sum_of_exists_coord
    (fun d ↦ T.deepForms k n r d) (fun β ↦ ⌊w β⌋₊) M (by
      intro d _ F hF hne
      obtain ⟨β, hβ, hb⟩ := T.exists_le_weight_of_mem_deepForms hk hF hne
      have hcost : ((d + 1 : ℕ) : ℝ) ≤ w β := by
        dsimp only [w, deepVariableWeight]
        exact hb
      exact ⟨β, hβ, (Nat.le_floor_iff' (Nat.succ_ne_zero d)).mpr hcost⟩)
  calc
    _ ≤ ∑ β, (⌊w β⌋₊ : ℝ) := by exact_mod_cast hrank
    _ ≤ ∑ β, w β := sum_le_sum fun β _ ↦ Nat.floor_le (by
      have := T.neZero
      dsimp only [w]
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      refine sum_nonneg fun x _ ↦ nsmul_nonneg ?_ _
      rw [deepVariableWeight]
      split_ifs <;> positivity)
    _ ≤ _ := T.sum_deep_weight_le r

end TauCeti.FrobeniusCycle
