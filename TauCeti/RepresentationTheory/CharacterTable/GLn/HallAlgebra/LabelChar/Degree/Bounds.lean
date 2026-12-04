/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Closed-form degree, positivity, and Plancherel bounds for `labelChar`

Building on `TauCeti.HallAlgebra.toClassFunction_labelChar_one_mul_prod`, this file studies the
degree `Ξ_c(1) = ((labelChar T c).toClassFunction n).val 1` for a finite field `k`, an extension
`K / k`, a multiplicative character `T : MulChar K ℂ`, a polynomial `c : k[X]`, and a finite
index type `n`.

Assuming `c ≠ 0`, `(c.map (algebraMap k K)).Splits`, and `Fintype.card n = c.natDegree`, we derive
the closed-form rational formula for `Ξ_c(1)`, prove that `Ξ_c(1)` is a strictly positive real
number, specialize to Green's cuspidal degree formula `∏_{i < |n| - 1} (q ^ (i + 1) - 1)` when `c`
is irreducible, and establish the degree and Plancherel-weight lower bounds
`(1 - |n| / q) / q ^ |n| ≤ (Ξ_c(1)).re ^ 2 / |GL_n(k)|`. Without the nonzero or matching-dimension
assumptions, `toClassFunction_labelChar_one_im` still shows that `Ξ_c(1)` has zero imaginary part
whenever `c` splits over `K`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. AMS 80 (1955), 402–447.
* Adapted from `New.labelChar_degree_bounds` in `src/Lib/LocalGL/Green/TauFunctions.lean` of
  grh-lean (https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial UniqueFactorizationMonoid Finset

namespace TauCeti.HallAlgebra

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

open scoped Classical in
/-- The degree denominator `∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1)` is strictly positive. -/
theorem prod_map_pow_natDegree_sub_one_pos (c : k[X]) :
    0 < ((normalizedFactors c).map fun P ↦ (Nat.card k : ℝ) ^ P.natDegree - 1).prod := by
  have hq : (1 : ℝ) < Nat.card k := Nat.one_lt_cast.mpr Finite.one_lt_card
  refine Multiset.prod_pos fun z hz ↦ ?_
  rcases Multiset.mem_map.mp hz with ⟨P, hP, rfl⟩
  exact sub_pos.mpr (one_lt_pow₀ hq (irreducible_of_normalized_factor P hP).natDegree_pos.ne')

/-- Finite-product Bernoulli-type estimate used in the Plancherel-weight lower bound:
for `1 ≤ q` and `r : ℕ`, `(q - r) * q ^ r * q ^ r.choose 2 ≤ q * ∏_{i < r} (q ^ (i + 1) - 1)`. -/
theorem sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one {q : ℝ} (hq : 1 ≤ q) (r : ℕ) :
    (q - (r : ℝ)) * q ^ r * q ^ r.choose 2 ≤ q * ∏ i ∈ range r, (q ^ (i + 1) - 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hstep : (q - ((m : ℝ) + 1)) * q ^ (m + 1) ≤ (q - (m : ℝ)) * (q ^ (m + 1) - 1) := by
      linarith only [le_self_pow₀ hq m.add_one_ne_zero, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hfac : 0 ≤ q ^ (m + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ hq)
    rw [Nat.cast_succ, prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right]
    calc (q - ((m : ℝ) + 1)) * q ^ (m + 1) * q ^ (m + m.choose 2)
        = (q - ((m : ℝ) + 1)) * q ^ (m + 1) * (q ^ m.choose 2 * q ^ m) := by rw [pow_add]; ring
      _ ≤ (q - (m : ℝ)) * (q ^ (m + 1) - 1) * (q ^ m.choose 2 * q ^ m) := by gcongr
      _ = (q - (m : ℝ)) * q ^ m * q ^ m.choose 2 * (q ^ (m + 1) - 1) := by ring
      _ ≤ q * (∏ i ∈ range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1) := by gcongr
      _ = q * ((∏ i ∈ range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1)) := by ring

section Degree

variable (T : MulChar K ℂ) {c : k[X]} (hc : c ≠ 0) (hsplits : (c.map (algebraMap k K)).Splits)
  {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = c.natDegree)
include hc hsplits hn

open scoped Classical in
/-- Closed-form complex formula for the degree `Ξ_c(1)` of `labelChar T c` on `GL_n(k)`. -/
theorem toClassFunction_labelChar_one_eq_div :
    ((labelChar T c).toClassFunction n).val 1 =
      (∏ i ∈ range (Fintype.card n), ((Nat.card k : ℂ) ^ (i + 1) - 1)) /
        ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod := by
  have hden : ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod ≠ 0 := by
    have hcast :
        ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod =
          ((((normalizedFactors c).map
            fun P ↦ (Nat.card k : ℝ) ^ P.natDegree - 1).prod : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, map_multiset_prod, Multiset.map_map]
      simp
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (prod_map_pow_natDegree_sub_one_pos (k := k) c).ne'
  exact eq_div_of_mul_eq hden (toClassFunction_labelChar_one_mul_prod T hc hsplits hn)

open scoped Classical in
/-- The degree `Ξ_c(1)` is the complex coercion of an explicit positive real ratio. -/
theorem toClassFunction_labelChar_one_eq_ofReal :
    ((labelChar T c).toClassFunction n).val 1 =
      (((∏ i ∈ range (Fintype.card n), ((Nat.card k : ℝ) ^ (i + 1) - 1)) /
        ((normalizedFactors c).map fun P ↦ (Nat.card k : ℝ) ^ P.natDegree - 1).prod : ℝ) : ℂ) := by
  rw [toClassFunction_labelChar_one_eq_div T hc hsplits hn, Complex.ofReal_div, Complex.ofReal_prod,
    ← Complex.coe_algebraMap, map_multiset_prod, Multiset.map_map]
  simp

/-- The degree `Ξ_c(1)` of `labelChar T c` on `GL_n(k)` has strictly positive real part. -/
theorem toClassFunction_labelChar_one_re_pos :
    0 < (((labelChar T c).toClassFunction n).val 1).re := by
  classical
  rw [toClassFunction_labelChar_one_eq_ofReal T hc hsplits hn, Complex.ofReal_re]
  have hq : (1 : ℝ) < Nat.card k := Nat.one_lt_cast.mpr Finite.one_lt_card
  exact div_pos (prod_pos fun i _ ↦ sub_pos.mpr (one_lt_pow₀ hq i.succ_ne_zero))
    (prod_map_pow_natDegree_sub_one_pos (k := k) c)

/-- Degree lower bound: `(∏_{i < |n|} (|k| ^ (i + 1) - 1)) / |k| ^ |n| ≤ (Ξ_c(1)).re`. -/
theorem div_pow_le_toClassFunction_labelChar_one_re :
    (∏ i ∈ range (Fintype.card n), ((Nat.card k : ℝ) ^ (i + 1) - 1)) /
        (Nat.card k : ℝ) ^ Fintype.card n ≤
      (((labelChar T c).toClassFunction n).val 1).re := by
  classical
  rw [toClassFunction_labelChar_one_eq_ofReal T hc hsplits hn, Complex.ofReal_re]
  have hq : (1 : ℝ) < Nat.card k := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hden_le :
      ((normalizedFactors c).map fun P ↦ (Nat.card k : ℝ) ^ P.natDegree - 1).prod ≤
        (Nat.card k : ℝ) ^ Fintype.card n := by
    calc ((normalizedFactors c).map fun P ↦ (Nat.card k : ℝ) ^ P.natDegree - 1).prod
        ≤ ((normalizedFactors c).map fun P ↦ (Nat.card k : ℝ) ^ P.natDegree).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun P _ ↦ sub_nonneg.mpr (one_le_pow₀ hq.le))
            (fun P _ ↦ sub_le_self _ zero_le_one)
      _ = (Nat.card k : ℝ) ^ ((normalizedFactors c).map natDegree).sum := by
          induction normalizedFactors c using Multiset.induction_on <;> simp_all [pow_add]
      _ = (Nat.card k : ℝ) ^ Fintype.card n := by
          rw [sum_natDegree_normalizedFactors, ← hn]
  exact div_le_div_of_nonneg_left (prod_nonneg fun i _ ↦ sub_nonneg.mpr (one_le_pow₀ hq.le))
    (prod_map_pow_natDegree_sub_one_pos (k := k) c) hden_le

/-- Plancherel-weight lower bound: `(1 - |n| / |k|) / |k| ^ |n| ≤ (Ξ_c(1)).re ^ 2 / |GL_n(k)|`. -/
theorem one_sub_div_div_pow_le_toClassFunction_labelChar_one_re_sq_div_natCard_GL :
    (1 - (Fintype.card n : ℝ) / (Nat.card k : ℝ)) / (Nat.card k : ℝ) ^ Fintype.card n ≤
      (((labelChar T c).toClassFunction n).val 1).re ^ 2 / (Nat.card (GL n k) : ℝ) := by
  set r : ℕ := Fintype.card n
  set q : ℝ := (Nat.card k : ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq
  have hN_pos : 0 < ∏ i ∈ range r, (q ^ (i + 1) - 1) :=
    prod_pos fun i _ ↦ sub_pos.mpr (one_lt_pow₀ hq i.succ_ne_zero)
  have hGL : (Nat.card (GL n k) : ℝ) = q ^ r.choose 2 * ∏ i ∈ range r, (q ^ (i + 1) - 1) := by
    rw [natCard_GL]
    push_cast [q, r]
    exact congrArg _ (prod_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_one])
  have hlow : (1 - (r : ℝ) / q) / q ^ r ≤
      ((∏ i ∈ range r, (q ^ (i + 1) - 1)) / q ^ r) ^ 2 / (Nat.card (GL n k) : ℝ) := by
    set N := ∏ i ∈ range r, (q ^ (i + 1) - 1)
    rw [hGL, div_pow, div_div, div_le_div_iff₀ (pow_pos hq0 r) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (sub_mul_pow_mul_pow_choose_le_mul_prod_pow_sub_one hq.le r)
      (mul_nonneg (pow_nonneg hq0.le r) hN_pos.le)
    have h1 : (1 - (r : ℝ) / q) * ((q ^ r) ^ 2 * (q ^ r.choose 2 * N)) =
        (q - (r : ℝ)) * q ^ r * q ^ r.choose 2 * (q ^ r * N) / q := by field_simp [hq0.ne']
    have h2 : N ^ 2 * q ^ r = (q * N) * (q ^ r * N) / q := by field_simp [hq0.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hmul hq0.le
  exact hlow.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_pow_le_toClassFunction_labelChar_one_re T hc hsplits hn) 2) (Nat.cast_nonneg _))

end Degree

/-- For any polynomial `c` splitting over `K` and any finite index type `n`, the degree `Ξ_c(1)` of
`labelChar T c` on `GL_n(k)` has zero imaginary part. -/
@[simp]
theorem toClassFunction_labelChar_one_im (T : MulChar K ℂ) {c : k[X]}
    (hsplits : (c.map (algebraMap k K)).Splits) {n : Type*} [Fintype n] [DecidableEq n] :
    (((labelChar T c).toClassFunction n).val 1).im = 0 := by
  by_cases hc : c = 0
  · simp [hc, toClassFunction_apply]
  · by_cases hn : Fintype.card n = c.natDegree
    · rw [toClassFunction_labelChar_one_eq_ofReal T hc hsplits hn, Complex.ofReal_im]
    · rw [toClassFunction_apply, labelChar_eq_zero_of_dim_ne]
      · simp
      · simpa [SimilarityClass.dim_ofEnd, Module.finrank_fintype_fun_eq_card] using hn

/-- **Green's cuspidal degree formula**: for an irreducible polynomial `P ∈ k[X]` splitting over `K`
and `|n| = deg P`, `Ξ_P(1) = ∏_{i < |n| - 1} (|k| ^ (i + 1) - 1)`. -/
theorem toClassFunction_labelChar_one_of_irreducible (T : MulChar K ℂ) {P : k[X]}
    (hP : Irreducible P) (hsplits : (P.map (algebraMap k K)).Splits)
    {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = P.natDegree) :
    ((labelChar T P).toClassFunction n).val 1 =
      ∏ i ∈ range (Fintype.card n - 1), ((Nat.card k : ℂ) ^ (i + 1) - 1) := by
  classical
  have hpos : 0 < Fintype.card n := hn ▸ hP.natDegree_pos
  have hne : (Nat.card k : ℂ) ^ Fintype.card n - 1 ≠ 0 := sub_ne_zero.mpr <| by
    exact_mod_cast (one_lt_pow₀ (Nat.one_lt_cast.mpr (Finite.one_lt_card (α := k)) : (1 : ℝ) < _)
      hpos.ne').ne'
  rw [toClassFunction_labelChar_one_eq_div T hP.ne_zero hsplits hn,
    normalizedFactors_irreducible hP, Multiset.map_singleton, Multiset.prod_singleton,
    natDegree_normalize, ← hn]
  conv_lhs => rw [← Nat.sub_add_cancel hpos, prod_range_succ, Nat.sub_add_cancel hpos]
  exact mul_div_cancel_right₀ _ hne

end TauCeti.HallAlgebra
