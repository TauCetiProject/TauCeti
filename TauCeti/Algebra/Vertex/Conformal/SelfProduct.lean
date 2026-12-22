/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import Mathlib.Algebra.Module.Rat
public import TauCeti.Algebra.Vertex.Borcherds.Basic
public import TauCeti.RingTheory.Binomial

/-!
# Conformal self products and Virasoro relations

For a formal vertex algebra over a rational algebra, the prescribed nonnegative
self products of a state imply the Virasoro commutator for every pair of integer
modes. Conversely, the full integer commutator determines all nonnegative self
products by its action on the vacuum. The central-term normalization is c / 12.

The mode convention and central term agree with Kac, Introduction to vertex
algebras, Poisson vertex algebras, and integrable Hamiltonian PDE,
arXiv:1512.00821v2 (2017), Corollary 3.2, Definition 3.2 and Example 4.1,
pages 18–19 and 26. The extension to a commutative rational algebra is proved
here. The displays (2.16) and Remark 3.4(a) have a normalization ambiguity;
they are not used as premises for the coefficient normalization.
-/

public section
noncomputable section
open scoped VertexOperator
namespace TauCeti.FormalVertexAxioms
open TauCeti VertexOperator

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

private theorem choose_three_half_mul (m : ℤ) (c : R) :
    ((Ring.choose (m + 1) 3 : ℤ) : R) * (algebraMap ℚ R (1 / 2) * c) =
      algebraMap ℚ R (1 / 12) * ((m : R) ^ 3 - m) * c := by
  rw [TauCeti.Ring.intCast_choose_add_one_three]
  have hc : algebraMap ℚ R (1 / 6) * algebraMap ℚ R (1 / 2) =
      algebraMap ℚ R (1 / 12) := by
    rw [← map_mul]
    congr 1
    norm_num
  calc
    _ = (algebraMap ℚ R (1 / 6) * algebraMap ℚ R (1 / 2)) *
        ((m : R) ^ 3 - m) * c := by ring
    _ = _ := by rw [hc]

/-- Borcherds reduces the specified self OPE to its three surviving commutator terms. -/
private theorem lie_ncoeff_conformal_eq_terms (A : FormalVertexAxioms R V) (w : V) (c : R)
    (h0 : ((A.field w)[[0]]) w = A.translation w)
    (h1 : ((A.field w)[[1]]) w = (2 : R) • w)
    (h2 : ((A.field w)[[2]]) w = 0)
    (h3 : ((A.field w)[[3]]) w = (algebraMap ℚ R (1 / 2) * c) • A.vacuum)
    (hhigh : ∀ j : ℕ, 4 ≤ j → ((A.field w)[[j]]) w = 0) (m n : ℤ) :
    ⁅(A.field w)[[m + 1]], (A.field w)[[n + 1]]⁆ =
      (-(m + n + 2)) • (A.field w)[[m + n + 1]] +
        (m + 1) • ((2 : R) • (A.field w)[[m + n + 1]]) +
        Ring.choose (m + 1) 3 • ((algebraMap ℚ R (1 / 2) * c) •
          (if m + n = 0 then 1 else (0 : Module.End R V))) := by
  let : Module ℚ V := Module.compHom _ (algebraMap ℚ R)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat _
  rw [A.lie_ncoeff_field_eq_sum w w (m + 1) (n + 1) (N := 4) hhigh]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, h0, h1, h2, h3, Ring.choose_zero_right, Ring.choose_one_right,
    one_smul, zero_add, map_zero, map_smul, Pi.smul_apply, Pi.zero_apply]
  have hi0 : m + 1 + (n + 1) - (0 : ℤ) = m + n + 2 := by omega
  have hi1 : m + 1 + (n + 1) - (1 : ℤ) = m + n + 1 := by omega
  have hi3 : m + 1 + (n + 1) - (3 : ℤ) = m + n - 1 := by omega
  rw [hi0, hi1, hi3, A.ncoeff_field_translation, A.ncoeff_field_vacuum]
  simp only [show m + n + 2 - 1 = m + n + 1 by omega,
    show m + n - 1 = -1 ↔ m + n = 0 by omega, smul_zero, add_zero]

/-- The prescribed self OPE gives the Virasoro relation for all integer modes and all states. -/
theorem virasoro_of_self_product (A : FormalVertexAxioms R V) (w : V) (c : R)
    (h0 : ((A.field w)[[0]]) w = A.translation w)
    (h1 : ((A.field w)[[1]]) w = (2 : R) • w)
    (h2 : ((A.field w)[[2]]) w = 0)
    (h3 : ((A.field w)[[3]]) w = (algebraMap ℚ R (1 / 2) * c) • A.vacuum)
    (hhigh : ∀ j : ℕ, 4 ≤ j → ((A.field w)[[j]]) w = 0) (m n : ℤ) :
    ⁅(A.field w)[[m + 1]], (A.field w)[[n + 1]]⁆ =
      ((m : R) - n) • (A.field w)[[m + n + 1]] +
        (if m + n = 0 then
          (algebraMap ℚ R (1 / 12) * ((m : R) ^ 3 - m) * c) •
            (1 : Module.End R V) else 0) := by
  rw [lie_ncoeff_conformal_eq_terms A w c h0 h1 h2 h3 hhigh]
  simp only [← Int.cast_smul_eq_zsmul R, smul_smul, choose_three_half_mul,
    Int.cast_neg, Int.cast_add, Int.cast_ofNat]
  by_cases hmn : m + n = 0
  · simp only [hmn, ite_true]
    module
  · simp only [hmn, ite_false, smul_zero, add_zero]
    module

end TauCeti.FormalVertexAxioms

open scoped VertexOperator
namespace TauCeti.FormalVertexAxioms
open TauCeti VertexOperator
variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

private theorem vacuum_consequence (A : FormalVertexAxioms R V) (w : V) (c : R)
    (hVir : ∀ m n : ℤ, ⁅(A.field w)[[m + 1]], (A.field w)[[n + 1]]⁆ =
      ((m : R) - n) • (A.field w)[[m + n + 1]] +
        (if m + n = 0 then
          (algebraMap ℚ R (1 / 12) * ((m : R) ^ 3 - m) * c) •
            (1 : Module.End R V) else 0)) (j : ℕ) :
    ((A.field w)[[j]]) w = ((j : R) + 1) • ((A.field w)[[(j : ℤ) - 2]]) A.vacuum +
      (if (j : ℤ) - 3 = 0 then
        (algebraMap ℚ R (1 / 12) * (((j : R) - 1) ^ 3 - ((j : R) - 1)) * c) •
          A.vacuum else 0) := by
  have h := LinearMap.congr_fun (hVir ((j : ℤ) - 1) (-2)) A.vacuum
  have hj : (j : ℤ) - 1 + 1 = j := by omega
  have hsum : (j : ℤ) - 1 + -2 + 1 = (j : ℤ) - 2 := by omega
  have hcentral : (j : ℤ) - 1 + -2 = (j : ℤ) - 3 := by omega
  rw [hj, hsum, hcentral] at h
  have hc : (j : R) - 1 - (-2 : R) = (j : R) + 1 := by ring
  split_ifs at h ⊢ with hjc <;>
    simpa only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      A.ncoeff_field_apply_vacuum_of_nonneg w j (by omega),
      A.ncoeff_neg_one_field_apply_vacuum, map_zero, sub_zero,
      show (-2 : ℤ) + 1 = -1 by norm_num, Int.cast_sub, Int.cast_neg,
      Int.cast_ofNat, Int.cast_one, Int.cast_natCast, hc, one_apply_eq_self,
      zero_smul, add_zero] using h

/-- All nonnegative self products are recovered from the full integer Virasoro relation. -/
theorem self_product_of_virasoro (A : FormalVertexAxioms R V) (w : V) (c : R)
    (hVir : ∀ m n : ℤ, ⁅(A.field w)[[m + 1]], (A.field w)[[n + 1]]⁆ =
      ((m : R) - n) • (A.field w)[[m + n + 1]] +
        (if m + n = 0 then
          (algebraMap ℚ R (1 / 12) * ((m : R) ^ 3 - m) * c) •
            (1 : Module.End R V) else 0)) (j : ℕ) :
    ((A.field w)[[j]]) w = if j = 0 then A.translation w else
      if j = 1 then (2 : R) • w else
        if j = 3 then (algebraMap ℚ R (1 / 2) * c) • A.vacuum else 0 := by
  have h := vacuum_consequence A w c hVir j
  by_cases h0 : j = 0
  · subst j
    simpa [A.translation_apply] using h
  by_cases h1 : j = 1
  · subst j
    have ht : (1 : R) + 1 = 2 := by ring
    simpa [ht] using h
  by_cases h2 : j = 2
  · subst j
    simpa using h
  by_cases h3 : j = 3
  · subst j
    have he : algebraMap ℚ R (1 / 12) * (6 : R) =
        algebraMap ℚ R (1 / 2) := by
      have ht := congrArg (algebraMap ℚ R)
        (by norm_num : (1 / 12 : ℚ) * 6 = 1 / 2)
      simpa only [map_mul, map_sub, map_pow, map_ofNat, map_one] using ht
    norm_num at h he
    rw [he] at h
    simpa using h
  have hj : (j : ℤ) - 3 ≠ 0 := by omega
  have hz := A.ncoeff_field_apply_vacuum_of_nonneg w ((j : ℤ) - 2) (by omega)
  rw [ite_eq_right hj, hz, smul_zero, add_zero] at h
  simpa only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h3] using h

/-- Complete conformal self products characterize all integer Virasoro operator relations. -/
theorem virasoro_iff_self_product (A : FormalVertexAxioms R V) (w : V) (c : R) :
    (∀ m n : ℤ, ⁅(A.field w)[[m + 1]], (A.field w)[[n + 1]]⁆ =
      ((m : R) - n) • (A.field w)[[m + n + 1]] +
        (if m + n = 0 then
          (algebraMap ℚ R (1 / 12) * ((m : R) ^ 3 - m) * c) •
            (1 : Module.End R V) else 0)) ↔
    ∀ j : ℕ, ((A.field w)[[j]]) w = if j = 0 then A.translation w else
      if j = 1 then (2 : R) • w else
        if j = 3 then (algebraMap ℚ R (1 / 2) * c) • A.vacuum else 0 := by
  constructor
  · exact fun h j => self_product_of_virasoro A w c h j
  · intro h m n
    apply TauCeti.FormalVertexAxioms.virasoro_of_self_product A w c
    · simpa using h 0
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3
    · intro j hj
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h3 : j ≠ 3 := by omega
      simpa only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h3] using h j

end TauCeti.FormalVertexAxioms


public section
namespace TauCeti.FormalVertexAxioms
open scoped VertexOperator
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private theorem rat_half_mul (c : K) : algebraMap ℚ K (1 / 2) * c = c / 2 := by
  rw [eq_ratCast (algebraMap ℚ K), Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  simp only [div_eq_mul_inv, one_mul]
  exact mul_comm _ _

/-- Full conformal self products give the native graded constructor's Virasoro normal form. -/
theorem lie_ncoeff_conformal_eq_of_self_product (A : FormalVertexAxioms K V) (w : V) (c : K)
    (hself : ∀ j : ℕ, ((A.field w)[[j]]) w = if j = 0 then A.translation w else
      if j = 1 then (2 : K) • w else if j = 3 then (c / 2) • A.vacuum else 0)
    (m n : ℤ) :
    ⁅(A.field w)[[m + 1]], (A.field w)[[n + 1]]⁆ =
      ((m : K) - n) • (A.field w)[[m + n + 1]] +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * c) •
          (1 : Module.End K V) else 0) := by
  have h := (virasoro_iff_self_product A w c).mpr
    (by intro j; rw [rat_half_mul]; exact hself j) m n
  have hcoeff : algebraMap ℚ K (1 / 12) * ((m : K) ^ 3 - m) * c =
      ((m : K) ^ 3 - m) / 12 * c := by
    rw [eq_ratCast (algebraMap ℚ K), Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    simp only [div_eq_mul_inv, one_mul]
    ring
  rwa [hcoeff] at h

end TauCeti.FormalVertexAxioms
