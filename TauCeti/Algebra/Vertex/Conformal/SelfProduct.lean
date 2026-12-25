/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import Mathlib.Algebra.Module.Rat
public import TauCeti.Algebra.Vertex.Module.Identities
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra

/-!
# Conformal self products and Virasoro relations

For a formal vertex algebra over a rational algebra, the prescribed nonnegative
self products of a state imply the Virasoro commutator on every weak module.
Applying this to the adjoint module gives the algebra's commutator. Conversely,
the full algebra commutator determines all nonnegative self products by its action
on the vacuum. The central-term normalization is c / 12. In particular, a vertex
operator algebra's conformal vector has the prescribed self products.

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

/-- The nonnegative self products of a state determine its Virasoro commutator
on any weak module. -/
theorem WeakModule.virasoro_of_self_product {A : FormalVertexAxioms R V}
    {M : Type*} [AddCommGroup M] [Module R M] (B : A.WeakModule M) (w : V) (c : R)
    (hself : ∀ j : ℕ, ((A.field w)[[j]]) w = if j = 0 then A.translation w else
      if j = 1 then (2 : R) • w else
        if j = 3 then (algebraMap ℚ R (1 / 2) * c) • A.vacuum else 0)
    (m n : ℤ) :
    ⁅(B.field w)[[m + 1]], (B.field w)[[n + 1]]⁆ =
      ((m : R) - n) • (B.field w)[[m + n + 1]] +
        (if m + n = 0 then
          (algebraMap ℚ R (1 / 12) * ((m : R) ^ 3 - m) * c) •
            (1 : Module.End R M) else 0) := by
  have hhigh (j : ℕ) (hj : 4 ≤ j) : ((A.field w)[[(j : ℤ)]]) w = 0 := by
    simpa only [ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
      ite_eq_right (show j ≠ 3 by omega)] using hself j
  have h0 : ((A.field w)[[0]]) w = A.translation w := by simpa using hself 0
  have h1 : ((A.field w)[[1]]) w = (2 : R) • w := by simpa using hself 1
  have h2 : ((A.field w)[[2]]) w = 0 := by simpa using hself 2
  have h3 : ((A.field w)[[3]]) w = (algebraMap ℚ R (1 / 2) * c) • A.vacuum := by
    simpa using hself 3
  rw [B.lie_ncoeff_field_eq_sum w w (m + 1) (n + 1) hhigh]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, h0, h1, h2, h3, Ring.choose_zero_right, Ring.choose_one_right,
    one_smul, zero_add, map_zero, map_smul, Pi.smul_apply, Pi.zero_apply]
  rw [show m + 1 + (n + 1) - (0 : ℤ) = m + n + 2 by omega,
    show m + 1 + (n + 1) - (1 : ℤ) = m + n + 1 by omega,
    show m + 1 + (n + 1) - (3 : ℤ) = m + n - 1 by omega,
    B.ncoeff_field_translation, B.ncoeff_field_vacuum]
  simp only [show m + n + 2 - 1 = m + n + 1 by omega,
    show m + n - 1 = -1 ↔ m + n = 0 by omega, smul_zero, add_zero,
    ← Int.cast_smul_eq_zsmul R, smul_smul, choose_three_half_mul,
    Int.cast_neg, Int.cast_add, Int.cast_ofNat]
  by_cases hmn : m + n = 0
  · simp only [hmn, ite_true]
    module
  · simp only [hmn, ite_false, smul_zero, add_zero]
    module

/-- The prescribed self products give the Virasoro relation on the algebra itself. -/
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
  let : Module ℚ V := Module.compHom _ (algebraMap ℚ R)
  have : HasUniqueDiv V := HasUniqueDiv.of_module_rat _
  have hself (j : ℕ) : ((A.field w)[[j]]) w = if j = 0 then A.translation w else
      if j = 1 then (2 : R) • w else
        if j = 3 then (algebraMap ℚ R (1 / 2) * c) • A.vacuum else 0 := by
    split_ifs with hj0 hj1 hj3
    · simpa [hj0] using h0
    · simpa [hj1] using h1
    · simpa [hj3] using h3
    · by_cases hj2 : j = 2
      · simpa [hj2] using h2
      · exact hhigh j (by omega)
  simpa only [adjointWeakModule_field] using
    A.adjointWeakModule.virasoro_of_self_product w c hself m n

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
    let : Module ℚ V := Module.compHom _ (algebraMap ℚ R)
    have : HasUniqueDiv V := HasUniqueDiv.of_module_rat _
    simpa only [adjointWeakModule_field] using
      A.adjointWeakModule.virasoro_of_self_product w c h m n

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

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- The nonnegative self products of the conformal vector: `ω_(0) ω = T ω`, `ω_(1) ω = 2 ω`,
`ω_(3) ω = (c / 2) 1`, and all others vanish. -/
theorem ncoeff_field_conformalVector_apply_conformalVector (j : ℕ) :
    ((A.field A.conformalVector)[[j]]) A.conformalVector =
      if j = 0 then A.translation A.conformalVector else
        if j = 1 then (2 : K) • A.conformalVector else
          if j = 3 then (A.centralCharge / 2) • A.vacuum else 0 := by
  rw [← FormalVertexAxioms.rat_half_mul]
  exact A.toFormalVertexAxioms.self_product_of_virasoro _ _ (fun m n ↦ by
    simpa only [eq_ratCast (algebraMap ℚ K), Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_inv, mul_one, one_div, div_eq_inv_mul] using A.virasoro m n) j

end TauCeti.VertexOperatorAlgebraAxioms
