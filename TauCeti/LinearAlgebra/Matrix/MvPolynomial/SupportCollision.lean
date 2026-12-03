/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.PermutationProducts

/-!
# Coordinate-ratio covers from collisions of determinant monomials

The support monomials of the generic determinant are the products along column permutations.
If, on every square matrix of rows from a set of unit-valued points, two distinct support
monomials have equal `q`-th powers, the points lie in boundedly many loci with a fixed ratio of
two coordinates. Within each locus one coordinate is then determined by the others.

This is the intersection step of the determinant method for small points, as in
W. M. Schmidt, *Heights of points on subvarieties of G_m^n*, Theorem 4, and the determinant
construction of E. Bombieri and U. Zannier, *Algebraic points on subvarieties of G_m^n*,
Theorem 1.

## Main results

* `Matrix.not_injective_perm_prod_pow_of_det_support_collision`: a collision of two support
  monomials after a `q`-th power makes the powered permutation products non-injective.
* `Set.exists_finset_coordinate_eq_mul_cover_of_div_pow_eq_cover`: a finite cover by loci
  `(x i / x j) ^ q = u` refines to a cover by loci `x i = b * x j`.
* `Set.exists_finset_coordinate_eq_mul_cover_of_det_support_collision`: the resulting cover by
  at most `(n!)² q` coordinate-ratio loci.
-/

public section

open Finset MvPolynomial

namespace Matrix

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]

/-- If two distinct support monomials of the generic determinant have equal `q`-th powers at
`x`, then the `q`-th powers of the permutation products of `x` do not determine the
permutation. -/
theorem not_injective_perm_prod_pow_of_det_support_collision (x : ι → ι → M) {q : ℕ}
    {a b : (ι × ι) →₀ ℕ} (ha : a ∈ (mvPolynomialX ι ι ℤ).det.support)
    (hb : b ∈ (mvPolynomialX ι ι ℤ).det.support) (hab : a ≠ b)
    (hpow : (a.prod fun ij e ↦ x ij.1 ij.2 ^ e) ^ q = (b.prod fun ij e ↦ x ij.1 ij.2 ^ e) ^ q) :
    ¬ Function.Injective (fun σ : Equiv.Perm ι ↦ ∏ i, x i (σ i) ^ q) := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_mem_support_det_mvPolynomialX ha
  obtain ⟨τ, rfl⟩ := exists_perm_of_mem_support_det_mvPolynomialX hb
  have eval (ρ : Equiv.Perm ι) :
      ((∑ i, Finsupp.single (i, ρ i) 1 : (ι × ι) →₀ ℕ).prod fun ij e ↦ x ij.1 ij.2 ^ e) =
        ∏ i, x i (ρ i) := by
    rw [← Finsupp.prod_finsetSum_index (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _]
    simp [Finsupp.prod_single_index]
  rw [eval, eval, ← prod_pow, ← prod_pow] at hpow
  exact fun hinj ↦ hab (by rw [hinj hpow])

end Matrix

namespace Set

variable {ι K : Type*} [CommRing K] [IsDomain K]

/-- For `q > 0`, a cover of `S` by finitely many loci `(x i / x j) ^ q = u` with `i ≠ j` refines
to a cover by at most `q` times as many loci `x i = b * x j` with `i ≠ j`, since each `u` has at
most `q` roots of order `q`. -/
theorem exists_finset_coordinate_eq_mul_cover_of_div_pow_eq_cover (S : Set (ι → Kˣ)) {q : ℕ}
    (hq : 0 < q) (B : Finset (ι × ι × Kˣ)) (hne : ∀ t ∈ B, t.1 ≠ t.2.1)
    (hcov : ∀ x ∈ S, ∃ t ∈ B, (x t.1 / x t.2.1) ^ q = t.2.2) :
    ∃ C : Finset (ι × ι × K), #C ≤ #B * q ∧ (∀ c ∈ C, c.1 ≠ c.2.1) ∧
      ∀ x ∈ S, ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K) := by
  classical
  let roots (t : ι × ι × Kˣ) : Finset (ι × ι × K) :=
    (Polynomial.nthRootsFinset q (t.2.2 : K)).image fun z ↦ (t.1, t.2.1, z)
  refine ⟨B.biUnion roots, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ t ∈ B, #(roots t) := card_biUnion_le
      _ ≤ ∑ _t ∈ B, q := sum_le_sum fun t _ ↦ card_image_le.trans <| by
        rw [Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      _ = #B * q := by simp
  · intro c hc
    obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hct
    exact hne t ht
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := hcov x hx
    refine ⟨(t.1, t.2.1, ((x t.1 / x t.2.1 : Kˣ) : K)),
      Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ ?_⟩, ?_⟩
    · exact (Polynomial.mem_nthRootsFinset hq _).2 (by rw [← Units.val_pow_eq_pow_val, hxt])
    · rw [← Units.val_mul, div_mul_cancel]

/-- Suppose that for any square matrix of rows from `S`, two distinct support monomials of
the generic determinant have equal `q`-th powers at that matrix. Then `S` is covered by
at most `(n!)² q` loci in which one coordinate is a constant multiple of another, where `n` is
the number of coordinates. -/
theorem exists_finset_coordinate_eq_mul_cover_of_det_support_collision [Fintype ι]
    [DecidableEq ι] (S : Set (ι → Kˣ)) {q : ℕ} (hq : 0 < q)
    (h : ∀ x : ι → ι → Kˣ, (∀ i, x i ∈ S) →
      ∃ a ∈ (Matrix.mvPolynomialX ι ι ℤ).det.support,
        ∃ b ∈ (Matrix.mvPolynomialX ι ι ℤ).det.support, a ≠ b ∧
          (a.prod fun ij e ↦ (x ij.1 ij.2 : K) ^ e) ^ q =
            (b.prod fun ij e ↦ (x ij.1 ij.2 : K) ^ e) ^ q) :
    ∃ C : Finset (ι × ι × K), #C ≤ (Fintype.card ι).factorial ^ 2 * q ∧
      (∀ c ∈ C, c.1 ≠ c.2.1) ∧
      ∀ x ∈ S, ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K) := by
  let power (x : ι → Kˣ) : ι → Kˣ := fun j ↦ x j ^ q
  have hinj (y : ι → ι → Kˣ) (hy : ∀ i, y i ∈ power '' S) :
      ¬ Function.Injective (fun σ : Equiv.Perm ι ↦ ∏ i, y i (σ i)) := by
    choose x hx hxy using hy
    obtain ⟨a, ha, b, hb, hab, hpow⟩ := h x hx
    have hval : (fun σ : Equiv.Perm ι ↦ ∏ i, (x i (σ i) : K) ^ q) =
        Units.val ∘ fun σ : Equiv.Perm ι ↦ ∏ i, y i (σ i) := by
      funext σ
      simp [← hxy, power]
    intro hy
    refine Matrix.not_injective_perm_prod_pow_of_det_support_collision
      (fun i j ↦ (x i j : K)) ha hb hab hpow ?_
    rw [hval]
    exact Units.val_injective.comp hy
  obtain ⟨B, hB, hne, hcov⟩ :=
    (power '' S).exists_finset_div_eq_cover_of_not_injective_perm_prod hinj
  obtain ⟨C, hC, hCne, hCcov⟩ := S.exists_finset_coordinate_eq_mul_cover_of_div_pow_eq_cover hq
    B hne fun x hx ↦ by
      obtain ⟨t, ht, hxt⟩ := hcov (power x) (mem_image_of_mem power hx)
      exact ⟨t, ht, (div_pow _ _ _).trans hxt⟩
  exact ⟨C, hC.trans (Nat.mul_le_mul_right q hB), hCne, hCcov⟩

end Set
