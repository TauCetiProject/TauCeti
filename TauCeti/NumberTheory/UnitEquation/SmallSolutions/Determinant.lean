/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.PermutationProducts

/-!
# Coordinate-ratio covers from determinant monomials

The generic integer determinant vanishes on matrices of points from a homogeneous
hyperplane. An affine hyperplane is included by adjoining the constant coordinate one.
If the support monomials of this determinant collide after taking a positive power on
every such matrix, the points lie in boundedly many loci with a fixed ratio of two
coordinates. Within each locus one coordinate is then determined by the others.

This uses the determinant method for small points, as in W. M. Schmidt,
*Heights of points on subvarieties of G_m^n*, Theorem 4, and the determinant
construction of E. Bombieri and U. Zannier, *Algebraic points on subvarieties of
G_m^n*, Theorem 1.
-/

public section

open Finset MvPolynomial

namespace TauCeti

/-- The generic integer determinant vanishes at the augmented rows of any family of
solutions to a common affine unit equation. Its columns are the constant one followed by
the coordinates of the solutions. -/
theorem aeval_det_mvPolynomialX_eq_zero_of_sum_mul_eq_one {n : ℕ} {K : Type*}
    [CommRing K] (a : Fin n → K) (x : Fin (n + 1) → Fin n → K)
    (hx : ∀ j, ∑ i, a i * x j i = 1) :
    aeval (fun ij : Fin (n + 1) × Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ K) 1 (x ij.1) ij.2)
      (Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℤ).det = 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun j ↦ Fin.cons 1 (x j)
  have hmap : (aeval (fun ij : Fin (n + 1) × Fin (n + 1) ↦
      Fin.cons (α := fun _ ↦ K) 1 (x ij.1) ij.2)).mapMatrix
      (Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℤ) = A := by
    simpa only [A, Matrix.of_apply] using Matrix.mvPolynomialX_mapMatrix_aeval ℤ A
  rw [AlgHom.map_det, hmap]
  let c : Fin (n + 1) → K := Fin.cons 0 a
  have hcol : (fun j ↦ ∑ i, c i • A j i) = fun j ↦ A j 0 := by
    funext j
    simpa [A, c, Fin.sum_univ_succ, smul_eq_mul] using hx j
  simpa only [hcol, Matrix.updateCol_eq_self, c, Fin.cons_zero, zero_smul] using
    Matrix.det_updateCol_sum A 0 c

end TauCeti

namespace Set

variable {n : ℕ} {K : Type*} [CommRing K]

private theorem prod_pow_eq_of_det_support_collision (x : Fin n → Fin n → Kˣ)
    {q : ℕ} {a b : (Fin n × Fin n) →₀ ℕ}
    (ha : a ∈ (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det.support)
    (hb : b ∈ (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det.support) (hab : a ≠ b)
    (hpow : (a.prod fun ij e ↦ (x ij.1 ij.2 : K) ^ e) ^ q =
      (b.prod fun ij e ↦ (x ij.1 ij.2 : K) ^ e) ^ q) :
    ¬ Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ ∏ i, (x i (σ i)) ^ q) := by
  obtain ⟨σ, hσ⟩ := Matrix.exists_perm_of_mem_support_det_mvPolynomialX ha
  obtain ⟨τ, hτ⟩ := Matrix.exists_perm_of_mem_support_det_mvPolynomialX hb
  have eval (c : (Fin n × Fin n) →₀ ℕ) (ρ : Equiv.Perm (Fin n))
      (hρ : c = ∑ i, Finsupp.single (i, ρ i) 1) :
      c.prod (fun ij e ↦ (x ij.1 ij.2 : K) ^ e) = ∏ i, (x i (ρ i) : K) := by
    let y : Fin n × Fin n → K := fun ij ↦ x ij.1 ij.2
    calc
      _ = aeval y (monomial c (1 : ℤ)) := by simp [aeval_monomial, y]
      _ = _ := by
        simp [hρ, monomial_sum_one, aeval_monomial, Finsupp.prod_single_index, y]
  rw [eval a σ hσ, eval b τ hτ] at hpow
  simp only [← Finset.prod_pow] at hpow
  intro hinj
  apply hab
  have hστ : σ = τ := hinj (Units.ext (by simpa only [Units.coe_prod, Units.val_pow_eq_pow_val]
    using hpow))
  rw [hσ, hτ, hστ]

/-- Suppose that for any square matrix of rows from `S`, two distinct support monomials of
the generic determinant have equal `q`-th powers at that matrix. Then `S` is covered by
at most `(n!)² q` loci in which one coordinate is a constant multiple of another. -/
theorem exists_finset_coordinate_eq_mul_cover_of_det_support_collision [IsDomain K]
    (S : Set (Fin n → Kˣ)) {q : ℕ} (hq : 0 < q)
    (h : ∀ x : Fin n → Fin n → Kˣ, (∀ i, x i ∈ S) →
      ∃ a ∈ (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det.support,
        ∃ b ∈ (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).det.support, a ≠ b ∧
          (a.prod fun ij e ↦ (x ij.1 ij.2 : K) ^ e) ^ q =
            (b.prod fun ij e ↦ (x ij.1 ij.2 : K) ^ e) ^ q) :
    ∃ C : Finset (Fin n × Fin n × K), #C ≤ n.factorial ^ 2 * q ∧
      (∀ c ∈ C, c.1 ≠ c.2.1) ∧
      ∀ x ∈ S, ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K) := by
  classical
  let power (x : Fin n → Kˣ) : Fin n → Kˣ := fun j ↦ x j ^ q
  have hinj (y : Fin n → Fin n → Kˣ) (hy : ∀ i, y i ∈ power '' S) :
      ¬ Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ ∏ i, y i (σ i)) := by
    choose x hx hxy using hy
    have hyx : y = fun i ↦ power (x i) := funext fun i ↦ (hxy i).symm
    rw [hyx]
    obtain ⟨a, ha, b, hb, hab, hpow⟩ := h x hx
    exact prod_pow_eq_of_det_support_collision x ha hb hab hpow
  obtain ⟨B, hB, hne, hcov⟩ :=
    (power '' S).exists_finset_div_eq_cover_of_not_injective_perm_prod hinj
  let p (t : Fin n × Fin n × Kˣ) : Polynomial K := Polynomial.X ^ q - Polynomial.C (t.2.2 : K)
  let roots (t : Fin n × Fin n × Kˣ) : Finset (Fin n × Fin n × K) :=
    (p t).roots.toFinset.image fun z ↦ (t.1, t.2.1, z)
  refine ⟨B.biUnion roots, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ t ∈ B, #(roots t) := card_biUnion_le
      _ ≤ ∑ _t ∈ B, q := sum_le_sum fun t _ ↦
        card_image_le.trans ((Multiset.toFinset_card_le _).trans
          (Polynomial.card_roots_X_pow_sub_C hq _))
      _ ≤ n.factorial ^ 2 * q := by simpa using Nat.mul_le_mul_right q hB
  · intro c hc
    obtain ⟨t, ht, hct⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hct
    exact hne t ht
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := hcov (power x) (mem_image_of_mem power hx)
    have hqxt : (x t.1 / x t.2.1) ^ q = t.2.2 :=
      (div_pow _ _ _).trans hxt
    let r := x t.1 / x t.2.1
    have hroot : (r : K) ∈ (p t).roots := by
      rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hq _)]
      simpa [p, r, Polynomial.IsRoot.def, sub_eq_zero] using
        congrArg Units.val hqxt
    refine ⟨(t.1, t.2.1, (r : K)), Finset.mem_biUnion.mpr
      ⟨t, ht, Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hroot)⟩, ?_⟩
    calc
      (x t.1 : K) = (↑(r * x t.2.1) : K) :=
        congrArg Units.val (div_mul_cancel (x t.1) (x t.2.1)).symm
      _ = _ := Units.val_mul _ _

end Set
