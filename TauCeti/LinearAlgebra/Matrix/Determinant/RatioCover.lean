/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Perm

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.PermutationProducts

/-!
# Coordinate-ratio covers from powered permutation products

When every square array of points from a set has a collision of powered permutation products,
one can cover the set by loci with a fixed ratio between two coordinates. The bound on the
number of loci accounts for the number of permutations and the number of roots of each powered
ratio. This is the coordinate-ratio step of the determinant method for small points in the work of
W. M. Schmidt, *Heights of points on subvarieties of G_m^n*, Theorem 4, and E. Bombieri and
U. Zannier, *Algebraic points on subvarieties of G_m^n*, Theorem 1.
-/

public section

open Finset

namespace Set

/-- If every square array of rows from `S` has a collision between the `q`-th powers of two
products associated to distinct column permutations, then `S` is covered by at most `(n!)² q`
fixed coordinate-ratio loci, where `n` is the number of coordinates and `q > 0`. -/
theorem exists_finset_coordinate_eq_mul_cover_of_not_injective_perm_prod_pow
    {ι K : Type*} [Fintype ι] [CommRing K] [IsDomain K] (S : Set (ι → Kˣ)) {q : ℕ}
    (hq : 0 < q) (h : ∀ x : ι → ι → Kˣ, (∀ i, x i ∈ S) →
      ¬ Function.Injective (fun σ : Equiv.Perm ι ↦ ∏ i, (x i (σ i) : K) ^ q)) :
    ∃ C : Finset (ι × ι × K), #C ≤ (Fintype.card ι).factorial ^ 2 * q ∧
      (∀ c ∈ C, c.1 ≠ c.2.1) ∧
      ∀ x ∈ S, ∃ c ∈ C, (x c.1 : K) = c.2.2 * (x c.2.1 : K) := by
  let power (x : ι → Kˣ) : ι → Kˣ := fun j ↦ x j ^ q
  have hinj (y : ι → ι → Kˣ) (hy : ∀ i, y i ∈ power '' S) :
      ¬ Function.Injective (fun σ : Equiv.Perm ι ↦ ∏ i, y i (σ i)) := by
    choose x hx hxy using hy
    intro hy
    apply h x hx
    have hval : (fun σ : Equiv.Perm ι ↦ ∏ i, (x i (σ i) : K) ^ q) =
        Units.val ∘ fun σ : Equiv.Perm ι ↦ ∏ i, y i (σ i) := by
      funext σ
      simp [← hxy, power]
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
