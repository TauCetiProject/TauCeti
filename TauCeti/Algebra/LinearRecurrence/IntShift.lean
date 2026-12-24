/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Group.ForwardDiff.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Generalized eigenspaces of the shift on functions on `ℤ`

Let `R` be a commutative ring and let `T` be the shift `(T g) k = g (k + 1)` on `ℤ → R`, written
`LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)`. For a unit `c` the operator `T - c` is conjugate to
`c • Δ`, where `Δ` is the forward difference, by the substitution `g k = c ^ k * q k`. Hence
`(T - c) ^ m` is conjugate to `c ^ m • Δ ^ m`.
We use this to show that the functions `k ↦ P(k) * c ^ k` with `P` a polynomial lie in the
maximal generalized eigenspace of `T` for `c`, and that this space is strictly larger than the
eigenspace.

## Main results

* `TauCeti.funLeft_add_one_sub_smul_pow_apply`: the formula
  `((T - c) ^ m g) k = c ^ (k + m) * (Δ ^ m (j ↦ c ^ (-j) * g j)) k`.
* `Polynomial.eval_intCast_mul_zpow_mem_genEigenspace`: `(T - c) ^ n` annihilates
  `k ↦ P(↑k) * c ^ k` when the degree of `P` is less than `n`.
* `Polynomial.eval_intCast_mul_zpow_mem_maxGenEigenspace`: `k ↦ P(↑k) * c ^ k` lies in the
  maximal generalized eigenspace of `T` for `c`.
* `TauCeti.intCast_mul_zpow_notMem_eigenspace`: `k ↦ ↑k * c ^ k` is not an eigenvector of `T`.
* `TauCeti.eigenspace_lt_maxGenEigenspace_funLeft_add_one`: the eigenspace of `T` for `c` is
  strictly smaller than its maximal generalized eigenspace.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.1.
-/

public section

open Polynomial fwdDiff

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The operator `T - c` for the shift `T` on `ℤ → R` sends `g` to `k ↦ g (k + 1) - c * g k`. -/
theorem funLeft_add_one_sub_smul_apply (c : R) (g : ℤ → R) (k : ℤ) :
    (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1) - c • 1) g k = g (k + 1) - c * g k := by
  simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, LinearMap.smul_apply,
    one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- The powers of a unit `c` with exponents `k` and `-k` have the product `1`. -/
private theorem val_zpow_mul_val_zpow_neg (c : Rˣ) (k : ℤ) :
    ((c ^ k : Rˣ) : R) * ((c ^ (-k) : Rˣ) : R) = 1 := by
  rw [zpow_neg, Units.mul_inv]

/-- **Twisted difference formula.** For a unit `c`, the `m`-th power of `T - c`, where `T` is the
shift on `ℤ → R`, is `c ^ (k + m)` times the `m`-th forward difference of `j ↦ c ^ (-j) * g j`. -/
theorem funLeft_add_one_sub_smul_pow_apply (c : Rˣ) (m : ℕ) (g : ℤ → R) (k : ℤ) :
    ((LinearMap.funLeft R R (fun j : ℤ ↦ j + 1) - (c : R) • 1) ^ m) g k =
      ((c ^ (k + m) : Rˣ) : R) * (Δ_[1]^[m] (fun j : ℤ ↦ ((c ^ (-j) : Rˣ) : R) * g j)) k := by
  induction m generalizing g k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq, Nat.cast_zero,
      add_zero, ← mul_assoc, val_zpow_mul_val_zpow_neg, one_mul]
  | succ m ih =>
    have key : (fun j : ℤ ↦ ((c ^ (-j) : Rˣ) : R) *
        ((LinearMap.funLeft R R (fun j : ℤ ↦ j + 1) - (c : R) • 1) g) j) =
          (c : R) • Δ_[1] (fun j : ℤ ↦ ((c ^ (-j) : Rˣ) : R) * g j) := by
      funext j
      have hc : ((c ^ (-(j + 1)) : Rˣ) : R) * (c : R) = ((c ^ (-j) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add_one, neg_add, neg_add_cancel_right]
      simp only [funLeft_add_one_sub_smul_apply, fwdDiff, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(g (j + 1))) * hc
    rw [pow_succ, mul_apply_eq_comp, ih, key, fwdDiff_iter_const_smul]
    simp only [Function.iterate_succ_apply, Nat.cast_succ, ← add_assoc, zpow_add_one,
      Units.val_mul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The function `k ↦ ↑k * c ^ k` is not an eigenvector of the shift on `ℤ → R` for a unit `c`,
when `R` is nontrivial. -/
theorem intCast_mul_zpow_notMem_eigenspace [Nontrivial R] (c : Rˣ) :
    (fun k : ℤ ↦ (k : R) * ((c ^ k : Rˣ) : R)) ∉
      Module.End.eigenspace (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)) (c : R) := by
  intro h
  have h0 := congrFun (Module.End.mem_eigenspace_iff.mp h) 0
  simp [c.ne_zero] at h0

end TauCeti

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- A polynomial multiple of `c ^ k` lies in the generalized eigenspace of the shift on `ℤ → R`
for the unit `c`, of any exponent `n` exceeding the degree of the polynomial: the `n`-th power of
`T - c` annihilates `k ↦ P(k) * c ^ k` once `P.degree < n`. -/
theorem eval_intCast_mul_zpow_mem_genEigenspace {P : R[X]} (c : Rˣ) {n : ℕ} (hn : P.degree < n) :
    (fun k : ℤ ↦ P.eval (k : R) * ((c ^ k : Rˣ) : R)) ∈
      Module.End.genEigenspace (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)) (c : R) n := by
  by_cases hP : P = 0
  · simpa only [hP, eval_zero, zero_mul, Pi.zero_def] using (Module.End.genEigenspace
      (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)) (c : R) n).zero_mem
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  funext k
  rw [TauCeti.funLeft_add_one_sub_smul_pow_apply c]
  -- The factor `c ^ (-j)` cancels `c ^ j`, and the `n`-th difference of `P` is zero.
  have h1 : ∀ j : ℤ, ((c ^ (-j) : Rˣ) : R) * (P.eval (j : R) * ((c ^ j : Rˣ) : R)) =
      P.eval (j : R) := fun j ↦ by
    linear_combination (P.eval (j : R)) * TauCeti.val_zpow_mul_val_zpow_neg c j
  have h2 := TauCeti.fwdDiff_iter_comp_addMonoidHom (Int.castAddHom R) P.eval 1 n k
  simp only [Int.coe_castAddHom, Int.cast_one,
    fwdDiff_iter_eq_zero_of_degree_lt ((natDegree_lt_iff_degree_lt hP).2 hn),
    Pi.zero_apply] at h2
  simp only [h1, h2, mul_zero, Pi.zero_apply]

/-- A polynomial multiple of `c ^ k` lies in the maximal generalized eigenspace of the shift on
`ℤ → R` for the eigenvalue `c`, when `c` is a unit. -/
theorem eval_intCast_mul_zpow_mem_maxGenEigenspace (P : R[X]) (c : Rˣ) :
    (fun k : ℤ ↦ P.eval (k : R) * ((c ^ k : Rˣ) : R)) ∈
      Module.End.maxGenEigenspace (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)) (c : R) :=
  (Module.End.genEigenspace _ (c : R)).monotone le_top <|
    eval_intCast_mul_zpow_mem_genEigenspace c <|
      degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)

end Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- For a unit `c` of a nontrivial ring `R`, the eigenspace of the shift on `ℤ → R` for `c` is
strictly smaller than its maximal generalized eigenspace. -/
theorem eigenspace_lt_maxGenEigenspace_funLeft_add_one [Nontrivial R] (c : Rˣ) :
    Module.End.eigenspace (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)) (c : R) <
      Module.End.maxGenEigenspace (LinearMap.funLeft R R (fun j : ℤ ↦ j + 1)) (c : R) := by
  refine lt_of_le_of_ne Module.End.eigenspace_le_maxGenEigenspace fun h ↦ ?_
  apply intCast_mul_zpow_notMem_eigenspace c
  rw [h]
  simpa only [eval_X] using eval_intCast_mul_zpow_mem_maxGenEigenspace X c

end TauCeti
