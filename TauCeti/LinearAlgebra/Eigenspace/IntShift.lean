/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Generalized eigenspaces of the shift on functions on `ℤ`

Let `E` be a field and let `T` be the shift `(T g) k = g (k + 1)` on `ℤ → E`, written
`LinearMap.funLeft E E (fun j : ℤ ↦ j + 1)`. For `c ≠ 0` the operator `(T - c) ^ m` is
conjugate to `c` times the `m`-th forward difference, by the substitution `g k = c ^ k * q k`.
We use this to show that the functions `k ↦ c ^ k * P(k)` with `P` a polynomial lie in the
maximal generalized eigenspace of `T` for `c`, and that this space is strictly larger than the
eigenspace.

## Main results

* `fwdDiff_iter_comp_intCast`: the iterated forward difference of `j ↦ f ↑j` on `ℤ` is the
  iterated forward difference of `f`, evaluated at `↑k`.
* `TauCeti.funLeft_add_one_sub_smul_pow_apply`: the formula
  `((T - c) ^ m g) k = c ^ (k + m) * (Δ ^ m (j ↦ c ^ (-j) * g j)) k`.
* `TauCeti.eval_intCast_mul_zpow_mem_maxGenEigenspace`: `k ↦ c ^ k * P(↑k)` lies in the maximal
  generalized eigenspace of `T` for `c`.
* `TauCeti.zpow_mul_intCast_notMem_eigenspace`: `k ↦ c ^ k * ↑k` is not an eigenvector of `T`.
* `TauCeti.eigenspace_lt_maxGenEigenspace_funLeft_add_one`: the eigenspace of `T` for `c` is
  strictly smaller than its maximal generalized eigenspace.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Section 4.1.
-/

public section

open Polynomial fwdDiff

/-- The iterated forward difference of the integer-indexed function `j ↦ f ↑j` at `k` is the
iterated forward difference of `f` at `↑k`. -/
theorem fwdDiff_iter_comp_intCast {R : Type*} [Ring R] (f : R → R) (m : ℕ) (k : ℤ) :
    (Δ_[1]^[m] (fun j : ℤ ↦ f (j : R))) k = (Δ_[1]^[m] f) (k : R) := by
  induction m generalizing k with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ m ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Int.cast_add, Int.cast_one]

namespace TauCeti

variable {E : Type*} [Field E]

/-- The operator `T - c` for the shift `T` on `ℤ → E` sends `g` to `k ↦ g (k + 1) - c * g k`. -/
theorem funLeft_add_one_sub_smul_apply (c : E) (g : ℤ → E) (k : ℤ) :
    (LinearMap.funLeft E E (fun j : ℤ ↦ j + 1) - c • 1) g k = g (k + 1) - c * g k := by
  simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, LinearMap.smul_apply,
    one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- **Twisted difference formula.** For `c ≠ 0`, the `m`-th power of `T - c`, where `T` is the
shift on `ℤ → E`, is `c ^ (k + m)` times the `m`-th forward difference of `j ↦ c ^ (-j) * g j`. -/
theorem funLeft_add_one_sub_smul_pow_apply (c : E) (hc : c ≠ 0) (m : ℕ) (g : ℤ → E) (k : ℤ) :
    ((LinearMap.funLeft E E (fun j : ℤ ↦ j + 1) - c • 1) ^ m) g k =
      c ^ (k + m) * (Δ_[1]^[m] (fun j : ℤ ↦ c ^ (-j) * g j)) k := by
  induction m generalizing g k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq, Nat.cast_zero,
      add_zero, zpow_neg]
    exact (mul_inv_cancel_left₀ (zpow_ne_zero k hc) (g k)).symm
  | succ m ih =>
    have key : (fun j : ℤ ↦ c ^ (-j) *
        ((LinearMap.funLeft E E (fun j : ℤ ↦ j + 1) - c • 1) g) j) =
          c • Δ_[1] (fun j : ℤ ↦ c ^ (-j) * g j) := by
      funext j
      have h1 : c ^ (-(j + 1)) = c ^ (-j) * c⁻¹ := by
        rw [neg_add, zpow_add₀ hc, zpow_neg_one]
      have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      simp only [funLeft_add_one_sub_smul_apply, fwdDiff, Pi.smul_apply, smul_eq_mul]
      rw [h1]
      linear_combination (-(c ^ (-j) * g (j + 1))) * hcc
    have e : k + ((m + 1 : ℕ) : ℤ) = (k + m) + 1 := by omega
    rw [pow_succ, mul_apply_eq_comp, ih, key, fwdDiff_iter_const_smul, Pi.smul_apply,
      Function.iterate_succ_apply, e, zpow_add_one₀ hc, smul_eq_mul]
    ring

variable (c : E) (hc : c ≠ 0)

include hc in
/-- A polynomial multiple of `c ^ k` lies in the maximal generalized eigenspace of the shift on
`ℤ → E` for the eigenvalue `c`, when `c ≠ 0`. -/
theorem eval_intCast_mul_zpow_mem_maxGenEigenspace (P : E[X]) :
    (fun k : ℤ ↦ c ^ k * P.eval (k : E)) ∈
      Module.End.maxGenEigenspace (LinearMap.funLeft E E (fun j : ℤ ↦ j + 1)) c := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨P.natDegree + 1, funext fun k ↦ ?_⟩
  rw [funLeft_add_one_sub_smul_pow_apply c hc]
  have h1 : ∀ j : ℤ, c ^ (-j) * (c ^ j * P.eval (j : E)) = P.eval (j : E) := fun j ↦ by
    rw [← mul_assoc, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, one_mul]
  have h2 := fwdDiff_iter_comp_intCast P.eval (P.natDegree + 1) k
  rw [P.fwdDiff_iter_degree_add_one_eq_zero] at h2
  simp only [h1, h2, Pi.zero_apply, mul_zero]

include hc in
/-- The function `k ↦ c ^ k * k` is not an eigenvector of the shift on `ℤ → E` for `c`, when
`c ≠ 0`. -/
theorem zpow_mul_intCast_notMem_eigenspace :
    (fun k : ℤ ↦ c ^ k * (k : E)) ∉
      Module.End.eigenspace (LinearMap.funLeft E E (fun j : ℤ ↦ j + 1)) c := by
  intro h
  have h0 := congrFun (Module.End.mem_eigenspace_iff.mp h) 0
  simp only [LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul, zero_add, zpow_one,
    Int.cast_one, mul_one, Int.cast_zero, mul_zero, zpow_zero] at h0
  exact hc h0

include hc in
/-- For `c ≠ 0`, the eigenspace of the shift on `ℤ → E` for `c` is strictly smaller than its
maximal generalized eigenspace. -/
theorem eigenspace_lt_maxGenEigenspace_funLeft_add_one :
    Module.End.eigenspace (LinearMap.funLeft E E (fun j : ℤ ↦ j + 1)) c <
      Module.End.maxGenEigenspace (LinearMap.funLeft E E (fun j : ℤ ↦ j + 1)) c := by
  refine lt_of_le_of_ne Module.End.eigenspace_le_maxGenEigenspace fun h ↦ ?_
  apply zpow_mul_intCast_notMem_eigenspace c hc
  rw [h]
  simpa only [eval_X] using eval_intCast_mul_zpow_mem_maxGenEigenspace c hc X

end TauCeti
