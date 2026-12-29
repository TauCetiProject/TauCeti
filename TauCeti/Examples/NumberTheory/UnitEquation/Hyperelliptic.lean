/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.FieldTheory.Separable
import TauCeti.NumberTheory.UnitEquation.Hyperelliptic

/-!
# Examples for the hyperelliptic equation

* **Mordell's equation** `y² = x³ + k` with `k ≠ 0` has only finitely many `S`-integral solutions
  over every number field and for every finite `S`: the case of the squarefree polynomial `X³ + k`
  of `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval_of_squarefree`.
* The roots of `f` in `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval` have to be of odd
  multiplicity: `y² = x² (x - 1)` has the integral solutions `(t² + 1, t (t² + 1))` for `t ∈ ℤ`.
-/

public section

open IsDedekindDomain Polynomial _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Mordell's equation** `y² = x³ + k` with `k ≠ 0` has only finitely many solutions over
a number field with `x` an `S`-integer. -/
theorem finite_setOf_sq_eq_cube_add (S : Finset (HeightOneSpectrum (𝓞 K))) {k : K} (hk : k ≠ 0) :
    {p : K × K | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      p.2 ^ 2 = p.1 ^ 3 + k}.Finite := by
  have hsq : Squarefree (X ^ 3 + C k : K[X]) := by
    simpa using (separable_X_pow_sub_C (-k) (n := 3) (by norm_num) (neg_ne_zero.mpr hk)).squarefree
  simpa using finite_setOf_mul_sq_eq_eval_of_squarefree S hsq
    (natDegree_X_pow_add_C (n := 3) (r := k)).ge one_ne_zero

/-- The equation `y² = x² (x - 1)`, whose right-hand side has only one root of odd multiplicity, has
infinitely many integral solutions over every number field. -/
theorem infinite_setOf_sq_eq_sq_mul_sub_one (S : Set (HeightOneSpectrum (𝓞 K))) :
    {p : K × K | p.1 ∈ S.integer K ∧ p.2 ∈ S.integer K ∧
      p.2 ^ 2 = p.1 ^ 2 * (p.1 - 1)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℤ ↦ ((t : K) ^ 2 + 1, (t : K) * ((t : K) ^ 2 + 1))) (fun s t hst ↦ ?_)
    fun t ↦ ⟨add_mem (pow_mem (intCast_mem _ t) 2) (one_mem _),
      mul_mem (intCast_mem _ t) (add_mem (pow_mem (intCast_mem _ t) 2) (one_mem _)), by ring⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hst
  dsimp only at h₁ h₂
  have ht : (t : K) ^ 2 + 1 ≠ 0 := by
    exact_mod_cast (by positivity : t ^ 2 + 1 ≠ 0)
  rw [h₁] at h₂
  exact_mod_cast mul_right_cancel₀ ht h₂

end TauCeti.NumberField
