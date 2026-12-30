/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

/-!
# Examples for the hyperelliptic equation

* Three roots counted with multiplicity are not enough in
  `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval`, and squarefreeness cannot be dropped from
  `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval_of_squarefree`: the cubic `y² = x² (x - 1)` has
  the integral solutions `(t² + 1, t (t² + 1))` for `t ∈ ℤ`.
-/

public section

open IsDedekindDomain _root_.NumberField

namespace TauCeti.Examples.Hyperelliptic

variable {K : Type*} [Field K] [NumberField K]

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

end TauCeti.Examples.Hyperelliptic
