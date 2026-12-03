/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Module.Cardinality
public import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# A kernel in the algebraic tensor square of the p-adic integers

For a p-adic integer `a` whose image in `ℚ_[p]` is irrational, the tensor
`a ⊗ 1 - 1 ⊗ a` is nonzero in `ℤ_[p] ⊗[ℤ] ℤ_[p]`. Its image in
`ℚ_[p] ⊗[ℚ] ℚ_[p]` is nonzero by separation by a rational linear functional.
Multiplication kills this tensor, so multiplication is not an isomorphism onto
`ℤ_[p]`. This is the obstruction in the principal-unit factor when comparing
algebraic tensor products with multiplicative p-adic completions.

We use `TauCeti.tmul_one_add_smul_one_tmul_ne_zero` for the separation argument.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5, (10.8), for the local multiplicative completion.
-/

public section

open scoped TensorProduct

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- An irrational p-adic integer gives a nonzero antisymmetric tensor over `ℤ`. -/
theorem tmul_one_sub_one_tmul_ne_zero (a : ℤ_[p])
    (ha : (a : ℚ_[p]) ∉ Set.range (algebraMap ℚ ℚ_[p])) :
    a ⊗ₜ[ℤ] (1 : ℤ_[p]) - (1 : ℤ_[p]) ⊗ₜ[ℤ] a ≠ 0 := by
  let f := (Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toIntAlgHom
  let g := (Algebra.TensorProduct.mapOfCompatibleSMul ℚ ℤ ℤ ℚ_[p] ℚ_[p]).comp
    (Algebra.TensorProduct.map f f)
  have h := TauCeti.tmul_one_add_smul_one_tmul_ne_zero ha (-1 : ℚ)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  intro hz
  exact h (by simpa [g, f] using congrArg g hz)

/-- The unit ball contains a p-adic number outside the rational subfield. -/
theorem exists_coe_notMem_range_ratCast (p : ℕ) [Fact p.Prime] :
    ∃ a : ℤ_[p], (a : ℚ_[p]) ∉ Set.range (algebraMap ℚ ℚ_[p]) := by
  have hd := (Set.countable_range (algebraMap ℚ ℚ_[p])).dense_compl ℚ_[p]
  obtain ⟨a, hirr, ha⟩ := hd.exists_mem_open (U := Metric.ball (0 : ℚ_[p]) 1)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (show (0 : ℝ) < 1 by norm_num))
  exact ⟨⟨a, le_of_lt (by simpa using ha : ‖a‖ < 1)⟩, hirr⟩

/-- Multiplication on the algebraic tensor square of `ℤ_[p]` over `ℤ` is not injective. -/
theorem not_injective_lmul (p : ℕ) [Fact p.Prime] :
    ¬ Function.Injective (Algebra.TensorProduct.lmul' (S := ℤ_[p]) ℤ) := by
  obtain ⟨a, ha⟩ := exists_coe_notMem_range_ratCast p
  intro h
  exact tmul_one_sub_one_tmul_ne_zero a ha (h (by simp))

end PadicInt
