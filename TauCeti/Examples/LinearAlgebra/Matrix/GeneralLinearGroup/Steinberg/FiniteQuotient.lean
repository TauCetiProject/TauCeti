/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.NormNum.Prime
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.FiniteField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.FiniteQuotient

/-!
# Checks for `K₂` of finite semisimple rings and relative `K₁` of the integers

* `K₂(ℤ/6)` and `K₂(M₂(𝔽₃))` are trivial: neither ring is a field, but both are finite semisimple.
* `K₁(ℤ, 5ℤ)` is trivial, while `K₁(ℤ, 2ℤ)` is not, because `-1 ≡ 1 mod 2`.
* The matrix `!![6, 5; 25, 21]` has determinant one and is congruent to the identity modulo `5`, so
  its stable class is a product of conjugates of elementary matrices with parameters in `5ℤ`.
-/

open TauCeti TauCeti.StableGeneralLinearGroup

/-- `K₂(ℤ/6)` is trivial. -/
example : Subsingleton (AlgebraicK2 (ZMod 6)) :=
  have h6 : Squarefree (2 * 3) := (Nat.squarefree_mul (by norm_num)).2
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have : IsReduced (ZMod 6) := isReduced_zmod.2 (.inl h6)
  have := IsArtinianRing.isSemisimpleRing_of_isReduced (ZMod 6)
  inferInstance

/-- `K₂(M₂(𝔽₃))` is trivial. -/
example : Subsingleton (AlgebraicK2 (Matrix (Fin 2) (Fin 2) (ZMod 3))) :=
  inferInstance

/-- The relative group `K₁(ℤ, 5ℤ)` is trivial. -/
example : Subsingleton (idealAlgebraicK1 (Ideal.span {((5 : ℕ) : ℤ)}).toTwoSided) :=
  (subsingleton_idealAlgebraicK1_int_iff Nat.prime_five.squarefree).2 (by norm_num)

/-- The relative group `K₁(ℤ, 2ℤ)` is not trivial. -/
example : ¬ Subsingleton (idealAlgebraicK1 (Ideal.span {((2 : ℕ) : ℤ)}).toTwoSided) :=
  (subsingleton_idealAlgebraicK1_int_iff Nat.prime_two.squarefree).not.2 (by norm_num)

/-- The stable class of a matrix of determinant one congruent to the identity modulo `5` lies in
`E_∞(ℤ, 5ℤ)`. -/
example : of ℤ 2 ⟨!![6, 5; 25, 21], !![21, -5; -25, 6], by decide, by decide⟩ ∈
    relativeElementarySubgroup (Ideal.span {((5 : ℕ) : ℤ)}).toTwoSided := by
  rw [of_mem_relativeElementarySubgroup_iff_of_specialIdealAlgebraicK1_eq_bot
    (specialIdealAlgebraicK1_int_eq_bot Nat.prime_five.squarefree)]
  refine ⟨fun i j ↦ ?_, Units.ext (by simp [Matrix.det_fin_two])⟩
  rw [Ideal.mem_toTwoSided, Ideal.mem_span_singleton]
  fin_cases i <;> fin_cases j <;> norm_num
