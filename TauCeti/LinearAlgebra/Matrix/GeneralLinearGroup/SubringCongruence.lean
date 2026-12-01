/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Congruence subgroups of `GL_n` attached to a subring and a unit

Let `R` be a commutative ring, `𝒪 ⊆ R` a subring and `g` a unit of `R`. The invertible matrices
`γ ∈ GL_n(R)` that are integral over `𝒪`, in the sense that `γ` and `γ⁻¹` lie in the matrix
subring `𝒪.matrix` (so `γ` lies in the units `(𝒪.matrix).toSubmonoid.units` of that subring), and
that are congruent to `1` modulo `g`, in the sense that `g⁻¹ (γ - 1)` lies in `𝒪.matrix`, form a
subgroup `TauCeti.subringCongruenceSubgroup n 𝒪 g` of `GL_n(R)`. The unit `g` need not lie in `𝒪`.
For the finite adeles `R` of a number field, the integral finite adeles `𝒪` and a finite idele `g`
that is integral (lies in `𝒪`), these are the principal congruence subgroups of `GL_n` of level
`g`; intersected with a unitary group they are the principal congruence levels of algebraic
modular forms.

## Main definitions

* `TauCeti.subringCongruenceSubgroup n 𝒪 g`: the subgroup of `GL_n(R)` described above.

## Main results

* `Subring.mem_matrix`: membership in the matrix subring `𝒪.matrix` is entrywise membership.
* `TauCeti.mem_subringCongruenceSubgroup`: membership in terms of the matrix subring `𝒪.matrix`.
-/

public section

open Matrix

namespace Subring

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [NonAssocRing R] {S : Subring R}

/-- A matrix lies in the matrix subring `S.matrix` exactly when all its entries lie in `S`. -/
theorem mem_matrix {M : Matrix n n R} : M ∈ S.matrix ↔ ∀ i j, M i j ∈ S :=
  .rfl

end Subring

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {𝒪 : Subring R}

variable (n 𝒪) in
/-- The **congruence subgroup of `GL_n` of level `g` over a subring `𝒪`**: the invertible matrices
`γ` such that `γ` and `γ⁻¹` lie in the matrix subring `𝒪.matrix`, and such that `g⁻¹ (γ - 1)` lies
in `𝒪.matrix`. -/
def subringCongruenceSubgroup (g : Rˣ) : Subgroup (GL n R) where
  carrier := {γ | γ ∈ (𝒪.matrix (n := n)).toSubmonoid.units ∧
    ((g⁻¹ : Rˣ) : R) • ((γ : Matrix n n R) - 1) ∈ 𝒪.matrix}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    -- `x y - 1 = (x - 1) y + (y - 1)`.
    have h : (x : Matrix n n R) * y - 1 =
        ((x : Matrix n n R) - 1) * y + ((y : Matrix n n R) - 1) := by
      simp only [sub_mul, Matrix.one_mul]
      abel
    simp only [Units.val_mul, h, smul_add, ← Matrix.smul_mul]
    exact add_mem
      (mul_mem hx.2 (Subring.mem_toSubmonoid.1 ((Submonoid.mem_units_iff _ _).1 hy.1).1)) hy.2
  inv_mem' {x} hx := by
    refine ⟨inv_mem hx.1, ?_⟩
    -- `x⁻¹ - 1 = -x⁻¹ (x - 1)`.
    have h : ((x⁻¹ : GL n R) : Matrix n n R) - 1 =
        -(((x⁻¹ : GL n R) : Matrix n n R) * ((x : Matrix n n R) - 1)) := by
      rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]
    simp only [h, smul_neg, ← Matrix.mul_smul]
    exact neg_mem
      (mul_mem (Subring.mem_toSubmonoid.1 ((Submonoid.mem_units_iff _ _).1 hx.1).2) hx.2)

/-- Membership in the congruence subgroup of level `g` over `𝒪`, in terms of the matrix subring
`𝒪.matrix`. -/
@[simp]
theorem mem_subringCongruenceSubgroup {g : Rˣ} {γ : GL n R} :
    γ ∈ subringCongruenceSubgroup n 𝒪 g ↔ (γ : Matrix n n R) ∈ 𝒪.matrix ∧
      ((γ⁻¹ : GL n R) : Matrix n n R) ∈ 𝒪.matrix ∧
      ((g⁻¹ : Rˣ) : R) • ((γ : Matrix n n R) - 1) ∈ 𝒪.matrix :=
  -- Membership in the subgroup is membership in its carrier.
  (and_congr_left' ((Submonoid.mem_units_iff _ _).trans
    (and_congr Subring.mem_toSubmonoid Subring.mem_toSubmonoid))).trans and_assoc

end TauCeti
