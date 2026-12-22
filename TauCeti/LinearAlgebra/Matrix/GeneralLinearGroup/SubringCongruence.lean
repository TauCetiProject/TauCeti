/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Data.Matrix.Basic

/-!
# Congruence subgroups of `GL_n` attached to a subring and a scalar

Let `R` be a commutative ring, `𝒪 ⊆ R` a subring and `c : R` a scalar. The invertible matrices
`γ ∈ GL_n(R)` that are invertible over `𝒪`, in the sense that every entry of `γ` and of `γ⁻¹` lies
in `𝒪` (so `γ` lies in the units `(𝒪.matrix).toSubmonoid.units` of the matrix subring
`𝒪.matrix`), and such that every entry of `c • (γ - 1)` lies in `𝒪`, form a subgroup
`TauCeti.subringCongruenceSubgroup n 𝒪 c` of `GL_n(R)`. The scalar `c` need not lie in `𝒪` or be a
unit. For a unit `g : Rˣ`, passing `c = (g⁻¹ : Rˣ)` gives the matrices congruent to `1` modulo `g`;
for the finite adeles `R` of a number field, the integral finite adeles `𝒪` and an integral finite
idele `g`, these are the principal congruence subgroups of `GL_n` of level `g`, and intersected
with a unitary group they are the principal congruence levels of algebraic modular forms.

## Main definitions

* `TauCeti.subringCongruenceSubgroup n 𝒪 c`: the subgroup of `GL_n(R)` described above.

## Main results

* `TauCeti.mem_subringCongruenceSubgroup`: membership in terms of the matrix subring `𝒪.matrix`.
* `TauCeti.inv_mul_mul_mem_subringCongruenceSubgroup`: for a unit `u` and `g` with
  `u • 𝒪ⁿ ⊆ g 𝒪ⁿ ⊆ 𝒪ⁿ`, conjugation by `g` carries the congruence subgroup cut out by `u⁻¹ ^ 2`
  into the one cut out by `u⁻¹`.

## References

`TauCeti.inv_mul_mul_mem_subringCongruenceSubgroup` is the matrix calculation in
`New.Rows.DividedLattice.reduceAt_conj_eq_one` in
`src/New/OneLift/ComparisonOperator/GluedLattices.lean` of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
Apache 2.0, descending from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {𝒪 : Subring R}

variable (n 𝒪) in
/-- The **congruence subgroup of `GL_n` cut out by a scalar `c` over a subring `𝒪`**: the
invertible matrices `γ` such that `γ` and `γ⁻¹` lie in the matrix subring `𝒪.matrix`, and such that
`c • (γ - 1)` lies in `𝒪.matrix`. -/
def subringCongruenceSubgroup (c : R) : Subgroup (GL n R) where
  carrier := {γ | γ ∈ (𝒪.matrix (n := n)).toSubmonoid.units ∧
    c • ((γ : Matrix n n R) - 1) ∈ 𝒪.matrix}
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

/-- Membership in the congruence subgroup cut out by `c` over `𝒪`, in terms of the matrix subring
`𝒪.matrix`. -/
@[simp]
theorem mem_subringCongruenceSubgroup {c : R} {γ : GL n R} :
    γ ∈ subringCongruenceSubgroup n 𝒪 c ↔ (γ : Matrix n n R) ∈ 𝒪.matrix ∧
      ((γ⁻¹ : GL n R) : Matrix n n R) ∈ 𝒪.matrix ∧
      c • ((γ : Matrix n n R) - 1) ∈ 𝒪.matrix :=
  -- Membership in the subgroup is membership in its carrier.
  (and_congr_left' ((Submonoid.mem_units_iff _ _).trans
    (and_congr Subring.mem_toSubmonoid Subring.mem_toSubmonoid))).trans and_assoc

/-- **Conjugation divides congruences.** Let `u` be a unit and let `g` be invertible with `g` and
`u • g⁻¹` over `𝒪`, that is, `u • 𝒪ⁿ ⊆ g 𝒪ⁿ ⊆ 𝒪ⁿ`. If `x ≡ 1` modulo `u ^ 2` then `g⁻¹ x g ≡ 1`
modulo `u`. -/
theorem inv_mul_mul_mem_subringCongruenceSubgroup {u : Rˣ} {g : GL n R}
    (hg : (g : Matrix n n R) ∈ 𝒪.matrix)
    (hg' : (u : R) • ((g⁻¹ : GL n R) : Matrix n n R) ∈ 𝒪.matrix) {x : GL n R}
    (hx : x ∈ subringCongruenceSubgroup n 𝒪 ((u⁻¹ ^ 2 : Rˣ) : R)) :
    g⁻¹ * x * g ∈ subringCongruenceSubgroup n 𝒪 ((u⁻¹ : Rˣ) : R) := by
  -- For `y ≡ 1` modulo `u ^ 2`, `u⁻¹ • (g⁻¹ y g - 1)` is the product of `u • g⁻¹`,
  -- `u⁻² • (y - 1)` and `g`, all over `𝒪`; then `g⁻¹ y g = u • (u⁻¹ • (g⁻¹ y g - 1)) + 1`.
  have key {y : GL n R} (hy : ((u⁻¹ ^ 2 : Rˣ) : R) • ((y : Matrix n n R) - 1) ∈ 𝒪.matrix) :
      ((u⁻¹ : Rˣ) : R) • (((g⁻¹ * y * g : GL n R) : Matrix n n R) - 1) ∈ 𝒪.matrix ∧
        ((g⁻¹ * y * g : GL n R) : Matrix n n R) ∈ 𝒪.matrix := by
    have h_one : ((g⁻¹ : GL n R) : Matrix n n R) * (g : Matrix n n R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h_scalar : (u : R) * ((u⁻¹ ^ 2 : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul, pow_two, ← mul_assoc, mul_inv_cancel, one_mul]
    have h_eq : ((u⁻¹ : Rˣ) : R) • (((g⁻¹ * y * g : GL n R) : Matrix n n R) - 1) =
        ((u : R) • ((g⁻¹ : GL n R) : Matrix n n R)) *
          (((u⁻¹ ^ 2 : Rˣ) : R) • ((y : Matrix n n R) - 1)) * (g : Matrix n n R) := by
      rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h_one, h_scalar]
    have h₁ : ((u⁻¹ : Rˣ) : R) • (((g⁻¹ * y * g : GL n R) : Matrix n n R) - 1) ∈ 𝒪.matrix := by
      rw [h_eq]
      exact mul_mem (mul_mem hg' hy) hg
    -- `u • 1 = (u • g⁻¹) g` lies over `𝒪`, hence so does `u • (u⁻¹ • (g⁻¹ y g - 1))`.
    have h₂ := mul_mem (mul_mem hg' hg) h₁
    rw [Matrix.smul_mul, h_one, Matrix.smul_mul, Matrix.one_mul] at h₂
    refine ⟨h₁, ?_⟩
    have h := add_mem h₂ (one_mem (𝒪.matrix (n := n)))
    rwa [smul_smul, Units.mul_inv, one_smul, sub_add_cancel] at h
  have hx' := (mem_subringCongruenceSubgroup.1 hx).2.2
  have hx_inv := (mem_subringCongruenceSubgroup.1 (inv_mem hx)).2.2
  refine mem_subringCongruenceSubgroup.2 ⟨(key hx').2, ?_, (key hx').1⟩
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  exact (key hx_inv).2

end TauCeti
