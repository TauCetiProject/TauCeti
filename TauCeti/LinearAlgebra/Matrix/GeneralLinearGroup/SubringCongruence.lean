/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Data.Matrix.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Congruence subgroups of `GL_n` attached to a subring and a unit

Let `R` be a commutative ring, `𝒪 ⊆ R` a subring and `g` a unit of `R`. The invertible matrices
`γ ∈ GL_n(R)` that are invertible over `𝒪`, in the sense that every entry of `γ` and of `γ⁻¹` lies
in `𝒪` (so `γ` lies in the units `(𝒪.matrix).toSubmonoid.units` of the matrix subring
`𝒪.matrix`), and that are congruent to `1` modulo `g`, in the sense that every entry of
`g⁻¹ (γ - 1)` lies in `𝒪`, form a
subgroup `TauCeti.subringCongruenceSubgroup n 𝒪 g` of `GL_n(R)`. The unit `g` need not lie in `𝒪`.
For the finite adeles `R` of a number field, the integral finite adeles `𝒪` and a finite idele `g`
that is integral (lies in `𝒪`), these are the principal congruence subgroups of `GL_n` of level
`g`; intersected with a unitary group they are the principal congruence levels of algebraic
modular forms.

## Main definitions

* `TauCeti.subringCongruenceSubgroup n 𝒪 g`: the subgroup of `GL_n(R)` described above.

## Main results

* `TauCeti.mem_subringCongruenceSubgroup`: membership in terms of the matrix subring `𝒪.matrix`.
* `TauCeti.mem_subringCongruenceSubgroup_one_of_mem_unitaryGroupOf`: for a subring `𝒪` stable
  under `star` and an invertible `A` with `A` and `A⁻¹` in `𝒪.matrix`, an element of
  `Matrix.unitaryGroupOf A` with entries in `𝒪` lies in the subgroup of level `1`.

## References

`TauCeti.mem_subringCongruenceSubgroup_one_of_mem_unitaryGroupOf` follows the Lean project
grh-lean (https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bruhat/BigCell.lean`
(declaration `New.Filling.mem_intGL_of_isIntMatrix`).
-/

public section

open Matrix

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

/-- Let `𝒪` be a subring stable under `star`, and let `A` be invertible with `A` and `A⁻¹` in
`𝒪.matrix`. An element `g` of `Matrix.unitaryGroupOf A` whose entries lie in `𝒪` lies in the
congruence subgroup of level `1` over `𝒪`: its inverse `A⁻¹ * star g * A` has entries in `𝒪`. -/
theorem mem_subringCongruenceSubgroup_one_of_mem_unitaryGroupOf [StarRing R]
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) {A : Matrix n n R} (hA : IsUnit A) (hA𝒪 : A ∈ 𝒪.matrix)
    (hA𝒪' : A⁻¹ ∈ 𝒪.matrix) {g : GL n R} (hg : g ∈ unitaryGroupOf A)
    (hg𝒪 : (g : Matrix n n R) ∈ 𝒪.matrix) : g ∈ subringCongruenceSubgroup n 𝒪 1 := by
  refine mem_subringCongruenceSubgroup.2 ⟨hg𝒪, ?_, ?_⟩
  · rw [val_inv_of_mem_unitaryGroupOf hA hg]
    exact mul_mem (mul_mem hA𝒪' (Subring.mem_matrix.2 fun i j ↦
      h𝒪 _ (Subring.mem_matrix.1 hg𝒪 j i))) hA𝒪
  · simpa using sub_mem hg𝒪 (one_mem _)

end TauCeti
