/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# The unipotent radical of the stabiliser of a set of vectors

Let `J` be the Gram matrix of a sesquilinear form `⟨w, v⟩ = star w ⬝ᵥ J *ᵥ v` over a star ring `R`,
and let `A` be a matrix, with column span also written `A`. The subgroup `Matrix.unipotentRadical J
A` of `GL_n(R)` consists of the `g` preserving the form that fix the columns of `A` and leave
unchanged the pairing of any two vectors of `A^⊥ = {v | Aᴴ J v = 0}` when `g` acts on the second
vector alone: `⟨w, g v⟩ = ⟨w, v⟩` for `v, w ∈ A^⊥`.
In the usual unitary-group setting, a nondegenerate Hermitian form `J` over a quadratic field
extension with its nontrivial involution, with totally isotropic columns of `A` and `A^⊥⊥ = A`,
these are the elements of the stabiliser of `A` acting
trivially on `A` and on `A^⊥ / A`: the unipotent radical of that parabolic subgroup. In general it
is only the subgroup cut out by these matrix conditions.

## Main definitions and results

* `Matrix.unipotentRadical J A`: the subgroup, inside `Matrix.unitaryGroupOf J`.
* `Matrix.mem_unipotentRadical_iff`, `Matrix.unipotentRadical_le_unitaryGroupOf`.
* `Matrix.dilationGroup J A`: the pairs `(g, c) ∈ GL_n(R) × Rˣ`, `g ∈ unitaryGroupOf J`, with
  `g A = c • A` and `⟨w, g v⟩ = ⟨w, v⟩` for `v, w ∈ A^⊥`; `Matrix.mk_one_mem_dilationGroup_iff`:
  those with `c = 1` form `unipotentRadical J A`.

Closedness is `Matrix.isClosed_unipotentRadical` in
`TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Unipotent.Radical`.

## Attribution

Adapted from `New.unipotentRadical`, `New.mem_unipotentRadical_iff` and
`New.isClosed_unipotentRadical` in `src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), where the
subgroup is the preimage of a dilation group. `Matrix.dilationGroup` and
`Matrix.mk_one_mem_dilationGroup_iff` follow `New.dilationGroup` and
`New.mk_one_mem_dilationGroup_iff` there.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

namespace Matrix

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]
  {J : Matrix n n R} {A : Matrix n m R}

variable (J A) in
/-- The elements `g` of `unitaryGroupOf J` with `g A = A` and
`star w ⬝ᵥ J *ᵥ (g *ᵥ v) = star w ⬝ᵥ J *ᵥ v` for all `v` and `w` in `A^⊥ = {v | Aᴴ J v = 0}`.
For a nondegenerate Hermitian `J` over a quadratic field extension with its nontrivial
involution, with totally isotropic columns of `A` and `A^⊥⊥ = A`, this is the **unipotent
radical** of the stabiliser of the span of `A`. In general it need not be unipotent: for `J = 0`
it is the pointwise stabiliser of the columns of `A`, all of `GL_n(R)` if also `A = 0`. -/
def unipotentRadical : Subgroup (GL n R) where
  carrier := {g | g ∈ unitaryGroupOf J ∧ (g : Matrix n n R) * A = A ∧
    ∀ v w : n → R, (Aᴴ * J) *ᵥ v = 0 → (Aᴴ * J) *ᵥ w = 0 →
      star w ⬝ᵥ J *ᵥ ((g : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v}
  one_mem' := ⟨one_mem _, by simp, by simp⟩
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.1 hh.1, by rw [Units.val_mul, Matrix.mul_assoc, hh.2.1, hg.2.1],
      fun v w hv hw ↦ ?_⟩
    have hv' := mulVec_mem_orthogonal_of_mem_unitaryGroupOf hh.1 hh.2.1 hv
    rw [Units.val_mul, ← mulVec_mulVec, hg.2.2 _ w hv' hw, hh.2.2 v w hv hw]
  inv_mem' {g} hg := by
    have hgA : (↑g⁻¹ : Matrix n n R) * A = A := by
      rw [← invOf_units]
      exact (Matrix.invOf_mul_eq_iff_eq_mul_left (C := (g : Matrix n n R))).2 hg.2.1.symm
    refine ⟨inv_mem hg.1, hgA, fun v w hv hw ↦ ?_⟩
    -- Apply the condition for `g` to `u = g⁻¹ v`, which again lies in `A^⊥`.
    have hu := mulVec_mem_orthogonal_of_mem_unitaryGroupOf (inv_mem hg.1) hgA hv
    have h := hg.2.2 _ w hu hw
    rw [GeneralLinearGroup.mulVec_inv_mulVec] at h
    exact h.symm

/-- Membership in `unipotentRadical J A`. -/
theorem mem_unipotentRadical_iff {g : GL n R} :
    g ∈ unipotentRadical J A ↔ g ∈ unitaryGroupOf J ∧ (g : Matrix n n R) * A = A ∧
      ∀ v w : n → R, (Aᴴ * J) *ᵥ v = 0 → (Aᴴ * J) *ᵥ w = 0 →
        star w ⬝ᵥ J *ᵥ ((g : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v :=
  Iff.rfl

/-- `unipotentRadical J A` lies in the unitary group of the form. -/
theorem unipotentRadical_le_unitaryGroupOf : unipotentRadical J A ≤ unitaryGroupOf J :=
  fun _ hg ↦ hg.1

section CommSemiring

variable {R : Type*} [CommSemiring R] [StarRing R] {J : Matrix n n R} {A : Matrix n m R}

variable (J A) in
/-- The **dilations** along the columns of `A`: the pairs `(g, c)` of `g ∈ unitaryGroupOf J` and a
unit `c` such that `g A = c • A` and `star w ⬝ᵥ J *ᵥ (g *ᵥ v) = star w ⬝ᵥ J *ᵥ v` for all `v` and
`w` in `A^⊥ = {v | Aᴴ J v = 0}`. The elements with `c = 1` are those of `unipotentRadical J A`
(`Matrix.mk_one_mem_dilationGroup_iff`). -/
def dilationGroup : Subgroup (GL n R × Rˣ) where
  carrier := {p | p.1 ∈ unitaryGroupOf J ∧ (p.1 : Matrix n n R) * A = (p.2 : R) • A ∧
    ∀ v w : n → R, (Aᴴ * J) *ᵥ v = 0 → (Aᴴ * J) *ᵥ w = 0 →
      star w ⬝ᵥ J *ᵥ ((p.1 : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v}
  one_mem' := ⟨one_mem _, by simp, by simp⟩
  mul_mem' {p q} hp hq := by
    refine ⟨mul_mem hp.1 hq.1, ?_, fun v w hv hw ↦ ?_⟩
    · rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, hq.2.1,
        Matrix.mul_smul, hp.2.1, smul_smul, mul_comm]
    · have hv' := mulVec_mem_orthogonal_of_mul_eq_smul hq.1 hq.2.1 hv
      rw [Prod.fst_mul, Units.val_mul, ← mulVec_mulVec, hp.2.2 _ w hv' hw, hq.2.2 v w hv hw]
  inv_mem' {p} hp := by
    -- `g⁻¹ A = c⁻¹ • g⁻¹ (c • A) = c⁻¹ • g⁻¹ g A = c⁻¹ • A`.
    have hgA : ((p.1⁻¹ : GL n R) : Matrix n n R) * A = ((p.2⁻¹ : Rˣ) : R) • A := calc
      _ = ((p.2⁻¹ : Rˣ) : R) • (((p.1⁻¹ : GL n R) : Matrix n n R) * ((p.2 : R) • A)) := by
        rw [Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
      _ = ((p.2⁻¹ : Rˣ) : R) • A := by
        rw [← hp.2.1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
    refine ⟨inv_mem hp.1, hgA, fun v w hv hw ↦ ?_⟩
    -- Apply the condition for `g` to `u = g⁻¹ v`, which again lies in `A^⊥`.
    have h := hp.2.2 _ w (mulVec_mem_orthogonal_of_mul_eq_smul (inv_mem hp.1) hgA hv) hw
    rw [GeneralLinearGroup.mulVec_inv_mulVec] at h
    exact h.symm

/-- Membership in `dilationGroup J A`. -/
theorem mem_dilationGroup_iff {p : GL n R × Rˣ} :
    p ∈ dilationGroup J A ↔ p.1 ∈ unitaryGroupOf J ∧ (p.1 : Matrix n n R) * A = (p.2 : R) • A ∧
      ∀ v w : n → R, (Aᴴ * J) *ᵥ v = 0 → (Aᴴ * J) *ᵥ w = 0 →
        star w ⬝ᵥ J *ᵥ ((p.1 : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v :=
  Iff.rfl

/-- The dilations by the factor `1` are the elements of the unipotent radical:
`(g, 1) ∈ dilationGroup J A ↔ g ∈ unipotentRadical J A`. -/
@[simp]
theorem mk_one_mem_dilationGroup_iff {g : GL n R} :
    (g, 1) ∈ dilationGroup J A ↔ g ∈ unipotentRadical J A := by
  rw [mem_dilationGroup_iff, mem_unipotentRadical_iff, Units.val_one, one_smul]

end CommSemiring

end Matrix
