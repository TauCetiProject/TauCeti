/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.LinearAlgebra.Matrix.ToLin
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
* `Matrix.mulVec_eq_of_mem_unipotentRadical` and
  `Matrix.mulVec_mem_span_range_col_iff_of_mem_unipotentRadical`: over a commutative semiring, an
  element `u` of the radical fixes the column span `W` of `A` pointwise, and `u v ∈ W` exactly when
  `v ∈ W`.

Closedness is `Matrix.isClosed_unipotentRadical` in
`TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Unipotent.Radical`.

## Attribution

Adapted from `New.unipotentRadical`, `New.mem_unipotentRadical_iff` and
`New.isClosed_unipotentRadical` in `src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), where the
subgroup is the preimage of a dilation group.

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

/-- **The orthogonal condition in matrix form.** An element `g` of `unipotentRadical J A`
satisfies `Wᴴ J g V = Wᴴ J V` for all matrices `V`, `W` whose columns lie in
`A^⊥ = {v | Aᴴ J v = 0}`. -/
theorem conjTranspose_mul_mul_mul_eq_of_mem_unipotentRadical {l : Type*}
    {g : GL n R} (hg : g ∈ unipotentRadical J A) {V W : Matrix n l R} (hV : Aᴴ * (J * V) = 0)
    (hW : Aᴴ * (J * W) = 0) : Wᴴ * (J * ((g : Matrix n n R) * V)) = Wᴴ * (J * V) := by
  have hcol {Z : Matrix n l R} (hZ : Aᴴ * (J * Z) = 0) (j : l) : (Aᴴ * J) *ᵥ Z.col j = 0 := by
    rw [← mulVec_mulVec, ← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, hZ, col_zero,
      Pi.zero_apply]
  ext i j
  exact (mem_unipotentRadical_iff.1 hg).2.2 _ _ (hcol hV j) (hcol hW i)

/-- `unipotentRadical J A` lies in the unitary group of the form. -/
theorem unipotentRadical_le_unitaryGroupOf : unipotentRadical J A ≤ unitaryGroupOf J :=
  fun _ hg ↦ hg.1

section CommSemiring

variable {S : Type*} [CommSemiring S] [StarRing S] {J : Matrix n n S} {A : Matrix n m S}
  {u : GL n S}

/-- An element `u` of the unipotent radical of `A` fixes the span of the columns of `A`
pointwise. -/
theorem mulVec_eq_of_mem_unipotentRadical [Finite m] (hu : u ∈ unipotentRadical J A) {v : n → S}
    (hv : v ∈ Submodule.span S (Set.range A.col)) : (u : Matrix n n S) *ᵥ v = v := by
  have := Fintype.ofFinite m
  rw [← range_mulVecLin] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [mulVecLin_apply, mulVec_mulVec, (mem_unipotentRadical_iff.1 hu).2.1]

/-- An element `u` of the unipotent radical of `A` maps `v` into the span of the columns of `A`
exactly when `v` lies in it. -/
theorem mulVec_mem_span_range_col_iff_of_mem_unipotentRadical [Finite m]
    (hu : u ∈ unipotentRadical J A) {v : n → S} :
    (u : Matrix n n S) *ᵥ v ∈ Submodule.span S (Set.range A.col) ↔
      v ∈ Submodule.span S (Set.range A.col) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [mulVec_eq_of_mem_unipotentRadical hu h]⟩
  -- `u (u v) = u v`, so `u v = v`.
  rwa [mulVec_injective_of_isUnit u.isUnit (mulVec_eq_of_mem_unipotentRadical hu h)] at h

end CommSemiring

end Matrix
