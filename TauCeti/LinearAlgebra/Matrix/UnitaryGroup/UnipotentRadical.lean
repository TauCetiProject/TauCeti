/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Matrix

/-!
# The unipotent radical of the stabiliser of a set of vectors

Let `J` be the Gram matrix of a sesquilinear form `⟨w, v⟩ = star w ⬝ᵥ J *ᵥ v` over a star ring
`R`, and let `A` be a matrix whose columns span `A`. The subgroup `Matrix.unipotentRadical J A` of
`GL_n(R)` consists of the `g` preserving the form that fix the columns of `A` and act trivially on
the form restricted to `A^⊥ = {v | Aᴴ J v = 0}`: `⟨w, g v⟩ = ⟨w, v⟩` for `v, w ∈ A^⊥`. When the
columns of `A` are totally isotropic and `A^⊥⊥ = A`, these are the elements of the stabiliser of
`A` acting trivially on `A` and on `A^⊥ / A`: the unipotent radical of that parabolic subgroup.

## Main definitions and results

* `Matrix.unipotentRadical J A`: the subgroup, inside `Matrix.unitaryGroupOf J`.
* `Matrix.mulVec_mem_orthogonal_of_mem_unitaryGroupOf`: an element of `unitaryGroupOf J` fixing
  the columns of `A` maps `A^⊥` into itself.
* `Matrix.isClosed_unipotentRadical`: over a Hausdorff topological star ring the subgroup is closed.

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

/-- An element `g` of `unitaryGroupOf J` fixing the columns of `A` satisfies `Aᴴ J g = Aᴴ J`. -/
theorem conjTranspose_mul_mul_val_eq_of_mem_unitaryGroupOf {g : GL n R}
    (hg : g ∈ unitaryGroupOf J) (hgA : (g : Matrix n n R) * A = A) :
    Aᴴ * J * (g : Matrix n n R) = Aᴴ * J := by
  calc Aᴴ * J * (g : Matrix n n R) = ((g : Matrix n n R) * A)ᴴ * J * (g : Matrix n n R) := by
        rw [hgA]
    _ = Aᴴ * (star (g : Matrix n n R) * J * (g : Matrix n n R)) := by
        rw [conjTranspose_mul, ← star_eq_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = Aᴴ * J := by rw [mem_unitaryGroupOf_iff.mp hg]

/-- An element of `unitaryGroupOf J` fixing the columns of `A` maps `A^⊥ = {v | Aᴴ J v = 0}` into
itself; more precisely `Aᴴ J (g v) = Aᴴ J v` for every `v`. -/
theorem mulVec_mem_orthogonal_of_mem_unitaryGroupOf {g : GL n R} (hg : g ∈ unitaryGroupOf J)
    (hgA : (g : Matrix n n R) * A = A) (v : n → R) :
    (Aᴴ * J) *ᵥ ((g : Matrix n n R) *ᵥ v) = (Aᴴ * J) *ᵥ v := by
  rw [mulVec_mulVec, conjTranspose_mul_mul_val_eq_of_mem_unitaryGroupOf hg hgA]

variable (J A) in
/-- The **unipotent radical** of the stabiliser of the columns of `A`: the elements `g` of
`unitaryGroupOf J` with `g A = A` and `star w ⬝ᵥ J *ᵥ (g *ᵥ v) = star w ⬝ᵥ J *ᵥ v` for all `v`
and `w` in `A^⊥ = {v | Aᴴ J v = 0}`. -/
def unipotentRadical : Subgroup (GL n R) where
  carrier := {g | g ∈ unitaryGroupOf J ∧ (g : Matrix n n R) * A = A ∧
    ∀ v w : n → R, (Aᴴ * J) *ᵥ v = 0 → (Aᴴ * J) *ᵥ w = 0 →
      star w ⬝ᵥ J *ᵥ ((g : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v}
  one_mem' := ⟨one_mem _, by simp, by simp⟩
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.1 hh.1, by rw [Units.val_mul, Matrix.mul_assoc, hh.2.1, hg.2.1],
      fun v w hv hw ↦ ?_⟩
    have hv' : (Aᴴ * J) *ᵥ ((h : Matrix n n R) *ᵥ v) = 0 := by
      rw [mulVec_mem_orthogonal_of_mem_unitaryGroupOf hh.1 hh.2.1, hv]
    rw [Units.val_mul, ← mulVec_mulVec, hg.2.2 _ w hv' hw, hh.2.2 v w hv hw]
  inv_mem' {g} hg := by
    have hgA : (↑g⁻¹ : Matrix n n R) * A = A := by
      calc (↑g⁻¹ : Matrix n n R) * A = ↑g⁻¹ * ((g : Matrix n n R) * A) := by rw [hg.2.1]
        _ = A := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
    refine ⟨inv_mem hg.1, hgA, fun v w hv hw ↦ ?_⟩
    -- Apply the condition for `g` to `u = g⁻¹ v`, which again lies in `A^⊥`.
    have hu : (Aᴴ * J) *ᵥ ((↑g⁻¹ : Matrix n n R) *ᵥ v) = 0 := by
      rw [mulVec_mem_orthogonal_of_mem_unitaryGroupOf (inv_mem hg.1) hgA, hv]
    have hgg : (g : Matrix n n R) *ᵥ ((↑g⁻¹ : Matrix n n R) *ᵥ v) = v := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have h := hg.2.2 _ w hu hw
    rw [hgg] at h
    exact h.symm

/-- Membership in the unipotent radical of the columns of `A`. -/
theorem mem_unipotentRadical_iff {g : GL n R} :
    g ∈ unipotentRadical J A ↔ g ∈ unitaryGroupOf J ∧ (g : Matrix n n R) * A = A ∧
      ∀ v w : n → R, (Aᴴ * J) *ᵥ v = 0 → (Aᴴ * J) *ᵥ w = 0 →
        star w ⬝ᵥ J *ᵥ ((g : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v :=
  Iff.rfl

/-- The unipotent radical lies in the unitary group of the form. -/
theorem unipotentRadical_le_unitaryGroupOf : unipotentRadical J A ≤ unitaryGroupOf J :=
  fun _ hg ↦ hg.1

/-- Over a Hausdorff topological star ring the unipotent radical is closed in `GL_n(R)`. -/
theorem isClosed_unipotentRadical [TopologicalSpace R] [IsTopologicalSemiring R]
    [ContinuousStar R] [T2Space R] : IsClosed (unipotentRadical J A : Set (GL n R)) := by
  -- It is an intersection of solution sets of equations between continuous functions.
  have hc : Continuous fun g : GL n R ↦ (g : Matrix n n R) := Units.continuous_val
  have h : (unipotentRadical J A : Set (GL n R)) =
      {g : GL n R | star (g : Matrix n n R) * J * g = J} ∩
        {g : GL n R | (g : Matrix n n R) * A = A} ∩
        ⋂ (v : n → R) (w : n → R) (_ : (Aᴴ * J) *ᵥ v = 0) (_ : (Aᴴ * J) *ᵥ w = 0),
          {g : GL n R | star w ⬝ᵥ J *ᵥ ((g : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotentRadical_iff, mem_unitaryGroupOf_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, and_assoc]
  rw [h]
  refine ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const)).inter <|
    isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  · exact ((hc.star.matrix_mul continuous_const).matrix_mul hc)
  · exact hc.matrix_mul continuous_const
  · exact continuous_const.dotProduct (continuous_const.matrix_mulVec
      (hc.matrix_mulVec continuous_const))

end Matrix
