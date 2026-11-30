/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Prod.Lex.Basic

/-!
# Block-triangular Gram–Schmidt orthonormalization for matrices

For an `n × k` matrix `X` over `𝕜 = ℝ` or `ℂ` (`[RCLike 𝕜]`) with linearly independent columns
(`Function.Injective X.mulVec`, in particular whenever `X` admits a left inverse) and a column
weight `wt : k → α` valued in a linear order `α`, Gram–Schmidt orthonormalization in an order
refining `wt` produces an invertible `k × k` matrix `b : GL k 𝕜` that is block upper triangular
for `wt` (`b.val.BlockTriangular wt`, i.e. `b.val i j = 0` whenever `wt j < wt i`) and renders
the columns of `X * b.val` orthonormal (`(X * b.val)ᴴ * (X * b.val) = 1`).

For a square invertible matrix `g : GL k 𝕜`, this yields the weighted block-triangular QR
decomposition `g = u * r` with `u ∈ unitaryGroup k 𝕜` and `r : GL k 𝕜` block upper triangular
for `wt`.

## Main results

* `Matrix.exists_blockTriangular_conjTranspose_mul_eq_one_of_injective`: if `X : Matrix n k 𝕜` has
  injective `X.mulVec` and `wt : k → α`, there is `b : GL k 𝕜` with `b.val.BlockTriangular wt` and
  `(X * b.val)ᴴ * (X * b.val) = 1`.
* `Matrix.exists_blockTriangular_conjTranspose_mul_eq_one_of_left_inv`: left-inverse form
  (`∃ L, L * X = 1`).
* `Matrix.exists_unitaryGroup_mul_blockTriangular`: weighted QR decomposition
  `g.val = u.val * r.val` with `u : unitaryGroup k 𝕜` and `r : GL k 𝕜` satisfying
  `r.val.BlockTriangular wt`.

## Provenance

Adapted from `New.exists_orthonormal_mul` in
`grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `ℂ` to any `[RCLike 𝕜]`
and from left-invertibility to injectivity of `X.mulVec`, with the weighted QR corollary added.
-/

public section

namespace Matrix

open InnerProductSpace

variable {𝕜 n k α : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k] [LinearOrder α]

/-- **Block-triangular Gram–Schmidt orthonormalization.** If `X : Matrix n k 𝕜` over `ℝ` or `ℂ` has
injective `X.mulVec` and `wt : k → α` is a column weight into a linear order, then there is an
invertible `b : GL k 𝕜`, block upper triangular for `wt`, such that the columns of `X * b.val` are
orthonormal: `(X * b.val)ᴴ * (X * b.val) = 1`. -/
theorem exists_blockTriangular_conjTranspose_mul_eq_one_of_injective (wt : k → α)
    {X : Matrix n k 𝕜} (hX : Function.Injective X.mulVec) :
    ∃ b : GL k 𝕜, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by
  classical
  -- Refine `wt` to a linear order on `k` by breaking ties via an embedding into `Fin (card k)`.
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  let _ : LinearOrder k :=
    LinearOrder.lift' (fun i : k ↦ toLex (wt i, e i)) fun i j h ↦
      e.injective (congrArg (fun p ↦ (ofLex p).2) h)
  let _ : LocallyFiniteOrderBot k :=
    { finsetIic := fun a ↦ Finset.univ.filter (· ≤ a)
      finsetIio := fun a ↦ Finset.univ.filter (· < a)
      finset_mem_Iic := fun _ _ ↦ by simp
      finset_mem_Iio := fun _ _ ↦ by simp }
  -- Pull back the Euclidean inner product on `𝕜^n` along the injective map `X.toEuclideanLin`.
  let B : Module.Basis k 𝕜 (EuclideanSpace 𝕜 k) := PiLp.basisFun 2 𝕜 k
  have hX_inj : Function.Injective X.toEuclideanLin := fun u v huv ↦
    WithLp.ofLp_injective 2 (hX (congrArg WithLp.ofLp huv))
  let _ : NormedAddCommGroup (EuclideanSpace 𝕜 k) :=
    NormedAddCommGroup.induced _ _ X.toEuclideanLin hX_inj
  let _ := InnerProductSpace.induced X.toEuclideanLin
  let G : Matrix k k 𝕜 := Matrix.of fun i j ↦ gramSchmidtNormed 𝕜 B j i
  have h_gram : (X * G)ᴴ * (X * G) = gram 𝕜 (gramSchmidtNormed 𝕜 B) := by
    ext i j
    -- Both sides pair column `i` of `X * G` (conjugated) with column `j`; only the factor order
    -- differs between `Matrix.mul_apply` and `EuclideanSpace.inner_eq_star_dotProduct`.
    exact dotProduct_comm _ _
  have h_orth : (X * G)ᴴ * (X * G) = 1 :=
    h_gram.trans (gram_eq_one_iff_orthonormal.2 (gramSchmidtNormed_orthonormal B.linearIndependent))
  have h_tri : G.BlockTriangular wt := by
    intro i j hij
    have h_lt : j < i := Prod.Lex.toLex_lt_toLex.2 (Or.inl hij)
    have h_zero : gramSchmidt 𝕜 B j i = 0 := gramSchmidt_triangular h_lt B
    simp [G, gramSchmidtNormed, h_zero]
  have h_inv : (X * G)ᴴ * X * G = 1 := by rw [Matrix.mul_assoc, h_orth]
  exact ⟨(Units.mkOfMulEqOne _ G h_inv)⁻¹, h_tri, h_orth⟩

/-- **Block-triangular Gram–Schmidt (left-inverse form).** If `X : Matrix n k 𝕜` over `ℝ` or `ℂ`
admits a left inverse `L * X = 1` and `wt : k → α` is a column weight, then there is `b : GL k 𝕜`,
block upper triangular for `wt`, such that `(X * b.val)ᴴ * (X * b.val) = 1`. -/
theorem exists_blockTriangular_conjTranspose_mul_eq_one_of_left_inv (wt : k → α)
    {X : Matrix n k 𝕜} (hX : ∃ L : Matrix k n 𝕜, L * X = 1) :
    ∃ b : GL k 𝕜, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by
  obtain ⟨L, hL⟩ := hX
  refine exists_blockTriangular_conjTranspose_mul_eq_one_of_injective wt
    (Function.LeftInverse.injective (g := L.mulVec) fun v ↦ by
      rw [mulVec_mulVec, hL, one_mulVec])

/-- **Weighted block-triangular QR decomposition.** Every `g : GL k 𝕜` over `ℝ` or `ℂ` factors as
`g.val = u.val * r.val` with `u : unitaryGroup k 𝕜` and `r : GL k 𝕜` block upper triangular for a
given weight `wt : k → α`. -/
theorem exists_unitaryGroup_mul_blockTriangular (wt : k → α) (g : GL k 𝕜) :
    ∃ (u : unitaryGroup k 𝕜) (r : GL k 𝕜), r.val.BlockTriangular wt ∧ g.val = u.val * r.val := by
  obtain ⟨b, hb_tri, hb_orth⟩ :=
    exists_blockTriangular_conjTranspose_mul_eq_one_of_left_inv wt (X := g.val) ⟨g⁻¹.val, by simp⟩
  have hu_mem : g.val * b.val ∈ unitaryGroup k 𝕜 :=
    Matrix.mem_unitaryGroup_iff'.mpr hb_orth
  have hb_inv_tri : b⁻¹.val.BlockTriangular wt := by
    let _ : Invertible b.val := b.invertible
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hb_tri
  exact ⟨⟨g.val * b.val, hu_mem⟩, b⁻¹, hb_inv_tri, by simp [Matrix.mul_assoc]⟩

end Matrix
