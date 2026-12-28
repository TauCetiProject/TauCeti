/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Module.Imprimitivity.Basic

/-!
# Column vectors as an imprimitivity bimodule

For a nonempty finite type `n`, the space `ℂⁿ` of column vectors, with `⟨x, y⟩ = x⋆ y`, is an
`Mₙ(ℂ)`–`ℂ` imprimitivity bimodule. Its left inner product is `_A⟨x, y⟩ = x y⋆`, and the
compatibility identity is `(x y⋆) z = x (y⋆ z)`.

The pairing `y x⋆`, which is linear in the second variable, does not satisfy the identity: for
two different basis vectors `x` and `y` and `z = x`, `x ⟨y, z⟩ = 0` while `(y x⋆) z = y`.
-/

public section

open MulOpposite CStarModule WithCStarModule
open scoped ComplexOrder Matrix

namespace TauCeti.ColumnVector

variable (n : Type*) [Fintype n]

/-- The column vectors `ℂⁿ` as a right Hilbert `ℂ`-module. -/
abbrev Column : Type _ := C⋆ᵐᵒᵈ(ℂᵐᵒᵖ, n → ℂ)

variable {n}

theorem inner_eq (x y : Column n) : inner ℂᵐᵒᵖ x y = op (star ⇑x ⬝ᵥ ⇑y) := by
  simp only [pi_inner, CStarModule.inner_mulOpposite, dotProduct, Pi.star_apply, equiv_pi_apply,
    Finset.op_sum]

omit [Fintype n] in
private theorem coe_equiv_symm (v : n → ℂ) : ⇑((equiv ℂᵐᵒᵖ (n → ℂ)).symm v) = v :=
  funext (equiv_symm_pi_apply v)

/-- The action of matrices on column vectors. -/
noncomputable def action :
    CStarMatrix n n ℂ →⋆ₙₐ[ℂ] AdjointableMap ℂᵐᵒᵖ (Column n) (Column n) where
  toFun M := .ofAdjointPair
    (fun x ↦ (equiv ℂᵐᵒᵖ (n → ℂ)).symm (CStarMatrix.ofMatrix.symm M *ᵥ ⇑x))
    (fun x ↦ (equiv ℂᵐᵒᵖ (n → ℂ)).symm ((CStarMatrix.ofMatrix.symm M)ᴴ *ᵥ ⇑x)) fun x y ↦ by
      rw [inner_eq, inner_eq, coe_equiv_symm, coe_equiv_symm, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec]
  map_smul' c M := AdjointableMap.ext fun x ↦ by
    simp [CStarMatrix.ofMatrix_symm_smul, Matrix.smul_mulVec]
  map_zero' := AdjointableMap.ext fun x ↦ by
    simp [CStarMatrix.ofMatrix_symm_zero]
  map_add' M N := AdjointableMap.ext fun x ↦ by
    simp [CStarMatrix.ofMatrix_symm_add, Matrix.add_mulVec]
  map_mul' M N := AdjointableMap.ext fun x ↦ by
    simp [mul_apply_eq_comp, CStarMatrix.ofMatrix_symm_mul]
  map_star' M := AdjointableMap.ext fun x ↦ by
    simp [AdjointableMap.star_eq_adjoint, CStarMatrix.ofMatrix_symm_star]

/-- Matrices act on column vectors by matrix-vector multiplication. -/
theorem coe_action_apply (M : CStarMatrix n n ℂ) (x : Column n) :
    ⇑(action M x) = CStarMatrix.ofMatrix.symm M *ᵥ ⇑x := by
  have h : action M x = (equiv ℂᵐᵒᵖ (n → ℂ)).symm (CStarMatrix.ofMatrix.symm M *ᵥ ⇑x) :=
    AdjointableMap.ofAdjointPair_apply ..
  rw [h, coe_equiv_symm]

@[simp]
theorem action_apply (M : CStarMatrix n n ℂ) (x : Column n) (i : n) :
    action M x i = ∑ j, M i j * x j := by
  refine (equiv_pi_apply (action M x) i).symm.trans ?_
  rw [coe_action_apply, Matrix.mulVec, dotProduct]
  simp

/-- The matrix `x y⋆` of two column vectors. -/
def outer (x y : Column n) : CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (Matrix.vecMulVec ⇑x (star ⇑y))

omit [Fintype n] in
@[simp]
theorem outer_apply (x y : Column n) (i j : n) : outer x y i j = x i * star (y j) :=
  Matrix.vecMulVec_apply ..

section Basis

variable [DecidableEq n]

/-- The standard basis vectors. -/
noncomputable def basisVec (i : n) : Column n := (equiv ℂᵐᵒᵖ (n → ℂ)).symm (Pi.single i 1)

omit [Fintype n] in
@[simp]
theorem basisVec_apply (i j : n) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

end Basis

/-- `ℂⁿ` is full for `n ≠ 0`. -/
theorem isFull [Nonempty n] : CStarModule.IsFull ℂᵐᵒᵖ (Column n) := by
  classical
  rw [isFull_mulOpposite_iff_dense]
  let i := Classical.arbitrary n
  refine dense_univ.mono fun c _ ↦ Submodule.subset_span ⟨(basisVec i, c • basisVec i), ?_⟩
  simp [inner_eq, dotProduct]

omit [Fintype n] in
/-- The matrices `x y⋆` span `Mₙ(ℂ)`. -/
theorem dense_span_outer [Finite n] :
    Dense (Submodule.span ℂ (Set.range fun p : Column n × Column n ↦ outer p.1 p.2) :
      Set (CStarMatrix n n ℂ)) := by
  classical
  have := Fintype.ofFinite n
  refine dense_univ.mono fun M _ ↦ ?_
  have h : M = ∑ i, ∑ j, M i j • outer (basisVec i) (basisVec j) := by
    have ho (i j : n) : outer (basisVec i) (basisVec j) =
        CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ)) := by
      rw [Matrix.single_eq_single_vecMulVec_single]
      ext k l
      simp [Matrix.vecMulVec_apply, Pi.single_apply]
    have hM := congrArg (CStarMatrix.ofMatrixₗ (R := ℂ))
      (Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm M))
    simp only [map_sum] at hM
    simpa [ho, CStarMatrix.smul_of, Matrix.smul_single] using hM
  rw [h]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)

/-- The compatibility identity `(x y⋆) z = x (y⋆ z)`. -/
theorem action_outer (x y z : Column n) : action (outer x y) z = inner ℂᵐᵒᵖ y z • x := by
  refine (equiv ℂᵐᵒᵖ (n → ℂ)).injective ?_
  rw [coe_action_apply, outer, Equiv.symm_apply_apply, Matrix.vecMulVec_mulVec, inner_eq,
    equiv_smul]

/-- **`ℂⁿ` is an `Mₙ(ℂ)`–`ℂ` imprimitivity bimodule** for `n ≠ 0`. -/
noncomputable def imprimitivityBimodule [Nonempty n] :
    ImprimitivityBimodule (CStarMatrix n n ℂ) ℂ (Column n) :=
  .ofLeftInner action outer isFull
    (fun M x y ↦ CStarMatrix.ext fun i j ↦ by
      simp [CStarMatrix.mul_apply, Finset.sum_mul, mul_assoc])
    action_outer dense_span_outer

/-- The left action on `ℂⁿ` is matrix-vector multiplication. -/
@[simp]
theorem action_imprimitivityBimodule [Nonempty n] :
    (imprimitivityBimodule (n := n)).action = action :=
  ImprimitivityBimodule.action_ofLeftInner ..

/-- The left inner product of `ℂⁿ` is `x y⋆`. -/
@[simp]
theorem leftInner_imprimitivityBimodule [Nonempty n] (x y : Column n) :
    imprimitivityBimodule.leftInner x y = outer x y :=
  ImprimitivityBimodule.leftInner_ofLeftInner ..

/-- The variant `y x⋆` of the left inner product fails the compatibility identity
`_A⟨x, y⟩ z = x ⟨y, z⟩`: for two different basis vectors `x` and `y` and `z = x`, the left-hand side
`(y x⋆) x` is `y`, and the right-hand side is `0`. -/
theorem action_outer_basisVec_ne_inner_smul [DecidableEq n] {i j : n} (h : i ≠ j) :
    action (outer (basisVec j) (basisVec i)) (basisVec i) ≠
      (inner ℂᵐᵒᵖ (basisVec j) (basisVec i) • basisVec i : Column n) := fun h0 ↦ by
  have := congrArg (fun x : Column n ↦ x j) h0
  simp [inner_eq, dotProduct, h, h.symm] at this

end TauCeti.ColumnVector
