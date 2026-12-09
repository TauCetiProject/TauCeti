/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Leading blocks of invertible block triangular matrices

An invertible block triangular matrix restricts to an automorphism on each initial segment of
its block flag. The determinant character of the next diagonal block is the ratio of the two
successive leading-block determinants. This computes products of determinant characters along a
flag, even when the characters differ from one step to the next.

The character calculation is the finite determinant calculation in
`New.Data.lowerChain_mem_levelSpace` in [lsernau/grh-lean, `RowChain.lean`][row-chain]
(Apache 2.0, Copyright 2026 Anthropic, PBC), and adapted from TauCetiProject/TauCeti#50549 by
sqrt-of-2.

[row-chain]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Objects/RowChain.lean
-/

public section

open Matrix

namespace TauCeti.BlockTriangularGroup

variable {ι α R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [CommRing R]
  {b : ι → α}

/-- Restrict an invertible block triangular matrix to a downward-closed union of its blocks. -/
def leadingBlock (p : α → Prop) [DecidablePred p] (hp : IsLowerSet {a | p a}) :
    blockTriangularGroup R b →* GL {i // p (b i)} R :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ (g.val : Matrix ι ι R).toBlock (fun i ↦ p (b i)) fun i ↦ p (b i)
      map_one' := toBlock_one_self _
      map_mul' := fun g h ↦ (mem_blockTriangularGroup_iff.mp h.property).toSquareBlockProp_mul
        (p := p ∘ b) (fun _ _ hle hi ↦ hp hle hi) (g.val : Matrix ι ι R) }

/-- The matrix of a leading block is the principal submatrix on the selected indices. -/
@[simp] theorem coe_leadingBlock (p : α → Prop) [DecidablePred p]
    (hp : IsLowerSet {a | p a}) (g : blockTriangularGroup R b) :
    (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) =
      (g.val : Matrix ι ι R).toBlock (fun i ↦ p (b i)) fun i ↦ p (b i) := (rfl)

/-- An entry of a leading block is the corresponding entry of the original matrix. -/
@[simp] theorem leadingBlock_apply (p : α → Prop) [DecidablePred p]
    (hp : IsLowerSet {a | p a}) (g : blockTriangularGroup R b) (i j : {i // p (b i)}) :
    (leadingBlock p hp g : Matrix _ _ R) i j = (g.val : Matrix ι ι R) i j := (rfl)

/-- A block triangular matrix acts compatibly on nested leading blocks: the two actions
intertwine the coordinate inclusion from the smaller block into the larger one. -/
theorem leadingBlock_mul_inclusion (g : blockTriangularGroup R b) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hp : IsLowerSet {a | p a}) (hq : IsLowerSet {a | q a})
    (hpq : ∀ a, p a → q a) :
    (leadingBlock q hq g : Matrix {i // q (b i)} {i // q (b i)} R) *
        (1 : Matrix _ _ R).submatrix id
          (Subtype.map id (fun i ↦ hpq (b i)) : {i // p (b i)} → {i // q (b i)}) =
      (1 : Matrix _ _ R).submatrix id
        (Subtype.map id (fun i ↦ hpq (b i)) : {i // p (b i)} → {i // q (b i)}) *
        (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) := by
  let e : {i // p (b i)} → {i // q (b i)} := Subtype.map id fun i ↦ hpq (b i)
  let J := (1 : Matrix {i // q (b i)} {i // q (b i)} R).submatrix id e
  let B : Matrix {i // q (b i)} {i // q (b i)} R := leadingBlock q hq g
  have he : Function.Injective e := Subtype.map_injective _ Function.injective_id
  have hB (i : {i // q (b i)}) (j : {i // p (b i)}) (hij : B i (e j) ≠ 0) :
      i ∈ Set.range e := by
    have hb : b i.val ≤ b j.val := le_of_not_gt fun h ↦ hij <| by
      simpa only [B, e, leadingBlock_apply, Subtype.map_coe, id] using
        (mem_blockTriangularGroup_iff.mp g.property) h
    exact ⟨⟨i.val, hp hb j.property⟩, rfl⟩
  calc
    B * J = B.submatrix id e := by
      simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
        mul_submatrix_one (Equiv.refl _) e B
    _ = J * B.submatrix e e := by
      simpa only [Matrix.one_mul] using
        submatrix_mul_of_injective_right
          (1 : Matrix {i // q (b i)} {i // q (b i)} R) B id e e he hB
    _ = J * (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) := by
      simp only [B, e, coe_leadingBlock, toBlock_def, submatrix_submatrix, Subtype.val_comp_map,
        Function.id_comp]

/-- The ratio of leading determinants at the closed and strict cuts at `a` is the determinant
on block `a`. This is an identity of units, without a domain hypothesis on the coefficient ring. -/
@[simp] theorem det_leadingBlock_le_div_lt (g : blockTriangularGroup R b) (a : α) :
    GeneralLinearGroup.det (leadingBlock (· ≤ a) (IsLowerSet.Iic a) g) /
      GeneralLinearGroup.det (leadingBlock (· < a) (IsLowerSet.Iio a) g) =
      GeneralLinearGroup.det (diagBlock b a g) := by
  apply div_eq_iff_eq_mul.mpr
  apply Units.ext
  simp only [GeneralLinearGroup.val_det_apply, Units.val_mul, coe_leadingBlock, coe_diagBlock]
  let A := (g.val : Matrix ι ι R)
  let B := A.toBlock (fun i ↦ b i ≤ a) fun i ↦ b i ≤ a
  have hA : A.BlockTriangular b := mem_blockTriangularGroup_iff.mp g.property
  have hdet := twoBlockTriangular_det B (fun i ↦ b (i : ι) < a) (fun i hi j hj ↦ by
    simpa only [B, toBlock_apply] using hA (hj.trans_le (le_of_not_gt hi)))
  have hsub (p : ι → Prop) [DecidablePred p] (hp : ∀ ⦃i⦄, p i → b i ≤ a) :
      (B.toBlock (fun i ↦ p i.val) fun i ↦ p i.val).det = (A.toBlock p p).det := by
    let e : {i : {i // b i ≤ a} // p i.val} ≃ {i // p i} :=
      Equiv.subtypeSubtypeEquivSubtype @hp
    have he : (Subtype.val : {i // p i} → ι) ∘ e = Subtype.val ∘ Subtype.val :=
      funext fun _ ↦ Equiv.subtypeSubtypeEquivSubtype_apply_coe ..
    simpa only [B, toBlock_def, submatrix_submatrix, he] using
      det_submatrix_equiv_self e (A.toBlock p p)
  have hlt : (B.toBlock (fun i ↦ b (i : ι) < a) fun i ↦ b (i : ι) < a).det =
      (A.toBlock (fun i ↦ b i < a) fun i ↦ b i < a).det :=
    hsub (fun i ↦ b i < a) fun _ h ↦ h.le
  have heq : (B.toBlock (fun i ↦ ¬b (i : ι) < a) fun i ↦ ¬b (i : ι) < a).det =
      (A.toSquareBlock b a).det :=
    calc
      _ = (B.toBlock (fun i ↦ b (i : ι) = a) fun i ↦ b (i : ι) = a).det :=
        det_toBlock_congr rfl fun i ↦
          ⟨fun h ↦ i.property.antisymm (le_of_not_gt h), fun h ↦ h.not_lt⟩
      _ = _ := hsub (fun i ↦ b i = a) fun _ h ↦ h.le
  simpa only [hlt, heq, mul_comm] using hdet

/-- For adjacent block labels, the ratio of their closed leading-block determinants is the
determinant of the block at the larger label. -/
theorem det_leadingBlock_le_div_le_of_covBy (g : blockTriangularGroup R b) {a a' : α}
    (h : a ⋖ a') :
    GeneralLinearGroup.det (leadingBlock (· ≤ a') (IsLowerSet.Iic a') g) /
      GeneralLinearGroup.det (leadingBlock (· ≤ a) (IsLowerSet.Iic a) g) =
      GeneralLinearGroup.det (diagBlock b a' g) := by
  have hcut : GeneralLinearGroup.det (leadingBlock (· ≤ a) (IsLowerSet.Iic a) g) =
      GeneralLinearGroup.det (leadingBlock (· < a') (IsLowerSet.Iio a') g) := by
    apply Units.ext
    simp only [GeneralLinearGroup.val_det_apply, coe_leadingBlock]
    exact det_toBlock_congr rfl fun _ ↦ h.lt_iff_le_left.symm
  rw [hcut, det_leadingBlock_le_div_lt]

/-- For a flag with blocks `0, …, m` and functions `χ j` (such as determinant characters), the
product of `χ j` over the ratios of successive leading determinants equals the product of `χ j`
over the determinants of the blocks `1, …, m`. -/
theorem prod_character_det_leadingBlock_div {m : ℕ} {b : ι → Fin (m + 1)}
    {C : Type*} [CommMonoid C] (g : blockTriangularGroup R b) (χ : Fin m → Rˣ → C) :
    (∏ j : Fin m, χ j
      (GeneralLinearGroup.det (leadingBlock (· ≤ j.succ) (IsLowerSet.Iic j.succ) g) /
        GeneralLinearGroup.det (leadingBlock (· ≤ j.castSucc) (IsLowerSet.Iic j.castSucc) g))) =
      ∏ j : Fin m, χ j (GeneralLinearGroup.det (diagBlock b j.succ g)) := by
  refine Finset.prod_congr rfl fun j _ ↦ congrArg (χ j) ?_
  exact det_leadingBlock_le_div_le_of_covBy g
    (covBy_iff_le_iff_lt_left.mpr fun {_} ↦ Fin.le_castSucc_iff)

end TauCeti.BlockTriangularGroup
