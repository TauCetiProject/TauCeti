/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Leading blocks of invertible block triangular matrices

An invertible block triangular matrix restricts to an automorphism on each initial segment of
its block flag. The determinant character of the next diagonal block is the ratio of the two
successive leading-block determinants. This computes products of determinant characters along a
flag, even when the characters differ from one step to the next.

The character calculation is the finite determinant calculation in
`New.Data.lowerChain_mem_levelSpace` in [lsernau/grh-lean, `RowChain.lean`][row-chain].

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
    { toFun := fun g ↦ (g.val : Matrix ι ι R).toSquareBlockProp (p ∘ b)
      map_one' := submatrix_one _ Subtype.val_injective
      map_mul' := fun g h ↦ (mem_blockTriangularGroup_iff.mp h.property).toSquareBlockProp_mul
        (p := p ∘ b) (fun _ _ hle hi ↦ hp hle hi) (g.val : Matrix ι ι R) }

/-- The matrix of a leading block is the principal submatrix on the selected indices. -/
@[simp] theorem coe_leadingBlock (p : α → Prop) [DecidablePred p]
    (hp : IsLowerSet {a | p a}) (g : blockTriangularGroup R b) :
    (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) =
      (g.val : Matrix ι ι R).toSquareBlockProp (p ∘ b) := (rfl)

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
    have hb : b i.val ≤ b j.val := le_of_not_gt fun h ↦
      hij ((mem_blockTriangularGroup_iff.mp g.property) h)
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
      simp only [B, coe_leadingBlock, toSquareBlockProp_eq_submatrix, submatrix_submatrix]
      -- The inclusion changes only the membership proof, so `Subtype.val ∘ e` is `Subtype.val`.
      rfl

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
  let B := A.toSquareBlockProp ((· ≤ a) ∘ b)
  have hA : A.BlockTriangular b := mem_blockTriangularGroup_iff.mp g.property
  have hdet := twoBlockTriangular_det B (fun i ↦ b (i : ι) < a) (fun i hi j hj ↦
    hA (hj.trans_le (le_of_not_gt hi)))
  have hsub (p : ι → Prop) [DecidablePred p] (hp : ∀ ⦃i⦄, p i → b i ≤ a) :
      (B.toSquareBlockProp fun i ↦ p i.val).det = (A.toSquareBlockProp p).det := by
    let e : {i : Subtype ((· ≤ a) ∘ b) // p i.val} ≃ {i // p i} :=
      Equiv.subtypeSubtypeEquivSubtype @hp
    have he : (Subtype.val : {i // p i} → ι) ∘ e = Subtype.val ∘ Subtype.val := rfl
    simpa only [B, toSquareBlockProp_eq_submatrix, submatrix_submatrix, he] using
      det_submatrix_equiv_self e (A.toSquareBlockProp p)
  have hlt : (B.toSquareBlockProp fun i ↦ b (i : ι) < a).det =
      (A.toSquareBlockProp ((· < a) ∘ b)).det :=
    hsub ((· < a) ∘ b) fun _ h ↦ h.le
  have heq : (B.toSquareBlockProp fun i ↦ ¬b (i : ι) < a).det = (A.toSquareBlock b a).det :=
    calc
      _ = (B.toSquareBlockProp fun i ↦ b (i : ι) = a).det :=
        equiv_block_det B fun i ↦ ⟨fun h ↦ h.not_lt, fun h ↦ i.property.antisymm (le_of_not_gt h)⟩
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
    exact equiv_block_det _ fun _ ↦ h.lt_iff_le_left
  rw [hcut, det_leadingBlock_le_div_lt]

/-- For a flag with blocks `0, …, m`, evaluating each step function (such as a determinant
character) at the ratio of successive leading determinants is equivalent to evaluating it at
the determinant of the added block. The product omits block `0`. -/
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
