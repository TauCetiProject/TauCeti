/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix

/-!
# Path sums along three-block upper-triangular matrices

For a multilinear map `f` and row vectors supported on `X`, this file restricts the path sums
`TauCeti.ungradedMatrixAct` along the block upper-triangular matrix on `X ⊕ (X' ⊕ X'')` with
diagonal blocks `δ`, `δ'`, `δ''` and off-diagonal blocks `fromCols F H` and `G` to two summands. A
path from `X` ending in `X'` never visits `X''`, and when `F = 0` a path from `X` never visits
`X'`. Both are instances of the restrictions along an embedding,
`TauCeti.ungradedMatrixAct_apply_of_injective` and
`TauCeti.ungradedMatrixAct_apply_of_injective_of_forall_notMem_range`.

This is how a morphism into a mapping cone splits into its two components: the maps induced on
type `A` and type `AA` box tensor products by a morphism `fromCols F H` into the mapping cone of
`G` have, as components, the maps induced by `F` and, for `F = 0`, by `H`.

## Main results

* `TauCeti.ungradedMatrixAct_fromCols_apply_inr_inl`: the `X'`-components are path sums along
  `fromBlocks δ F 0 δ'`.
* `TauCeti.ungradedMatrixAct_fromCols_zero_apply_inr_inr`: for `F = 0`, the `X''`-components are
  path sums along `fromBlocks δ H 0 δ''`.
-/

public section

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {X X' X'' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype X''] [DecidableEq X'']

/-- **Path sums before the second off-diagonal block.** The `X'`-components of a path sum along
the block upper-triangular matrix on `X ⊕ (X' ⊕ X'')` with diagonal blocks `δ`, `δ'`, `δ''` and
off-diagonal blocks `fromCols F H` and `G`, at a row vector supported on `X`, are those of the path
sum along `fromBlocks δ F 0 δ'`: a path ending in `X'` never visits `X''`. -/
theorem ungradedMatrixAct_fromCols_apply_inr_inl {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) (δ : Matrix X X A)
    (δ' : Matrix X' X' A) (δ'' : Matrix X'' X'' A) (F : Matrix X X' A) (H : Matrix X X'' A)
    (G : Matrix X' X'' A) (φ : X → M) (y : X') :
    ungradedMatrixAct (X ⊕ (X' ⊕ X'')) n f
        (fun _ => Matrix.fromBlocks δ (Matrix.fromCols F H) 0 (Matrix.fromBlocks δ' G 0 δ''))
        (Sum.elim φ 0) (Sum.inr (Sum.inl y)) =
      ungradedMatrixAct (X ⊕ X') n f (fun _ => Matrix.fromBlocks δ F 0 δ') (Sum.elim φ 0)
        (Sum.inr y) := by
  have h := ungradedMatrixAct_apply_of_injective f (e := Sum.map id Sum.inl)
    (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩)
    (fun _ => Matrix.fromBlocks δ (Matrix.fromCols F H) 0 (Matrix.fromBlocks δ' G 0 δ''))
    (fun _ => Matrix.fromBlocks δ F 0 δ')
    (fun _ a b => by rcases a with a | a <;> rcases b with b | b <;> simp)
    (fun _ a b ha => by
      rcases a with a | a | a
      · exact absurd ⟨Sum.inl a, rfl⟩ ha
      · exact absurd ⟨Sum.inr a, rfl⟩ ha
      · cases b <;> simp)
    (Sum.elim φ 0) (Sum.inr y)
  rw [Sum.elim_comp_map, Function.comp_id, Pi.zero_comp] at h
  exact h

/-- **Path sums avoiding the middle summand.** The `X''`-components of a path sum along the block
upper-triangular matrix on `X ⊕ (X' ⊕ X'')` with diagonal blocks `δ`, `δ'`, `δ''` and
off-diagonal blocks `fromCols 0 H` and `G`, at a row vector supported on `X`, are those of the
path sum along `fromBlocks δ H 0 δ''`: a path starting in `X` never visits `X'`. -/
theorem ungradedMatrixAct_fromCols_zero_apply_inr_inr {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) (δ : Matrix X X A)
    (δ' : Matrix X' X' A) (δ'' : Matrix X'' X'' A) (H : Matrix X X'' A) (G : Matrix X' X'' A)
    (φ : X → M) (z : X'') :
    ungradedMatrixAct (X ⊕ (X' ⊕ X'')) n f
        (fun _ => Matrix.fromBlocks δ (Matrix.fromCols 0 H) 0 (Matrix.fromBlocks δ' G 0 δ''))
        (Sum.elim φ 0) (Sum.inr (Sum.inr z)) =
      ungradedMatrixAct (X ⊕ X'') n f (fun _ => Matrix.fromBlocks δ H 0 δ'') (Sum.elim φ 0)
        (Sum.inr z) := by
  have h := ungradedMatrixAct_apply_of_injective_of_forall_notMem_range f
    (e := Sum.map id Sum.inr) (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩)
    (fun _ => Matrix.fromBlocks δ (Matrix.fromCols 0 H) 0 (Matrix.fromBlocks δ' G 0 δ''))
    (fun _ => Matrix.fromBlocks δ H 0 δ'')
    (fun _ a b => by rcases a with a | a <;> rcases b with b | b <;> simp)
    (fun _ a b hb => by
      rcases b with b | b | b
      · exact absurd ⟨Sum.inl b, rfl⟩ hb
      · cases a <;> simp
      · exact absurd ⟨Sum.inr b, rfl⟩ hb)
    (φ := Sum.elim φ 0) (fun a ha => by
      rcases a with a | a | a
      · exact absurd ⟨Sum.inl a, rfl⟩ ha
      · rfl
      · exact absurd ⟨Sum.inr a, rfl⟩ ha) (Sum.inr z)
  rw [Sum.elim_comp_map, Function.comp_id, Pi.zero_comp] at h
  exact h

end TauCeti
