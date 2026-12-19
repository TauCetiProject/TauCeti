/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# The adelic multiplier on reindexed and block-diagonal elements

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and let `s` be signs on a
finite set `ι`. The adelic multiplier `Δ(g)` of `g ∈ G(s)` (`TauCeti.WeilData.weilMultiplier`) is
invariant under reindexing the coordinates (`TauCeti.adelicUnitaryGroup.reindexEquiv`) and
multiplicative on block-diagonal elements (`TauCeti.adelicUnitaryGroup.sumHom`):
`Δ(diag(g, g′)) = Δ(g) Δ(g′)`. Together, `Δ(g) = Δ(g₁) Δ(g₂)` when `g` is the block-diagonal
element `diag(g₁, g₂)` reindexed along a splitting of the coordinates.

## Main results

* `TauCeti.WeilData.weilMultiplier_reindexEquiv`, `TauCeti.WeilData.weilMultiplier_sumHom`: `Δ` is
  invariant under reindexing and multiplicative on block-diagonal elements,
  `Δ(diag(g, g′)) = Δ(g) Δ(g′)`; for the Fock multipliers this is
  `TauCeti.Fock.det_negBlock_submatrix` and `TauCeti.Fock.det_negBlock_fromBlocks`.
* `TauCeti.WeilData.weilMultiplier_eq_mul_of_blocks`: `Δ(g) = Δ(g₁) Δ(g₂)` for `g` the
  block-diagonal element `diag(g₁, g₂)` reindexed along a splitting of the coordinates.

## Attribution

`TauCeti.WeilData.weilMultiplier_eq_mul_of_blocks` is ported from `New.weilMultiplier_fromBlocks`
in `src/Lib/Weil/Construction/ProductsAndTransport.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). Here it is derived from
`TauCeti.WeilData.weilMultiplier_reindexEquiv` and `TauCeti.WeilData.weilMultiplier_sumHom`,
which state its two halves separately.
-/

public section

open NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- The adelic multiplier is invariant under reindexing: the reindexing
`TauCeti.adelicUnitaryGroup.reindexEquiv` of `g ∈ G(s)` along `e` has the multiplier `Δ(g)`. -/
@[simp]
theorem weilMultiplier_reindexEquiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : adelicUnitaryGroup E s) :
    W.weilMultiplier (adelicUnitaryGroup.reindexEquiv E e s g) = W.weilMultiplier g := by
  simp only [weilMultiplier_def, CMType.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart,
    adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.coe_reindexEquiv, Equiv.coe_reindexGL,
    ← submatrix_map, Fock.det_negBlock_submatrix, finMultiplier_reindexGL]

/-- The adelic multiplier is multiplicative on block-diagonal elements:
`Δ(diag(g, g′)) = Δ(g) Δ(g′)` for the block-diagonal embedding
`TauCeti.adelicUnitaryGroup.sumHom`. -/
@[simp]
theorem weilMultiplier_sumHom {κ : Type*} [Fintype κ] [DecidableEq κ] {s' : κ → ℤˣ}
    (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.weilMultiplier (adelicUnitaryGroup.sumHom E s s' g) =
      W.weilMultiplier g.1 * W.weilMultiplier g.2 := by
  simp only [weilMultiplier_def, CMType.coe_unitaryAt, adelicUnitaryGroup.coe_infinitePart,
    adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.coe_sumHom, coe_fromBlocksGL,
    fromBlocks_map, Matrix.map_zero, map_zero, Fock.det_negBlock_fromBlocks, map_mul,
    finMultiplier_fromBlocksGL, Finset.prod_mul_distrib]
  ring

/-- **The multiplier of a block-diagonal element**: if `g ∈ G(s)` is the block-diagonal element
`diag(g₁, g₂)` reindexed along a splitting `e : n₁ ⊕ n₂ ≃ ι` with `s ∘ e = s₁ ⊔ s₂`, then
`Δ(g) = Δ(g₁) Δ(g₂)`. -/
theorem weilMultiplier_eq_mul_of_blocks {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ ι}
    (hs : s ∘ e = Sum.elim s₁ s₂) {g : adelicUnitaryGroup E s} {g₁ : adelicUnitaryGroup E s₁}
    {g₂ : adelicUnitaryGroup E s₂}
    (hg : (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂))) :
    W.weilMultiplier g = W.weilMultiplier g₁ * W.weilMultiplier g₂ := by
  obtain rfl : s = Sum.elim s₁ s₂ ∘ e.symm := by
    rw [← hs, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  -- `hg` only equates the underlying pairs of matrices; rewriting `g` itself needs the
  -- equality in the subgroup `G(s)`, where `weilMultiplier` is defined.
  have hg' : g = adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
      (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)) := Subtype.ext hg
  rw [hg', weilMultiplier_reindexEquiv, weilMultiplier_sumHom]

end WeilData

end TauCeti
