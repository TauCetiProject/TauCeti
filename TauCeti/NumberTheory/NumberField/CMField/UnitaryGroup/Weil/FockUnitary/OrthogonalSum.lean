/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal

/-!
# Components of block diagonal real points

Let `Φ` be a CM type of `E`. The block-diagonal embedding
`TauCeti.infiniteAdelicUnitaryGroup.sumHom` sends a pair `(p₁, p₂)` of real points of the unitary
groups of `s` and `s'` to a real point of the unitary group of `Sum.elim s s'`. Its component at an
infinite place `w`, read through `Φ_w` as an element of the unitary group of the Fock model, is the
block diagonal matrix of the components of `p₁` and `p₂`.

## Main results

* `TauCeti.coe_fockUnitaryAt_sumHom`: `(sumHom (p₁, p₂))_w = diag((p₁)_w, (p₂)_w)`.

## References

Adapted from a step of the proof of `New.Exchange.isPeriodIdentity` in
`src/New/Determinant/Exchange/RealVectors.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open NumberField Matrix

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

/-- The components of a block diagonal real point are block diagonal. -/
theorem coe_fockUnitaryAt_sumHom {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ} (w : InfinitePlace E)
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    (((fockUnitaryAt Φ w (Sum.elim s s') (infiniteAdelicUnitaryGroup.sumHom E s s' p) :
        GL (ι ⊕ κ) ℂ)) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
      fromBlocks ((fockUnitaryAt Φ w s p.1 : GL ι ℂ) : Matrix ι ι ℂ) 0 0
        ((fockUnitaryAt Φ w s' p.2 : GL κ ℂ) : Matrix κ κ ℂ) := by
  simp [CMType.coe_unitaryAt, coe_fromBlocksGL, fromBlocks_map]

end TauCeti
