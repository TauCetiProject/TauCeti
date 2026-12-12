/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.BasepointChange

/-!
# The fundamental group action on relative homotopy groups

The representation uses `RelHomotopyGroup.mulEquivOfPath`, its homotopy-invariance and
composition laws from `Relative.BasepointChange`, and the path-class transport API there.
Mathlib's `FundamentalGroup.mul_def` multiplies loops in reverse concatenation order.
Transport along `δ.trans γ` first transports along `δ`, then along `γ`, agreeing with the
composition product of `MulAut`. No reversal of individual loops is needed.

This supplies the action defining the relative Hurewicz quotient in
GeneralAlgebraicKTheoryPartII §4.30b's Whitehead theorem for abelian spaces input. The action
requires no connectivity assumptions; the quotient comparison is further work.

## Main declarations

* `TauCeti.RelHomotopyGroup.fundamentalGroupMulAut`: the fundamental-group representation.
* `TauCeti.RelHomotopyGroup.fundamentalGroupMulAut_apply`: evaluation at any loop class.
-/

public section

noncomputable section

universe u v

namespace TauCeti.RelHomotopyGroup

variable {N : Type v} [Fintype N] [DecidableEq N] [Nonempty N]
  {X : BasedTopPair.{u}}

/-- The fundamental group of the subspace acts by relative-group automorphisms. -/
def fundamentalGroupMulAut :
    FundamentalGroup X.pair.snd X.basepoint →* MulAut (RelHomotopyGroup N X) where
  toFun γ := γ.asHom.mulEquivOfPathClass
  map_one' := Path.Homotopic.Quotient.mulEquivOfPathClass_refl
  map_mul' γ δ := by
    rw [FundamentalGroup.mul_def]
    -- Forgetting the fundamental-loop wrapper exposes the reverse concatenated path class.
    change (δ.asHom.trans γ.asHom).mulEquivOfPathClass =
      γ.asHom.mulEquivOfPathClass * δ.asHom.mulEquivOfPathClass
    rw [Path.Homotopic.Quotient.mulEquivOfPathClass_trans]
    ext a
    rw [MulEquiv.trans_apply, MulAut.mul_apply]

/-- Evaluate the representation at any fundamental-group element by its path class. -/
@[simp]
theorem fundamentalGroupMulAut_apply (γ : FundamentalGroup X.pair.snd X.basepoint) :
    fundamentalGroupMulAut (N := N) γ = γ.asHom.mulEquivOfPathClass := by
  -- Expose only the underlying homomorphism function before reducing the definition.
  change (fundamentalGroupMulAut (N := N)).toFun γ = γ.asHom.mulEquivOfPathClass
  dsimp only [fundamentalGroupMulAut]

end TauCeti.RelHomotopyGroup

namespace Path

open TauCeti

variable {N : Type v} [Fintype N] [DecidableEq N] [Nonempty N]
  {X : BasedTopPair.{u}}

/-- A fundamental loop represented by a path acts by native base-point transport. -/
@[simp]
theorem fundamentalGroupMulAut_mk_apply (γ : Path X.basepoint X.basepoint)
    (a : RelHomotopyGroup N X) :
    RelHomotopyGroup.fundamentalGroupMulAut
      (FundamentalGroup.fromPath (Homotopic.Quotient.mk γ)) a =
        RelHomotopyGroup.transport γ a := by
  rw [RelHomotopyGroup.fundamentalGroupMulAut_apply]
  -- Forgetting the fromPath wrapper leaves exactly the given path homotopy class.
  change (Homotopic.Quotient.mk γ).mulEquivOfPathClass a = RelHomotopyGroup.transport γ a
  rw [mulEquivOfPathClass_mk, RelHomotopyGroup.mulEquivOfPath_apply]

end Path
