/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.BasepointChange

/-!
# The fundamental group action on relative homotopy groups

Base-point transport in the subspace depends only on the homotopy class of its path.
This module bundles that transport for path classes, then constructs the action of the
fundamental group of the subspace by automorphisms of the relative homotopy group.

Mathlib multiplies fundamental-group loops in reverse concatenation order. Transport along
`δ.trans γ` first transports along `δ`, then along `γ`; hence transport defines a homomorphism
to `MulAut`, with its usual composition product. No reversal of individual loops is needed.
The construction applies to every finite nonempty relative index type, without connectivity
assumptions.

## Main declarations

* `TauCeti.RelHomotopyGroup.mulEquivOfHomotopicPath`: transport by a path homotopy class.
* `TauCeti.RelHomotopyGroup.fundamentalGroupMulAut`: the fundamental-group representation
  by relative-group automorphisms, a prerequisite for the relative Hurewicz coinvariants.
-/

public section

noncomputable section

universe u v

namespace TauCeti.RelHomotopyGroup

variable {N : Type v} [Fintype N] [DecidableEq N] [Nonempty N]
  {X : BasedTopPair.{u}} {b c : X.pair.snd}

/-- A path homotopy class in the subspace induces a relative homotopy group isomorphism. -/
def mulEquivOfHomotopicPath (γ : Path.Homotopic.Quotient X.basepoint b) :
    RelHomotopyGroup N X ≃* RelHomotopyGroup N ⟨X.pair, b⟩ :=
  Quotient.lift mulEquivOfPath (fun _ _ h ↦ mulEquivOfPath_congr h) γ

/-- On a path representative, transport by its class is the native path transport. -/
@[simp]
theorem mulEquivOfHomotopicPath_mk (γ : Path X.basepoint b) :
    mulEquivOfHomotopicPath (N := N) (Path.Homotopic.Quotient.mk γ) = mulEquivOfPath γ := by
  rw [mulEquivOfHomotopicPath, ← Path.Homotopic.Quotient.mk'_eq_mk]
  exact Quotient.lift_mk _ _ _

/-- The constant path class induces the identity automorphism. -/
@[simp]
theorem mulEquivOfHomotopicPath_refl :
    mulEquivOfHomotopicPath (N := N) (X := X) (Path.Homotopic.Quotient.refl X.basepoint) =
      MulEquiv.refl (RelHomotopyGroup N X) :=
  mulEquivOfPath_refl

/-- Concatenating path classes composes their relative-group isomorphisms in path order. -/
@[simp]
theorem mulEquivOfHomotopicPath_trans (γ : Path.Homotopic.Quotient X.basepoint b)
    (δ : Path.Homotopic.Quotient b c) :
    mulEquivOfHomotopicPath (N := N) (γ.trans δ) =
      (mulEquivOfHomotopicPath γ).trans
        (mulEquivOfHomotopicPath (X := ⟨X.pair, b⟩) δ) := by
  refine Quotient.inductionOn₂ γ δ fun γ δ ↦ ?_
  exact mulEquivOfPath_trans γ δ

/-- Reversing a path class gives the inverse relative-group isomorphism. -/
@[simp]
theorem mulEquivOfHomotopicPath_symm (γ : Path.Homotopic.Quotient X.basepoint b) :
    (mulEquivOfHomotopicPath (N := N) γ).symm =
      mulEquivOfHomotopicPath (X := ⟨X.pair, b⟩) γ.symm := by
  refine Quotient.inductionOn γ fun γ ↦ ?_
  exact mulEquivOfPath_symm γ

/-- The fundamental group of the subspace acts on the relative homotopy group by automorphisms.
The multiplication law uses Mathlib's reverse-concatenation convention for fundamental loops. -/
def fundamentalGroupMulAut :
    FundamentalGroup X.pair.snd X.basepoint →* MulAut (RelHomotopyGroup N X) where
  toFun γ := mulEquivOfHomotopicPath γ.asHom
  map_one' := mulEquivOfHomotopicPath_refl
  map_mul' γ δ := by
    change mulEquivOfHomotopicPath (δ.asHom.trans γ.asHom) =
      mulEquivOfHomotopicPath γ.asHom * mulEquivOfHomotopicPath δ.asHom
    rw [mulEquivOfHomotopicPath_trans]
    rfl

/-- A fundamental loop represented by a path acts by the existing base-point transport. -/
@[simp]
theorem fundamentalGroupMulAut_mk_apply (γ : Path X.basepoint X.basepoint)
    (a : RelHomotopyGroup N X) :
    fundamentalGroupMulAut (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) a =
      transport γ a := by
  change mulEquivOfHomotopicPath (Path.Homotopic.Quotient.mk γ) a = transport γ a
  rw [mulEquivOfHomotopicPath_mk, mulEquivOfPath_apply]

end TauCeti.RelHomotopyGroup
