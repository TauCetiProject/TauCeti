/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import Mathlib.Topology.Algebra.Monoid.Defs
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Base change of actions of topological groups on affine groups

Let `Γ` be a group with a topology for which multiplication is separately continuous, for instance a
topological group. Let `Γ` act on an affine group `Spec H` over `k`, and let `K` be a `k`-algebra.
This file contains the topological properties of the action of `Γ` on the base change of `Spec H` to
`K` (`TauCeti.CommHopfAlgCat.baseChangeAction`).

## Main results

* `TauCeti.CommHopfAlgCat.isOpen_ker_baseChangeAction`: the base change of an action with open
  kernel has open kernel.
-/

public section

open CategoryTheory

universe u v x

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] (K : Type x) [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ]

/-- The base change of an action with open kernel has open kernel, for a group `Γ` with separately
continuous multiplication. For an action through a homomorphism `η`, use it for `ρ.comp η`, with
`TauCeti.CommHopfAlgCat.baseChangeAction_comp`. -/
theorem isOpen_ker_baseChangeAction {ρ : Γ →* Aut H} (hρ : IsOpen (ρ.ker : Set Γ)) :
    IsOpen ((baseChangeAction K ρ).ker : Set Γ) := by
  rw [← MonoidHom.id_comp ρ, baseChangeAction_comp]
  exact MonoidHom.isOpen_ker_comp_left hρ _

end TauCeti.CommHopfAlgCat
