/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Smooth

/-!
# Smoothness of the Galois representations of an absolute root datum

Let `D` be an absolute root datum of a reductive group `G` over a field `k`, and let `f` be a
continuous homomorphism from a topological group `Γ` to the absolute Galois group of `k`. The Galois
action on the based root datum factors through a finite Galois group, so its kernel is open. The
representations of `Γ` on the cocharacter lattice and on the algebraic fundamental group `π₁(G)`
are therefore smooth (`Representation.IsSmooth`).

## Main results

* `TauCeti.AbsoluteRootData.isSmooth_dualGaloisRepresentation_galoisAction` and
  `TauCeti.AbsoluteRootData.isSmooth_dualGaloisRepresentation_galoisAction_comp`: the
  representations of the absolute Galois group and of `Γ` on the cocharacter lattice are smooth.
* `TauCeti.AbsoluteRootData.isSmooth_fundamentalGroupRepresentation` and
  `TauCeti.AbsoluteRootData.isSmooth_fundamentalGroupRepresentation_comp`: the representations of
  the absolute Galois group and of `Γ` on `π₁(G)` are smooth.
-/

public section

open Representation RootPairing

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y Γ : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- The representation of the absolute Galois group on the cocharacter lattice given by the based
root datum is smooth. -/
instance isSmooth_dualGaloisRepresentation_galoisAction :
    IsSmooth (D.rootDatum.dualGaloisRepresentation D.galoisAction) :=
  isSmooth_dualGaloisRepresentation_of_isOpen_ker _ _ D.isOpen_ker_galoisAction

/-- The representation of the absolute Galois group on the algebraic fundamental group is smooth. -/
instance isSmooth_fundamentalGroupRepresentation : IsSmooth D.fundamentalGroupRepresentation := by
  rw [fundamentalGroupRepresentation_eq_galoisAction]
  infer_instance

variable [Group Γ] [TopologicalSpace Γ] (f : Γ →ₜ* Field.absoluteGaloisGroup k)

/-- The representation of `Γ` on the cocharacter lattice given by the based root datum is smooth. -/
instance isSmooth_dualGaloisRepresentation_galoisAction_comp :
    IsSmooth (D.rootDatum.dualGaloisRepresentation (D.galoisAction.comp f.toMonoidHom)) := by
  rw [dualGaloisRepresentation_comp]
  exact IsSmooth.comp f.continuous_toFun

/-- The representation of `Γ` on the algebraic fundamental group is smooth. -/
instance isSmooth_fundamentalGroupRepresentation_comp :
    IsSmooth (D.fundamentalGroupRepresentation.comp f.toMonoidHom) :=
  IsSmooth.comp f.continuous_toFun

end TauCeti.AbsoluteRootData
