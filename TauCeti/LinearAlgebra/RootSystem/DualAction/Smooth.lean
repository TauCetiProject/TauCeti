/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Smoothness of the dual action

Let a topological group `Γ` act on a root pairing `P` by `μ : Γ →* P.Aut`. The coweight
representation `P.dualGaloisRepresentation μ` is smooth (`Representation.IsSmooth`) when every
coweight has an open stabilizer. This holds when `μ` has open kernel, for instance for the action of
an absolute Galois group which is trivialized by a finite extension
(`RootPairing.isOpen_ker_dualGaloisAction_of_eq_comp_restrictNormalHom`). For the trivial action it
is the general fact that trivial representations are smooth.

## Main results

* `RootPairing.isSmooth_dualGaloisRepresentation_of_isOpen_ker`: an action with open kernel is
  smooth on coweights.
* `RootPairing.isOpen_ker_of_isSmooth`: conversely, if the coweight space is finitely generated, an
  action which is smooth on coweights has open kernel. If `Γ` is moreover compact, it acts by
  automorphisms of finite order (`RootPairing.isOfFinOrder_of_isSmooth`).
* `RootPairing.isSmooth_dualGaloisRepresentation_comp_subtype`: smoothness passes to subgroups.
* `RootPairing.isSmooth_fundamentalGroupRepresentation`: the action on the algebraic fundamental
  group is smooth when that on cocharacters is.
-/

public section

open Representation

namespace RootPairing

variable {ι R M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Group Γ] [TopologicalSpace Γ]

section CommRing

variable [CommRing R] [Module R M] [Module R N] (P : RootPairing ι R M N) (μ : Γ →* P.Aut)

/-- An action with open kernel, such as a Galois action trivialized by a finite extension, is
smooth on coweights. -/
theorem isSmooth_dualGaloisRepresentation_of_isOpen_ker [SeparatelyContinuousMul Γ]
    (h : IsOpen (μ.ker : Set Γ)) : IsSmooth (P.dualGaloisRepresentation μ) :=
  isSmooth_of_isOpen_of_forall_apply_eq h fun σ hσ x ↦ by
    rw [dualGaloisRepresentation_apply, dualGaloisAction_apply, MonoidHom.mem_ker.mp hσ, map_one,
      one_smul]

/-- An action which is smooth on a finitely generated coweight space has open kernel. -/
theorem isOpen_ker_of_isSmooth [Module.Finite R N] [IsSmooth (P.dualGaloisRepresentation μ)] :
    IsOpen (μ.ker : Set Γ) := by
  have hinj : Function.Injective (Representation.ofDistribMulAction R P.flip.Aut N) := fun _ _ h ↦
    FaithfulSMul.eq_of_smul_eq_smul (LinearMap.congr_fun h)
  have h : P.dualGaloisRepresentation μ =
      (Representation.ofDistribMulAction R P.flip.Aut N).comp (dualGaloisAction μ) :=
    MonoidHom.ext fun γ ↦ LinearMap.ext (P.dualGaloisRepresentation_apply μ γ)
  rw [← ker_dualGaloisAction, ← MonoidHom.ker_comp_of_injective_of_monoid _ _ hinj, ← h]
  exact IsSmooth.isOpen_ker

/-- A compact group whose action is smooth on a finitely generated coweight space acts by
automorphisms of finite order. -/
theorem isOfFinOrder_of_isSmooth [SeparatelyContinuousMul Γ] [CompactSpace Γ] [Module.Finite R N]
    [IsSmooth (P.dualGaloisRepresentation μ)] (γ : Γ) : IsOfFinOrder (μ γ) := by
  have := μ.ker.quotient_finite_of_isOpen (P.isOpen_ker_of_isSmooth μ)
  simpa using (QuotientGroup.kerLift μ).isOfFinOrder (isOfFinOrder_of_finite (γ : Γ ⧸ μ.ker))

/-- The restriction to a subgroup of an action smooth on coweights is smooth on coweights. -/
instance isSmooth_dualGaloisRepresentation_comp_subtype [IsSmooth (P.dualGaloisRepresentation μ)]
    (H : Subgroup Γ) : IsSmooth (P.dualGaloisRepresentation (μ.comp H.subtype)) := by
  rw [dualGaloisRepresentation_comp]
  infer_instance

end CommRing

/-- The action on the algebraic fundamental group is smooth when that on cocharacters is. -/
instance isSmooth_fundamentalGroupRepresentation [SeparatelyContinuousMul Γ]
    (P : RootPairing ι ℤ M N) (μ : Γ →* P.Aut) [IsSmooth (P.dualGaloisRepresentation μ)] :
    IsSmooth (P.fundamentalGroupRepresentation μ) := by
  have h (ρ' : Subrepresentation (P.dualGaloisRepresentation μ)) : IsSmooth ρ'.quotient :=
    inferInstance
  rw [fundamentalGroupRepresentation_eq_quotient]
  exact h _

end RootPairing
