/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.ZeroDifferential
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal

/-!
# The cohomology of a classical local system

A classical local system `L` on `X`, read at `x` as a DG local system
(`TauCeti.classicalDGLocalSystem`), has fibre `L(x)` with zero differential. So the cohomology of
the DG module is `L(x)` itself (`TauCeti.classicalDGLocalSystemCohomologyEquiv`).

The chains on the based loops act on `L(x)` through the monodromy. If every loop acts as its
inverse does, as for the permutation local system of a double cover, then reversing the loops does
not change the action of a chain (`TauCeti.classicalAction_unop_loopChainReversal`).

## Main definitions

* `TauCeti.classicalDGLocalSystemCohomologyEquiv`: the fibre `L(x)` is the cohomology of the DG
  local system of `L`.

## Main results

* `TauCeti.classicalAction_unop_loopChainReversal`: a chain and its reversal act alike on the fibre
  of a local system whose monodromies are involutions.
-/

public section

open MulOpposite

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} (x : X)

/-- **The cohomology of a classical local system is its fibre**: the linear equivalence sending an
element of `L(x)` to its class. -/
noncomputable def classicalDGLocalSystemCohomologyEquiv (L : LocalCoefficientSystem.{u, u, w} R X) :
    L.obj (FundamentalGroupoid.mk x) ≃ₗ[R]
      (classicalDGLocalSystem x L).isDGRightModule.Cohomology :=
  (isDGRightModule_fiber L).cohomologyEquivOfEqZero rfl

/-- The equivalence of the fibre `L(x)` with the cohomology of the DG local system of `L` sends an
element to its class. -/
theorem classicalDGLocalSystemCohomologyEquiv_apply (L : LocalCoefficientSystem.{u, u, w} R X)
    (a : L.obj (FundamentalGroupoid.mk x)) :
    classicalDGLocalSystemCohomologyEquiv x L a =
      Submodule.Quotient.mk (⟨a, (isDGRightModule_fiber L).mem_cycles.2 (LinearMap.zero_apply a)⟩ :
        (isDGRightModule_fiber L).cycles) :=
  (isDGRightModule_fiber L).cohomologyEquivOfEqZero_apply rfl a

variable {x}

/-- **Reversing the loops does not change the action on a local system with involutive
monodromy.** If every loop at `x` acts on the fibre `L(x)` as its inverse does, a chain on the
Moore loops and its reversal act on `L(x)` by the same endomorphism. -/
theorem classicalAction_unop_loopChainReversal (L : LocalCoefficientSystem.{u, u, w} R X)
    (hL : ∀ g : FundamentalGroup X x, LocalCoefficientSystem.monodromyRepresentation L x g⁻¹ =
      LocalCoefficientSystem.monodromyRepresentation L x g)
    (a : loopChainAlgebra X x R) :
    classicalAction L (op (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace X x) R) (loopChainReversal X x R a))) =
      classicalAction L (op a) := by
  rw [classicalAction_op_apply, classicalAction_op_apply,
    loopChainToGroupAlgebra_unop_loopChainReversal]
  congr 1
  induction loopChainToGroupAlgebra X x R a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
  | single g r => simp [MonoidAlgebra.lift_single, hL]

end TauCeti
