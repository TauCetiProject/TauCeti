/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic

/-!
# The loops act on a constant local system through the augmentation

Let `N` be a module over a commutative ring `R`. The constant local system with fibre `N` on a space
`X`, read at a point `x` as a DG local system concentrated in degree zero
(`TauCeti.classicalDGLocalSystem`), is the trivial DG local system `N`: the chains `C_*(Ω_x X; R)`
on the Moore loops act on it through their augmentation. This is the hypothesis under which twisted
complexes only see the augmented twisting cocycle.

## Main results

* `TauCeti.classicalAction_constantFunctor`: the action of a chain `a` on the fibre `N` is
  multiplication by its augmentation.
* `TauCeti.op_smul_constantFunctor`: the same, on elements.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.8.
-/

public section

open MulOpposite

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X} (N : ModuleCat.{w} R)

/-- **The chains on the Moore loops act on a constant local system through their augmentation.** -/
theorem classicalAction_constantFunctor (a : loopChainAlgebra X x R) :
    classicalAction (x := x) ((LocalCoefficientSystem.constantFunctor X).obj N) (op a) =
      loopChainAugmentation X x R a • LinearMap.id := by
  rw [classicalAction_op_apply, ← augmentation_loopChainToGroupAlgebra]
  induction loopChainToGroupAlgebra X x R a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, unop_zero, map_zero, zero_smul]
  | add b c hb hc => rw [map_add, unop_add, hb, hc, map_add, add_smul]
  | single g r =>
    -- Transport in the constant system is the identity, so every class of loops acts trivially.
    rw [MonoidAlgebra.lift_single, LocalCoefficientSystem.fiberRightAction_apply, unop_smul,
      unop_op, MonoidAlgebra.augmentation_single,
      LocalCoefficientSystem.constant_monodromyRepresentation]
    exact congrArg (r • ·) (Representation.isTrivial_def (Representation.trivial R _ N) g⁻¹)

/-- **The chains on the Moore loops act on a constant local system through their augmentation**, on
elements of the fibre. -/
theorem op_smul_constantFunctor (a : loopChainAlgebra X x R)
    (m : ((LocalCoefficientSystem.constantFunctor X).obj N).obj (FundamentalGroupoid.mk x)) :
    op a • m = loopChainAugmentation X x R a • m := by
  rw [op_smul_eq_classicalAction, classicalAction_constantFunctor, LinearMap.smul_apply,
    LinearMap.id_apply]

end TauCeti
