/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import TauCeti.GroupTheory.GroupAction.Coinduced
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The topology of the coinduced group

Let `H` be a subgroup of a group `W`, and let `H` act on a group `A` with a topology through
`α : H →* MulAut A`. The coinduced group `MonoidHom.coinducedSubgroup α` is a subgroup of `W → A`,
and it has the topology of pointwise convergence. Evaluation at `1` is continuous.

If `H` is open and acts with continuous orbit maps, then the elements of the coinduced group are
continuous maps, and `W` acts on the coinduced group with continuous orbit maps. The first statement
only needs continuous right translations on `W`, and the second needs separately continuous
multiplication. The index of `H` need not be finite.

## Main results

* `MonoidHom.continuousMul_coinducedSubgroup`: multiplication on the coinduced group is continuous.
* `MonoidHom.continuous_coinducedEval`: evaluation at `1` is continuous.
* `MonoidHom.continuous_coe_coinducedSubgroup`: the elements of the coinduced group are continuous.
* `MonoidHom.continuous_coinducedAction_apply`: the action of `W` has continuous orbit maps.
-/

public section

namespace MonoidHom

variable {W A : Type*} [Group W] [Group A] [TopologicalSpace A] {H : Subgroup W}

/-- Multiplication on the coinduced group is continuous. -/
instance continuousMul_coinducedSubgroup [ContinuousMul A] (α : H →* MulAut A) :
    ContinuousMul α.coinducedSubgroup :=
  α.coinducedSubgroup.toSubmonoid.continuousMul

/-- Evaluation at `1` is continuous on the coinduced group. -/
theorem continuous_coinducedEval (α : H →* MulAut A) : Continuous α.coinducedEval :=
  ((continuous_apply 1).comp continuous_subtypeVal).congr fun b ↦ (coinducedEval_apply α b).symm

variable [TopologicalSpace W] (α : H →* MulAut A)

/-- For an open subgroup acting with continuous orbit maps, every element of the coinduced group is
a continuous map. -/
theorem continuous_coe_coinducedSubgroup [ContinuousConstSMul Wᵐᵒᵖ W] (hH : IsOpen (H : Set W))
    (hα : ∀ a : A, Continuous fun h ↦ α h a) (b : α.coinducedSubgroup) :
    Continuous (b : W → A) := by
  rw [H.continuous_iff_forall_continuous_mul_of_isOpen hH]
  simpa only [coinducedSubgroup_apply_mul] using fun x ↦ hα ((b : W → A) x)

/-- For an open subgroup acting with continuous orbit maps, the action on the coinduced group has
continuous orbit maps. -/
theorem continuous_coinducedAction_apply [SeparatelyContinuousMul W] (hH : IsOpen (H : Set W))
    (hα : ∀ a : A, Continuous fun h ↦ α h a) (b : α.coinducedSubgroup) :
    Continuous fun w ↦ α.coinducedAction w b := by
  refine continuous_induced_rng.2 (continuous_pi fun x ↦ ?_)
  simpa [Function.comp_def] using
    (α.continuous_coe_coinducedSubgroup hH hα b).comp (continuous_const_mul x)

end MonoidHom
