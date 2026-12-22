/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The fundamental group is a homotopy invariant

A homotopy equivalence `e : X ≃ₕ Y` induces an isomorphism `π₁(X, x) ≃* π₁(Y, e x)`.
Its forward map sends each loop class to the class of its image under `e.toFun`.
The inverse uses `e.invFun` and a change of base point along the trace of the homotopy
from `e.invFun ∘ e.toFun` to the identity.

## Main declarations

* `ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv` is the induced isomorphism.
  Its application lemma `ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_apply`
  identifies the forward map with `FundamentalGroup.map`. The inverse formula
  `ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_symm_apply` also uses
  `FundamentalGroup.fundamentalGroupMulEquivOfPath` to return to the original base point.
* `ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_refl` and
  `ContinuousMap.HomotopyEquiv.fundamentalGroupMulEquiv_trans` give the functoriality laws.
* `ContinuousMap.HomotopyEquiv.nonempty_fundamentalGroupMulEquiv` allows arbitrary base
  points when the spaces are path connected.
-/

public section

namespace ContinuousMap.HomotopyEquiv

open HomotopyGroup (pi1MulEquivFundamentalGroup)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section

variable (e : X ≃ₕ Y) (x : X)

/-- The isomorphism of fundamental groups induced by a homotopy equivalence. -/
noncomputable def fundamentalGroupMulEquiv :
    FundamentalGroup X x ≃* FundamentalGroup Y (e.toFun x) :=
  pi1MulEquivFundamentalGroup.symm.trans
    ((HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin 1) e x).trans pi1MulEquivFundamentalGroup)

/-- The induced isomorphism maps loop classes by the forward map of `e`. -/
@[simp]
theorem fundamentalGroupMulEquiv_apply (a : FundamentalGroup X x) :
    e.fundamentalGroupMulEquiv x a = FundamentalGroup.map e.toFun x a := by
  simp [fundamentalGroupMulEquiv]

/-- The inverse maps loops by `e.invFun` and changes the base point along the trace of the
homotopy from `e.invFun ∘ e.toFun` to the identity. -/
@[simp]
theorem fundamentalGroupMulEquiv_symm_apply (b : FundamentalGroup Y (e.toFun x)) :
    (e.fundamentalGroupMulEquiv x).symm b =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((e.left_inv.some.evalAt x).cast (ContinuousMap.comp_apply e.invFun e.toFun x).symm
          (ContinuousMap.id_apply x).symm)
        (FundamentalGroup.map e.invFun (e.toFun x) b) := by
  obtain ⟨a, rfl⟩ := (e.fundamentalGroupMulEquiv x).surjective b
  rw [MulEquiv.symm_apply_apply, fundamentalGroupMulEquiv_apply]
  -- The trace starts at `(e.invFun.comp e.toFun) x` and ends at `ContinuousMap.id X x`.
  -- The endpoint casts reduce to reflexivity when composition and identity are evaluated.
  simpa only [FundamentalGroup.map_comp, FundamentalGroup.map_id] using!
    (e.left_inv.some.fundamentalGroupMulEquivOfPath_evalAt_map x a).symm

/-- The forward map of a homotopy equivalence is bijective on fundamental groups. -/
theorem fundamentalGroup_map_bijective :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  rw [← funext (e.fundamentalGroupMulEquiv_apply x)]
  exact (e.fundamentalGroupMulEquiv x).bijective

/-- Triviality of the fundamental group pulls back along a homotopy equivalence. -/
theorem subsingleton_fundamentalGroup [Subsingleton (FundamentalGroup Y (e.toFun x))] :
    Subsingleton (FundamentalGroup X x) :=
  (e.fundamentalGroupMulEquiv x).injective.subsingleton

end

/-- The identity homotopy equivalence induces the identity on fundamental groups. -/
@[simp]
theorem fundamentalGroupMulEquiv_refl (x : X) :
    (refl X).fundamentalGroupMulEquiv x = MulEquiv.refl _ := by
  ext a : 1
  rw [fundamentalGroupMulEquiv_apply]
  -- The forward map of the identity equivalence is `ContinuousMap.id X` by definition.
  exact DFunLike.congr_fun (FundamentalGroup.map_id x) a

/-- The isomorphism induced by a composite is the composite of the induced isomorphisms. -/
@[simp]
theorem fundamentalGroupMulEquiv_trans {Z : Type*} [TopologicalSpace Z]
    (e : X ≃ₕ Y) (e' : Y ≃ₕ Z) (x : X) :
    (e.trans e').fundamentalGroupMulEquiv x =
      (e.fundamentalGroupMulEquiv x).trans (e'.fundamentalGroupMulEquiv (e.toFun x)) := by
  ext a : 1
  -- Spell out the application of the composite. The target base points agree only after
  -- reducing `(e.trans e').toFun` to `e'.toFun.comp e.toFun`, so `rw` misses the composite.
  change _ = e'.fundamentalGroupMulEquiv (e.toFun x) (e.fundamentalGroupMulEquiv x a)
  simp only [fundamentalGroupMulEquiv_apply]
  exact DFunLike.congr_fun (FundamentalGroup.map_comp e'.toFun e.toFun x) a

/-- For path-connected spaces, a homotopy equivalence identifies the fundamental groups at
any pair of base points. -/
theorem nonempty_fundamentalGroupMulEquiv [PathConnectedSpace X] (e : X ≃ₕ Y) (x : X) (y : Y) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) := by
  have : PathConnectedSpace Y := e.pathConnectedSpace
  exact ⟨(e.fundamentalGroupMulEquiv x).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e.toFun x) y)⟩

end ContinuousMap.HomotopyEquiv
