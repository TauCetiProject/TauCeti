/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange.Composition
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Fundamental group automorphisms along paths

A path from a basepoint to its image under a self-homeomorphism identifies the induced map
with an automorphism of the fundamental group at the original basepoint. Concatenation
controls composition, and changing a path changes the result by an inner automorphism.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, §8.1.
-/

public section

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The automorphism induced by a self-homeomorphism followed by transport back along a path
from the original basepoint to its image. -/
noncomputable def _root_.Homeomorph.homeomorphMulAutOfPath (f : X ≃ₜ X) (δ : Path x (f x)) :
    MulAut (FundamentalGroup X x) :=
  (homeomorphMulEquiv f x).trans (fundamentalGroupMulEquivOfPath δ).symm

/-- The corresponding image loop runs along the chosen path, then along the image loop,
then back along the chosen path. -/
theorem _root_.Homeomorph.homeomorphMulAutOfPath_apply (f : X ≃ₜ X) (δ : Path x (f x))
    (g : FundamentalGroup X x) :
    Homeomorph.homeomorphMulAutOfPath f δ g =
      (fundamentalGroupMulEquivOfPath δ).symm (map (f : C(X, X)) x g) := by
  rw [Homeomorph.homeomorphMulAutOfPath, MulEquiv.trans_apply, homeomorphMulEquiv_apply,
    mapOfEq_rfl]

/-- The image of a represented loop is the class of the chosen path, the image loop,
and the reverse path, in that order. -/
theorem _root_.Homeomorph.homeomorphMulAutOfPath_fromPath (f : X ≃ₜ X)
    (δ : Path x (f x)) (γ : Path x x) :
    Homeomorph.homeomorphMulAutOfPath f δ (fromPath (Path.Homotopic.Quotient.mk γ)) =
      fromPath (Path.Homotopic.Quotient.mk (δ.trans ((γ.map f.continuous).trans δ.symm))) := by
  rw [Homeomorph.homeomorphMulAutOfPath_apply, TauCeti.FundamentalGroup.map_fromPath,
    fundamentalGroupMulEquivOfPath_symm_apply,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

/-- Transport back along a second path postcomposes the automorphism by conjugation with the
loop traversing the first path and then reversing the second. -/
theorem _root_.Homeomorph.homeomorphMulAutOfPath_change (f : X ≃ₜ X) (δ δ' : Path x (f x)) :
    Homeomorph.homeomorphMulAutOfPath f δ' =
      MulAut.conj (fromPath (Path.Homotopic.Quotient.mk (δ.trans δ'.symm))) *
        Homeomorph.homeomorphMulAutOfPath f δ := by
  rw [← fundamentalGroupMulEquivOfPath_eq_conj, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_symm]
  ext g : 1
  simp only [MulAut.mul_apply, Homeomorph.homeomorphMulAutOfPath_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]

/-- The path for a composite traverses the chosen path for the first homeomorphism followed
by its image of the path for the second homeomorphism. -/
theorem _root_.Homeomorph.homeomorphMulAutOfPath_mul (f g : X ≃ₜ X)
    (δ : Path x (f x)) (ε : Path x (g x)) :
    Homeomorph.homeomorphMulAutOfPath (f * g) (δ.trans (ε.map f.continuous)) =
      Homeomorph.homeomorphMulAutOfPath f δ * Homeomorph.homeomorphMulAutOfPath g ε := by
  refine MulEquiv.ext fun a ↦ ?_
  calc
    _ = (fundamentalGroupMulEquivOfPath (δ.trans (ε.map f.continuous))).symm
        (map ((f : C(X, X)).comp (g : C(X, X))) x a) :=
      Homeomorph.homeomorphMulAutOfPath_apply (x := x) (f * g) (δ.trans (ε.map f.continuous)) a
    _ = (fundamentalGroupMulEquivOfPath δ).symm
        (map (f : C(X, X)) x ((fundamentalGroupMulEquivOfPath ε).symm (map (g : C(X, X)) x a))) :=
      ContinuousMap.map_comp_transport_symm (f : C(X, X)) (g : C(X, X)) δ ε a
    _ = Homeomorph.homeomorphMulAutOfPath f δ (Homeomorph.homeomorphMulAutOfPath g ε a) := by
      rw [Homeomorph.homeomorphMulAutOfPath_apply g ε, Homeomorph.homeomorphMulAutOfPath_apply f δ]
    _ = _ := rfl

/-- Reversing the image of the path under the inverse homeomorphism gives the path for
the inverse automorphism. -/
theorem _root_.Homeomorph.homeomorphMulAutOfPath_symm (f : X ≃ₜ X) (δ : Path x (f x)) :
    Homeomorph.homeomorphMulAutOfPath f.symm
        ((δ.map f.symm.continuous).cast rfl (f.symm_apply_apply x).symm).symm =
      (Homeomorph.homeomorphMulAutOfPath f δ)⁻¹ := by
  let β : Path (f.symm x) x := (δ.map f.symm.continuous).cast rfl (f.symm_apply_apply x).symm
  refine MulEquiv.ext fun a ↦ ?_
  calc
    _ = (fundamentalGroupMulEquivOfPath β.symm).symm (map (f.symm : C(X, X)) x a) :=
      Homeomorph.homeomorphMulAutOfPath_apply f.symm β.symm a
    _ = fundamentalGroupMulEquivOfPath β (map (f.symm : C(X, X)) x a) := by
      rw [fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_symm]
    _ = (homeomorphMulEquiv f x).symm (fundamentalGroupMulEquivOfPath δ a) := by
      rw [homeomorphMulEquiv_symm_apply]
      have h := mapOfEq_fundamentalGroupMulEquivOfPath (f.symm : C(X, X))
        (rfl : f.symm x = f.symm x) (f.symm_apply_apply x) δ a
      simpa only [mapOfEq_rfl, β] using h.symm
    _ = _ := rfl

/-- For the identity homeomorphism, a loop used for the path gives conjugation by its inverse.
The inverse reflects Mathlib's reverse path order for fundamental group multiplication. -/
theorem _root_.Path.homeomorphMulAutOfPath_one_loop (δ : Path x x) :
    Homeomorph.homeomorphMulAutOfPath (1 : X ≃ₜ X) δ =
      MulAut.conj (fromPath (Path.Homotopic.Quotient.mk δ))⁻¹ := by
  ext a : 1
  calc
    _ = (fundamentalGroupMulEquivOfPath δ).symm (map (ContinuousMap.id X) x a) :=
      Homeomorph.homeomorphMulAutOfPath_apply (x := x) (1 : X ≃ₜ X) δ a
    _ = (fundamentalGroupMulEquivOfPath δ).symm a :=
      congrArg (fundamentalGroupMulEquivOfPath δ).symm (DFunLike.congr_fun (map_id x) a)
    _ = _ := by
      rw [fundamentalGroupMulEquivOfPath_eq_conj, map_inv]
      rfl

/-- The identity homeomorphism with the constant path gives the identity automorphism. -/
@[simp]
theorem _root_.TauCeti.homeomorphMulAutOfPath_one (x : X) :
    Homeomorph.homeomorphMulAutOfPath (1 : X ≃ₜ X) (Path.refl x) = 1 := by
  ext a : 1
  calc
    _ = (fundamentalGroupMulEquivOfPath (Path.refl x)).symm (map (ContinuousMap.id X) x a) :=
      Homeomorph.homeomorphMulAutOfPath_apply (x := x) (1 : X ≃ₜ X) (Path.refl x) a
    _ = (fundamentalGroupMulEquivOfPath (Path.refl x)).symm a :=
      congrArg _ (DFunLike.congr_fun (map_id x) a)
    _ = _ := by rw [fundamentalGroupMulEquivOfPath_refl]; rfl

/-- Appending the trace of a homotopy to the chosen path leaves the induced automorphism
unchanged. -/
theorem _root_.ContinuousMap.Homotopy.homeomorphMulAutOfPath_homotopy {f g : X ≃ₜ X}
    (H : (f : C(X, X)).Homotopy (g : C(X, X))) (δ : Path x (f x)) :
    g.homeomorphMulAutOfPath (δ.trans (H.evalAt x)) = f.homeomorphMulAutOfPath δ := by
  ext a : 1
  simp only [Homeomorph.homeomorphMulAutOfPath_apply, fundamentalGroupMulEquivOfPath_trans,
    MulEquiv.symm_trans_apply]
  rw [← H.fundamentalGroupMulEquivOfPath_evalAt_map x a, MulEquiv.symm_apply_apply]

/-- The final homeomorphism of a homotopy from the identity induces the inner automorphism
determined by the basepoint trace and the chosen return path. -/
theorem _root_.ContinuousMap.Homotopy.homeomorphMulAutOfPath_eq_conj_of_homotopy {f : X ≃ₜ X}
    (H : (ContinuousMap.id X).Homotopy (f : C(X, X))) (δ : Path x (f x)) :
    Homeomorph.homeomorphMulAutOfPath f δ =
      MulAut.conj (fromPath (Path.Homotopic.Quotient.mk ((H.evalAt x).trans δ.symm))) := by
  let η : Path x (f x) := H.evalAt x
  have h : Homeomorph.homeomorphMulAutOfPath f η = 1 := by
    ext a : 1
    have hm : fundamentalGroupMulEquivOfPath η (map (ContinuousMap.id X) x a) =
        map (f : C(X, X)) x a := H.fundamentalGroupMulEquivOfPath_evalAt_map x a
    have hm' : fundamentalGroupMulEquivOfPath η a = map (f : C(X, X)) x a :=
      (congrArg (fundamentalGroupMulEquivOfPath η) (DFunLike.congr_fun (map_id x) a)).symm.trans hm
    rw [Homeomorph.homeomorphMulAutOfPath_apply, ← hm', MulEquiv.symm_apply_apply, MulAut.one_apply]
  calc
    _ = MulAut.conj (fromPath (Path.Homotopic.Quotient.mk (η.trans δ.symm))) *
        Homeomorph.homeomorphMulAutOfPath f η := Homeomorph.homeomorphMulAutOfPath_change f η δ
    _ = MulAut.conj (fromPath (Path.Homotopic.Quotient.mk (η.trans δ.symm))) := by rw [h, mul_one]
    _ = _ := rfl

/-- The fundamental group action of self-homeomorphisms fixing the basepoint. -/
noncomputable def _root_.TauCeti.basedHomeomorphAction (x : X) :
    MulAction.stabilizer (X ≃ₜ X) x →* MulAut (FundamentalGroup X x) where
  toFun f := homeomorphMulEquivOfEq f.val (f.property : f.val x = x)
  map_one' := by
    refine MulEquiv.ext fun a ↦ ?_
    exact (homeomorphMulEquivOfEq_apply (1 : X ≃ₜ X) (rfl : (1 : X ≃ₜ X) x = x) a).trans
      (mapOfEq_id rfl a)
  map_mul' f g := by
    refine MulEquiv.ext fun a ↦ ?_
    let F := (f.val : C(X, X))
    let G := (g.val : C(X, X))
    have hf : F x = x := f.property
    have hg : G x = x := g.property
    have hfg : (F.comp G) x = x := (congrArg F hg).trans hf
    calc
      _ = mapOfEq (F.comp G) hfg a := homeomorphMulEquivOfEq_apply (f.val * g.val) hfg a
      _ = mapOfEq F hf (mapOfEq G hg a) := (mapOfEq_comp F G hg hf a).symm
      _ = _ := ((congrArg (mapOfEq F hf)
        (homeomorphMulEquivOfEq_apply g.val hg a).symm).trans
        (homeomorphMulEquivOfEq_apply f.val hf _).symm)

/-- The based action is the map induced on loops by the given homeomorphism. -/
theorem _root_.TauCeti.basedHomeomorphAction_apply (x : X) (f : MulAction.stabilizer (X ≃ₜ X) x)
    (a : FundamentalGroup X x) :
    TauCeti.basedHomeomorphAction x f a = mapOfEq (f.val : C(X, X)) (f.property : f.val x = x) a :=
  homeomorphMulEquivOfEq_apply _ _ _


/-- For a homeomorphism fixing the basepoint, the based action agrees with using the
constant path. -/
theorem _root_.TauCeti.basedHomeomorphAction_eq_homeomorphMulAutOfPath (x : X)
    (f : MulAction.stabilizer (X ≃ₜ X) x) :
    TauCeti.basedHomeomorphAction x f =
      f.val.homeomorphMulAutOfPath ((Path.refl x).cast rfl (f.property : f.val x = x)) := by
  refine MulEquiv.ext fun a ↦ ?_
  have hf : f.val x = x := f.property
  exact (TauCeti.basedHomeomorphAction_apply x f a).trans
    ((ContinuousMap.mapOfEq_eq_transport_const_symm (f.val : C(X, X)) hf a).symm.trans
      (Homeomorph.homeomorphMulAutOfPath_apply f.val ((Path.refl x).cast rfl hf) a).symm)

end FundamentalGroup
