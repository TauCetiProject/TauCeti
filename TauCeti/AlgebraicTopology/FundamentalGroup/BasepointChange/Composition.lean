/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Composition of basepoint-adjusted fundamental group maps

Transport along a chosen path lets the induced map of a continuous map land at a prescribed
basepoint. The maps compose along image paths and agree with the usual `mapOfEq` when the
chosen path is constant.
-/

public section

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

/-- Transporting a composite induced map back along the composite path agrees with
transporting each induced map back in turn. -/
theorem _root_.ContinuousMap.map_comp_transport_symm (f : C(Y, Z)) (g : C(X, Y)) (δ : Path z (f y))
    (ε : Path y (g x)) (a : FundamentalGroup X x) :
    (fundamentalGroupMulEquivOfPath (δ.trans (ε.map f.continuous))).symm (map (f.comp g) x a) =
      (fundamentalGroupMulEquivOfPath δ).symm
        (map f y ((fundamentalGroupMulEquivOfPath ε).symm (map g x a))) := by
  let Tδ := fundamentalGroupMulEquivOfPath δ
  let Tε := fundamentalGroupMulEquivOfPath ε
  let Tεf := fundamentalGroupMulEquivOfPath (ε.map f.continuous)
  have hmap : map (f.comp g) x a = map f (g x) (map g x a) :=
    DFunLike.congr_fun (map_comp f g x) a
  have hnat : Tεf.symm (map f (g x) (map g x a)) = map f y (Tε.symm (map g x a)) := by
    have h := map_fundamentalGroupMulEquivOfPath f ε (Tε.symm (map g x a))
    rw [MulEquiv.apply_symm_apply] at h
    exact (congrArg Tεf.symm h).trans (Tεf.symm_apply_apply _)
  calc
    _ = Tδ.symm (Tεf.symm (map (f.comp g) x a)) :=
      congrArg (fun K : FundamentalGroup Z z ≃* FundamentalGroup Z (f (g x)) ↦
        K.symm (map (f.comp g) x a)) (fundamentalGroupMulEquivOfPath_trans δ (ε.map f.continuous))
    _ = _ := congrArg Tδ.symm ((congrArg Tεf.symm hmap).trans hnat)

/-- Transport back along the constant path cast by a basepoint equality agrees with
`mapOfEq`. -/
theorem _root_.ContinuousMap.mapOfEq_eq_transport_const_symm (f : C(X, Y)) (h : f x = y)
    (a : FundamentalGroup X x) :
    (fundamentalGroupMulEquivOfPath ((Path.refl y).cast rfl h)).symm (map f x a) =
      mapOfEq f h a := by
  subst y
  rw [Path.cast_rfl_rfl, fundamentalGroupMulEquivOfPath_refl, mapOfEq_rfl]
  rfl

end FundamentalGroup
