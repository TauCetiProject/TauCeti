/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup

/-!
# An explicit positive generator of the fundamental group of a lens space

The path on the unit sphere rotates coordinate `i` through the least-residue fraction
`ℓᵢ / m` of a turn. Its projection is a loop. Its lift from the chosen point ends
at the image of that point under the deck transformation indexed by `1 : ZMod m`.
This fixes the generator with its sign, including for the scalar lens action on the
three-sphere. For `m = 1` the least residues vanish and the lift is constant.
When `k = 0` the covering still computes monodromy, but the lens space is a circle
and the assertion about the order of the loop requires `1 ≤ k`.

## Main results

* `TauCeti.LensSpace.generatorLift_const_one` identifies the lift for weights all one.
* `TauCeti.LensSpace.fundamentalGroupMulEquiv_generatorLoop` identifies the loop with
  the residue one.
* `TauCeti.LensSpace.orderOf_generatorLoop` computes its order in the fundamental group.
-/

public section

open Metric
open scoped unitInterval

noncomputable section

namespace TauCeti.LensSpace

variable (m : ℕ) {k : ℕ} (ℓ : Fin (k + 1) → (ZMod m)ˣ)
  (w : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)

private def partialRotation (t : I) :
    EuclideanSpace ℂ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    rotation (Circle.exp (2 * Real.pi * ((ℓ i : ZMod m).val / (m : ℝ)) * t.val))

/-- Rotate each coordinate through the indicated fraction of a turn on the unit sphere. -/
def generatorLift : C(I, sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) where
  toFun t := ⟨partialRotation m ℓ t w.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp w.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) ↦ ℂ)).comp (continuous_pi ?_)
    intro i
    change Continuous (fun t : I ↦ partialRotation m ℓ t w.val i)
    simp only [partialRotation, LinearIsometryEquiv.piLpCongrRight_apply, rotation_apply]
    fun_prop

/-- Coordinate formula for the lifted generator path. -/
theorem generatorLift_apply (t : I) (i : Fin (k + 1)) :
    (generatorLift m ℓ w t).val i =
      Circle.exp (2 * Real.pi * ((ℓ i : ZMod m).val / (m : ℝ)) * t.val) * w.val i := by
  simp [generatorLift, partialRotation]

/-- The lift starts at the chosen point. -/
@[simp]
theorem generatorLift_zero : generatorLift m ℓ w 0 = w := by
  apply Subtype.ext
  ext i
  simp [generatorLift_apply]

/-- For weights all one and `m ≠ 1`, the lifted path rotates by `2π t / m`. -/
theorem generatorLift_const_one (hm : m ≠ 1) (t : I) :
    (generatorLift m (fun _ ↦ 1) w t).val =
      (Circle.exp (2 * Real.pi / m * t.val) : ℂ) • w.val := by
  ext i
  simp [generatorLift_apply, ZMod.val_one'' hm, div_eq_mul_inv]

variable [NeZero m]

/-- The lift ends at the image of the starting point by the positive deck generator. -/
@[simp]
theorem generatorLift_one :
    generatorLift m ℓ w 1 = lensRotation m ℓ (Multiplicative.ofAdd 1) • w := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  ext i
  simp [generatorLift_apply, ZMod.toCircle_eq_circleExp]

/-- The projected path rotating the coordinates through the prescribed weights. -/
def generatorLoop : Path (mk m ℓ w) (mk m ℓ w) where
  toFun t := mk m ℓ (generatorLift m ℓ w t)
  continuous_toFun := (continuous_mk m ℓ).comp (generatorLift m ℓ w).continuous
  source' := by simp
  target' := by simp

/-- The explicit lift projects to the generator loop. -/
theorem generatorLoop_apply (t : I) :
    generatorLoop m ℓ w t = mk m ℓ (generatorLift m ℓ w t) := (rfl)

/-- The generator loop has monodromy given by the positive unit step. -/
theorem monodromy_generatorLoop :
    ((isCoveringMap_mk m ℓ).monodromy (.mk (generatorLoop m ℓ w)) ⟨w, rfl⟩).val =
      lensRotation m ℓ (Multiplicative.ofAdd 1) • w := by
  have h : mk m ℓ ∘ generatorLift m ℓ w = generatorLoop m ℓ w := rfl
  exact ((isCoveringMap_mk m ℓ).monodromy_eq_apply_one h
    (generatorLift_zero m ℓ w)).trans (generatorLift_one m ℓ w)

/-- The homotopy class of the explicit loop maps to the residue one. -/
@[simp]
theorem fundamentalGroupMulEquiv_generatorLoop (hk : 1 ≤ k) :
    fundamentalGroupMulEquiv m ℓ hk (x := mk m ℓ w) ⟨w, rfl⟩
      (FundamentalGroup.fromPath (.mk (generatorLoop m ℓ w))) =
        Multiplicative.ofAdd 1 := by
  apply (fundamentalGroupMulEquiv_apply_eq_iff m ℓ hk _ _ _).mpr
  simpa only [LinearIsometryEquiv.coe_smul_unitSphere] using
    (congrArg Subtype.val (monodromy_generatorLoop m ℓ w)).symm

/-- The homotopy class has exact order `m` in dimensions at least three. -/
theorem orderOf_generatorLoop (hk : 1 ≤ k) :
    orderOf (FundamentalGroup.fromPath (.mk (generatorLoop m ℓ w))) = m := by
  rw [← (fundamentalGroupMulEquiv m ℓ hk (x := mk m ℓ w) ⟨w, rfl⟩).orderOf_eq,
    fundamentalGroupMulEquiv_generatorLoop, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

end TauCeti.LensSpace

end
