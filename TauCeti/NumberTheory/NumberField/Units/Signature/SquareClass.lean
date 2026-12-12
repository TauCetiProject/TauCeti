/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SquareClassGroup.Real
public import TauCeti.NumberTheory.NumberField.Units.Signature.Basic

import TauCeti.Data.ZMod.Two
import TauCeti.NumberTheory.NumberField.SignApproximation

/-!
# The signature of a square class

Let `K` be a field. Pushing a square class forward along the real embedding of each real place `w`
and reading `ℝˣ ⧸ (ℝˣ)²` as `ZMod 2` gives the `ZMod 2`-linear **signature map**
`Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}`, with `(ℤ/2)^{r₁}` written `{w : InfinitePlace K // w.IsReal} → ZMod 2`.
Its component at `w` is `0` on the class of `x` when `x` is positive at `w` and `1` when it is
negative: it is the sign map `NumberField.fieldUnitSignature` of representatives, descended through
squares and read in `ZMod 2`. For a number field it is surjective, by weak approximation at the
real places.

## Main definitions

* `TauCeti.squareClassSignature K`: the signature map `Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}`.

## Main results

* `TauCeti.squareClassSignature_squareClass` and
  `TauCeti.squareClassSignature_squareClass_apply_eq_zero_iff`: the signature map records the signs
  of representatives, as `NumberField.fieldUnitSignature` does.
* `TauCeti.squareClassSignature_squareClass_eq_zero_iff`: the signature of the class of `x`
  vanishes exactly when `x` is totally positive.
* `TauCeti.squareClassSignature_surjective`: for a number field, every sign pattern is realized.
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti

variable (K : Type*) [Field K]

/-- The **signature of a square class**: the `ZMod 2`-linear map `Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}` whose
component at a real place `w` is the sign of the image under the real embedding of `w`, `0` for
positive and `1` for negative (`squareClassSignature_squareClass`). It is the sign map
`x ↦ (sign w(x))_w` on `Kˣ`, descended through squares. -/
noncomputable def squareClassSignature :
    SquareClassGroup K →ₗ[ZMod 2] ({w : InfinitePlace K // w.IsReal} → ZMod 2) :=
  LinearMap.pi fun w ↦
    squareClassGroupRealEquiv.toLinearMap ∘ₗ (embedding_of_isReal w.property).squareClassMap

variable {K}

/-- The signature of the class of `x` has component `0` at the real places where `x` is positive
and `1` at those where `x` is negative. -/
@[simp]
theorem squareClassSignature_squareClass (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    squareClassSignature K (squareClass x) w =
      if 0 < embedding_of_isReal w.property (x : K) then 0 else 1 := by
  rw [squareClassSignature, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, RingHom.squareClassMap_apply,
    squareClassGroupRealEquiv_squareClass]
  exact if_congr (by simp) rfl rfl

/-- The signature of the class of `x` vanishes exactly when `x` is totally positive. -/
theorem squareClassSignature_squareClass_eq_zero_iff (x : Kˣ) :
    squareClassSignature K (squareClass x) = 0 ↔ IsTotallyPositive (x : K) := by
  simp [funext_iff]

/-- The signature of the class of `x` vanishes at `w` exactly when the field-unit signature of `x`
is trivial at `w`: `squareClassSignature` is `NumberField.fieldUnitSignature`, read in `ZMod 2` and
descended through squares. -/
theorem squareClassSignature_squareClass_apply_eq_zero_iff (x : Kˣ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    squareClassSignature K (squareClass x) w = 0 ↔ fieldUnitSignature x w = 1 := by
  simp [QuotientGroup.eq_one_iff]

/-- **Every sign pattern is realized**: by weak approximation at the real places
(`NumberField.exists_ne_zero_neg_iff_mem`), the signature map on the square classes of a number
field is surjective. -/
theorem squareClassSignature_surjective [NumberField K] :
    Function.Surjective (squareClassSignature K) := by
  intro f
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_neg_iff_mem (K := K) {w | f w = 1}
  refine ⟨squareClass (Units.mk0 x hx0), funext fun w ↦ ?_⟩
  have hw : embedding_of_isReal w.property x < 0 ↔ f w = 1 := hx w
  rw [squareClassSignature_squareClass, Units.val_mk0]
  rcases ZMod.eq_zero_or_eq_one (f w) with hf | hf
  · have hpos : 0 < embedding_of_isReal w.property x :=
      lt_of_le_of_ne (not_lt.mp fun h ↦ zero_ne_one (hf.symm.trans (hw.mp h)))
        ((map_ne_zero _).mpr hx0).symm
    simp [hf, hpos]
  · simp [hf, (hw.mpr hf).not_gt]

end TauCeti
