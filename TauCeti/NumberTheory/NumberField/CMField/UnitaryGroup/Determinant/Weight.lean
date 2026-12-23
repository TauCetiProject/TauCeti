/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight

/-!
# Weight characters at the determinants of real and finite points

Let `E` be a CM field with a CM type `Φ`, `s` a sign vector and `γ` a weight on the infinite
places. The determinant of a real point `y = (y, 1)` of `G(s)` is the norm-one idele with
infinite component `det y` and finite part `1`, so the weight character of `γ` takes the value
`∏_w det(Φ_w y_w)^{γ_w}` there, where `Φ_w y_w` is the component of `y` at `w` read through the
embedding `Φ_w` (`TauCeti.CMType.unitaryAt`). The determinant of a point `g` of `G_f` has infinite
components `1`, so every weight character is `1` there.

## Main results

* `TauCeti.CMType.coe_normOneWeightCharacter_det_ofInfinite`: the weight character of `γ` at the
  determinant of a real point `y` is `∏_w det(Φ_w y_w)^{γ_w}`.
* `TauCeti.CMType.normOneWeightCharacter_detNormOne`: the weight characters are `1` at `det g` for
  every `g ∈ G_f`.

## Attribution

Ported from `New.pairWeil_integrated` in `src/Lib/Weil/DualPair/WeilAction.lean` of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean), where this
computation is a step of the action of real points.
-/

public section

open NumberField Matrix

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- The weight character of `γ` at the determinant of a real point `y = (y, 1)` of `G(s)` is
`∏_w det(Φ_w y_w)^{γ_w}`. -/
theorem coe_normOneWeightCharacter_det_ofInfinite (Φ : CMType E)
    (γ : InfinitePlace E → ℤ) (y : infiniteAdelicUnitaryGroup E s) :
    (Φ.normOneWeightCharacter γ (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofInfinite E s y)) :
        ℂ) =
      ∏ w : InfinitePlace E, (((Φ.unitaryAt w s y : GL n ℂ) : Matrix n n ℂ).det) ^ γ w := by
  rw [Φ.coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ γ w) ?_
  rw [CMType.coe_unitaryAt, InfinitePlace.coe_ideleInfiniteCoord,
    adelicUnitaryGroup.coe_det_ofInfinite, IdeleGroup.coe_ofInfiniteIdele,
    ← CMType.infiniteAdeleToComplex_apply, GeneralLinearGroup.val_det_apply, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- The weight characters are trivial at the determinants of points of `G_f`, whose infinite
components are `1`. -/
theorem normOneWeightCharacter_detNormOne {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : CMType E)
    (e : InfinitePlace E → ℤ) (g : finiteAdelicUnitaryGroup E ι) :
    Φ.normOneWeightCharacter e (finiteAdelicUnitaryGroup.detNormOne E ι g) = 1 :=
  Φ.normOneWeightCharacter_apply_of_ideleInfiniteCoord_eq_one e fun w ↦ by
    rw [finiteAdelicUnitaryGroup.coe_detNormOne, InfinitePlace.ideleInfiniteCoord_ofFiniteIdele]

end TauCeti.CMType
