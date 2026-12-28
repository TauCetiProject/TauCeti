/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.Signature

/-!
# An isotropic quinary diagonal form over a number field

Over a number field `F`, the diagonal form `⟨-1, p, a, b, c⟩` with `p` totally positive is
isotropic (`QuadraticForm.not_anisotropic_weightedSumSquares_neg_one_five_of_isTotallyPositive`).
By the Hasse–Minkowski theorem (`QuadraticForm.not_anisotropic_iff_isLocallyIsotropic`) it
suffices that it is isotropic at every place: at a finite place every form of rank at least five
is isotropic (`QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank`), and at a real
place the coefficients `-1 < 0` and `p > 0` have opposite signs
(`QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff`).
-/

public section

open NumberField

namespace QuadraticForm

variable {F : Type*} [Field F] [NumberField F]

/-- **An isotropic quinary form.** Over a number field, the diagonal form `⟨-1, p, a, b, c⟩` with
`p` totally positive is isotropic. -/
theorem not_anisotropic_weightedSumSquares_neg_one_five_of_isTotallyPositive {p : F}
    (hp : IsTotallyPositive p) (a b c : F) :
    ¬ (QuadraticMap.weightedSumSquares F ![-1, p, a, b, c]).Anisotropic := by
  rw [not_anisotropic_iff_isLocallyIsotropic, isLocallyIsotropic_iff]
  refine ⟨fun v ↦ not_anisotropic_atFinitePlace_of_five_le_finrank _ (by simp) v, fun w ↦ ?_⟩
  rw [anisotropic_atRealPlace_weightedSumSquares_iff]
  rintro (h | h)
  · exact absurd (by simpa using h 0 : (1 : ℝ) < 0) (by norm_num)
  · exact ((isTotallyPositive_iff.1 hp) w.val w.property).not_gt (by simpa using h 1)

end QuadraticForm
