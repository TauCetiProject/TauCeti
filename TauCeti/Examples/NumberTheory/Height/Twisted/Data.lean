/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Twisted.Data

/-!
# Tests of the normalization of twisted-height data

Over `ℚ` in dimension two, `cExample a` are the weights `(a, -a)` at the infinite place and
`0` at the finite places. Their local sums are zero and their local maxima sum to `|a|`, so with
the coordinate forms they are normalized exactly when `|a| ≤ 1`. So `a = 1/2` and `a = -1` give
normalized data and `a = 2` does not. The tests also check the coordinate forms with zero weights,
and the failure of local independence for a repeated coordinate form.
-/

public noncomputable section

open TauCeti TauCeti.GlobalNumberFields NumberField

namespace TauCeti.Examples.TwistedData

open Classical in
/-- The weights `(a, -a)` at the infinite place of `ℚ` and `0` at the finite places. -/
def cExample (a : ℝ) : Place ℚ → Fin 2 → ℝ :=
  Pi.single (M := fun _ : Place ℚ ↦ Fin 2 → ℝ) (Sum.inr Rat.infinitePlace) ![a, -a]

/-- At the infinite place the weights are `(a, -a)`. -/
@[simp]
theorem cExample_infinite (a : ℝ) (v : InfinitePlace ℚ) :
    cExample a (Sum.inr v) = ![a, -a] := by
  simp [cExample, Subsingleton.elim v Rat.infinitePlace]

/-- At the finite places the weights vanish. -/
@[simp]
theorem cExample_finite (a : ℝ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    cExample a (Sum.inl v) = 0 := by
  simp [cExample]

/-- At every place the weights sum to zero. -/
theorem sum_cExample (a : ℝ) (v : Place ℚ) : ∑ i, cExample a v i = 0 := by
  rcases v with v | v <;> simp

/-- The largest of the two weights `a` and `-a` is `|a|`. -/
private theorem iSup_pair_neg (a : ℝ) : ⨆ i, ![a, -a] i = |a| := by
  rw [iSup, Matrix.range_cons_cons_empty, sSup_pair]
  rfl

/-- The local maxima of the weights sum to `|a|`. -/
@[simp]
theorem finsum_iSup_cExample (a : ℝ) : ∑ᶠ v, ⨆ i, cExample a v i = |a| := by
  rw [finsum_eq_single _ (Sum.inr Rat.infinitePlace) fun v hv ↦ by
    simp [cExample, hv]]
  rw [cExample_infinite, iSup_pair_neg]

/-- With the coordinate forms, the example weights are normalized exactly when `|a| ≤ 1`. -/
theorem isTwistedData_cExample_iff (a : ℝ) :
    IsTwistedData (coordForms ℚ 2) (cExample a) ↔ |a| ≤ 1 := by
  have h0 := isTwistedData_coordForms_zero ℚ (le_refl 2)
  simp [cExample, iSup_pair_neg, h0.linearIndependent, h0.finite_forms]

/-- The coordinate forms with zero weights in `ℚ²` are normalized data. -/
example : IsTwistedData (coordForms ℚ 2) 0 :=
  isTwistedData_coordForms_zero ℚ le_rfl

/-- At `a = 1/2` the data are normalized. -/
example : IsTwistedData (coordForms ℚ 2) (cExample (1 / 2)) :=
  (isTwistedData_cExample_iff _).mpr (by norm_num [abs_le])

/-- At `a = -1` the signs are reversed and the data are normalized. -/
example : IsTwistedData (coordForms ℚ 2) (cExample (-1)) :=
  (isTwistedData_cExample_iff _).mpr (by simp)

/-- The weights `(2, -2)` at the infinite place still sum to zero locally, but their maximum `2`
exceeds `1`, so they are not normalized. -/
example : ¬ IsTwistedData (coordForms ℚ 2) (cExample 2) := by
  rw [isTwistedData_cExample_iff]
  norm_num

/-- Repeating the first coordinate form breaks local independence, even with zero weights. -/
example : ¬ IsTwistedData (fun _ : Place ℚ ↦ ![Pi.single 0 1, Pi.single 0 1]) 0 := by
  intro h
  have := (h.linearIndependent (Sum.inr Rat.infinitePlace)).injective.ne
    (show (0 : Fin 2) ≠ 1 by decide)
  simp at this

end TauCeti.Examples.TwistedData
