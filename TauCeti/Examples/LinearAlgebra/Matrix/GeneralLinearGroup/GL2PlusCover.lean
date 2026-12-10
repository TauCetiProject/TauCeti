/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GL2PlusCover

/-!
# The universal cover of `GL⁺(2, ℝ)`: checks

Checks for `TauCeti.GL2PlusCover`:

* `(1, φ ↦ φ + 1)` is not an element: `exp (iπ (φ + 1)) = -exp (iπφ)` is not a positive multiple
  of `exp (iπφ)`, so `φ ↦ φ + 1` is not a phase lift of the identity.
* `(-1, φ ↦ φ + 1)` is an element: it is `ofComplex (-1)`, the image of `λ = -1`.
-/

public section

noncomputable section

open Complex Real

namespace TauCeti.GL2PlusCoverExamples

/-- `(1, φ ↦ φ + 1)` is not an element of the cover: `φ ↦ φ + 1` is not a phase lift of the
identity. -/
theorem not_isPhaseLift_one_translate_one :
    ¬ IsPhaseLift (Matrix.GLPos.toComplexEnd 1)
      (CircleDeg1Lift.translate (Multiplicative.ofAdd 1)) := by
  rw [map_one, isPhaseLift_one_iff]
  rintro ⟨n, hn⟩
  have h0 : (1 : ℝ) = 2 * n := by simpa using congrArg (· 0) hn
  have h1 : (1 : ℤ) = 2 * n := by exact_mod_cast h0
  omega

/-- The matrix of `ofComplex (-1)` is `-1`. -/
theorem proj_ofComplex_neg_one : (GL2PlusCover.ofComplex (-1)).proj = -1 := by
  refine Subtype.ext (Units.ext ?_)
  rw [Matrix.GLPos.coe_neg_GL, Units.val_neg, GL2PlusCover.ofComplex_proj,
    Matrix.GLPos.coe_ofComplexUnits, Units.val_mk0, show -(π : ℂ) * -1 * I = π * I by ring,
    exp_pi_mul_I, map_neg, map_one]
  simp

/-- The phase map of `ofComplex (-1)` is `φ ↦ φ + 1`. -/
theorem phaseMap_ofComplex_neg_one :
    (GL2PlusCover.ofComplex (-1)).phaseMap = CircleDeg1Lift.translate (Multiplicative.ofAdd 1) :=
  CircleDeg1Lift.ext fun φ ↦ by simp [add_comm]

/-- `(-1, φ ↦ φ + 1)` is an element of the cover, namely `ofComplex (-1)`. -/
theorem exists_proj_eq_neg_one_phaseMap_eq_translate_one :
    ∃ g : GL2PlusCover,
      g.proj = -1 ∧ g.phaseMap = CircleDeg1Lift.translate (Multiplicative.ofAdd 1) :=
  ⟨_, proj_ofComplex_neg_one, phaseMap_ofComplex_neg_one⟩

end TauCeti.GL2PlusCoverExamples
