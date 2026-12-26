/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HermiteBiehler

/-!
# Checks for the Hermite–Biehler property of linear functions

`z + i` is Hermite–Biehler (`TauCeti.Examples.HermiteBiehler.isHermiteBiehler_add_I`), while
`z - i` is not (`TauCeti.Examples.HermiteBiehler.not_isHermiteBiehler_sub_I`): on the upper
half-plane `|z + i| > |z - i|`, so the inequality points the wrong way for `z - i`.
-/

public section

open Complex ComplexConjugate

namespace TauCeti.Examples.HermiteBiehler

/-- `z + i` is Hermite–Biehler: for `Im z > 0`, `|conj z + i| < |z + i|`. -/
theorem isHermiteBiehler_add_I : IsHermiteBiehler fun z ↦ z + I := by
  simpa using isHermiteBiehler_sub_conj_iff (l := I)

/-- `z - i` is not Hermite–Biehler: at `z = i`, `|conj i - i| = 2 > 0 = |i - i|`. -/
theorem not_isHermiteBiehler_sub_I : ¬ IsHermiteBiehler fun z ↦ z - I := by
  simpa using (isHermiteBiehler_sub_conj_iff (l := -I)).not.2 (by simp)

end TauCeti.Examples.HermiteBiehler
