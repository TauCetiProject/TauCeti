/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OddExtension

/-!
# Springer's theorem for `[1, 1]` over `𝔽₂` and `𝔽₈`

The binary block `[1, 1] = x² + x y + y²` over `𝔽₂` is anisotropic. The field `𝔽₈` has degree
three over `𝔽₂`, so by Springer's theorem `[1, 1]` stays anisotropic over `𝔽₈`: the polynomial
`t² + t + 1` has no root in `𝔽₈`. The degree has to be odd, since `[1, 1]` is isotropic over `𝔽₄`
(see `TauCeti.Examples.LinearAlgebra.QuadraticForm.ExtendScalars`).

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Corollary 18.5.
-/

open QuadraticForm

namespace TauCeti

/-- The field `𝔽₈` has degree three over `𝔽₂`, so the coordinate extension of `[1, 1]` from `𝔽₂`
to `𝔽₈` is anisotropic. -/
example : (extendScalars (GaloisField 2 3) (binaryQuadraticForm (ZMod 2) 1 1)).Anisotropic :=
  anisotropic_extendScalars_of_odd_finrank
    (anisotropic_binaryQuadraticForm_one_one_of_natCard_eq_two (Nat.card_zmod 2)) _ <| by
    rw [GaloisField.finrank 2 (by decide)]
    decide

/-- The polynomial `t² + t + 1` has no root in `𝔽₈`: the block `[1, 1]` is anisotropic over
`𝔽₈`. -/
example (t : GaloisField 2 3) : t ^ 2 + t + 1 ≠ 0 := by
  have h := anisotropic_extendScalars_of_odd_finrank
    (anisotropic_binaryQuadraticForm_one_one_of_natCard_eq_two (Nat.card_zmod 2))
    (GaloisField 2 3) (by rw [GaloisField.finrank 2 (by decide)]; decide)
  rw [extendScalars_binaryQuadraticForm, map_one] at h
  exact (anisotropic_binaryQuadraticForm_one_iff 1).mp h t

end TauCeti
