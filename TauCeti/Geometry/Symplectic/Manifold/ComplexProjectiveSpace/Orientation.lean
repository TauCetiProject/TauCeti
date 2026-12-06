/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# The symplectic orientation of the Fubini–Study form

The Fubini–Study form `ω_FS` of `CPⁿ` tames its complex structure, so its symplectic orientation
is the complex orientation of `CPⁿ`
(`TauCeti.ComplexProjectiveSpace.orientation_fubiniStudyForm`).

Multiplying a symplectic form on a manifold of dimension `2 n` by a negative number multiplies its
volume form by a number of sign `(-1)ⁿ`. So the symplectic orientation of `-2π ω_FS`, the form
for which the unitary moment map of `CPⁿ` is a moment map, is the complex orientation of `CPⁿ`
when `n` is even and its opposite when `n` is odd.

## Main results

* `TauCeti.ComplexProjectiveSpace.orientation_fubiniStudyForm`: the symplectic orientation of
  `ω_FS` is the complex orientation of `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_even`,
  `TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_odd`: the
  symplectic orientation of `-2π ω_FS` is `(-1)ⁿ` times the complex orientation.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1 (the symplectic orientation).
-/

public section

noncomputable section

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- **The symplectic orientation of `ω_FS` is the complex orientation.** The Fubini–Study form
tames the complex structure of `CPⁿ`, so its symplectic orientation is the complex orientation,
which on the complex manifold `CPⁿ` is the canonical orientation
`TauCeti.complexManifoldOrientation`. -/
theorem orientation_fubiniStudyForm :
    (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.orientation
        (finrank_real_of_complex (Fin n → ℂ)) =
      complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n) :=
  ((compatible_fubiniStudyForm (n := n)).tames.orientation_eq _).trans
    SmoothAlmostComplexStructure.orientation_ofComplexManifold

/-- **The orientation of `-2π ω_FS` in even complex dimension.** For even `n`, the symplectic
orientation of `-2π ω_FS` is the complex orientation of `CPⁿ`: its volume form `(-2π)ⁿ ω_FSⁿ` is
a positive multiple of `ω_FSⁿ`. -/
theorem orientation_neg_two_pi_smul_fubiniStudyForm_of_even (hn : Even n) :
    ((isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.smul (-(2 * Real.pi))
          (by simp [Real.pi_ne_zero])).orientation (finrank_real_of_complex (Fin n → ℂ)) =
      complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n) := by
  rw [(isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.orientation_smul_of_neg_of_even _
      (by simp [Real.pi_pos]) (by simpa using hn),
    orientation_fubiniStudyForm]

/-- **The orientation of `-2π ω_FS` in odd complex dimension.** For odd `n`, the symplectic
orientation of `-2π ω_FS` is the opposite of the complex orientation of `CPⁿ`: its volume form
`(-2π)ⁿ ω_FSⁿ` is a negative multiple of `ω_FSⁿ`. -/
theorem orientation_neg_two_pi_smul_fubiniStudyForm_of_odd (hn : Odd n) :
    ((isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.smul (-(2 * Real.pi))
          (by simp [Real.pi_ne_zero])).orientation (finrank_real_of_complex (Fin n → ℂ)) =
      -complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n) := by
  rw [(isSymplectic_fubiniStudyForm (n := n)).isNondegenerate.orientation_smul_of_neg_of_odd _
      (by simp [Real.pi_pos]) (by simpa using hn),
    orientation_fubiniStudyForm]

end ComplexProjectiveSpace

end TauCeti
