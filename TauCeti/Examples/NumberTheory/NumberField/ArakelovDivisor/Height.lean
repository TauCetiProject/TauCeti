/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Height

/-!
# The Arakelov divisor of a point of projective space: examples

Over `ℚ`, a tuple `x` of coprime integers spans the unit ideal, so `D_x` has finite part `ℤ`, and
its degree is `log max_i |x_i|`. Rescaling by a nonzero rational does not change the class of
`D_x`, and the class of the point `[1 : 1]` has degree `0`.
-/

public section

open NumberField TauCeti
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ArakelovDivisorHeightExamples

/-- For a tuple of coprime integers, `deg^(D_x) = log max_i |x_i|`. -/
example {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℤ} (hgcd : Finset.univ.gcd x = 1)
    (hx : ((↑) : ℤ → ℚ) ∘ x ≠ 0) :
    ArakelovDivisor.degree ℚ (ArakelovDivisor.ofTuple (((↑) : ℤ → ℚ) ∘ x) hx) =
      Real.log ↑(⨆ i, |x i|) := by
  rw [ArakelovDivisor.degree_ofTuple, Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]

/-- Rescaling a tuple by `c ∈ ℚˣ` does not change the class of its Arakelov divisor. -/
example {ι : Type*} [Fintype ι] (x : ι → ℚ) (hx : x ≠ 0) (c : ℚˣ) :
    ArakelovPicardGroup.mk ℚ
        (ArakelovDivisor.ofTuple ((c : ℚ) • x) (smul_ne_zero c.ne_zero hx)) =
      ArakelovPicardGroup.mk ℚ (ArakelovDivisor.ofTuple x hx) := by
  simp [ArakelovDivisor.ofTuple_smul x hx c]

/-- The class of the point `[1 : 1]` of `ℙ¹(ℚ)` has degree `0`. -/
example : ArakelovPicardGroup.degree ℚ
    (Projectivization.mk ℚ (1 : Fin 2 → ℚ) one_ne_zero).arakelovClass = 0 := by
  simp

end TauCeti.ArakelovDivisorHeightExamples
