/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic reflection of double Dirichlet series variables

The variable change `quadraticReflection` sends `(s, w)` to `(1 - s, s + w - 1 / 2)`.
It is an involution by `quadraticReflection_involutive`, and
`quadraticReflection_eq_self_iff` identifies its fixed locus as the line `s = 1 / 2`.

See V. Blomer, *Subconvexity for a double Dirichlet series*, Compos. Math. 147 (2011),
Lemma 2 and equations (31)–(35).
-/

public section

namespace TauCeti.LFunctions.DoubleDirichlet

/-- The change of variables `(s, w) ↦ (1 - s, s + w - 1 / 2)` in the quadratic
double Dirichlet series functional equation. -/
noncomputable def quadraticReflection (z : ℂ × ℂ) : ℂ × ℂ :=
  (1 - z.1, z.1 + z.2 - 1 / 2)

/-- The first coordinate of `quadraticReflection`. -/
@[simp]
theorem quadraticReflection_fst (z : ℂ × ℂ) : (quadraticReflection z).1 = 1 - z.1 := by
  rw [quadraticReflection]

/-- The second coordinate of `quadraticReflection`. -/
@[simp]
theorem quadraticReflection_snd (z : ℂ × ℂ) : (quadraticReflection z).2 = z.1 + z.2 - 1 / 2 := by
  rw [quadraticReflection]

/-- Applying `quadraticReflection` twice returns the original pair. -/
theorem quadraticReflection_involutive : Function.Involutive quadraticReflection := by
  intro z
  apply Prod.ext <;> simp only [quadraticReflection_fst, quadraticReflection_snd] <;> ring

/-- A pair is fixed by `quadraticReflection` exactly when its first coordinate is `1 / 2`;
the second coordinate is unrestricted. -/
@[simp]
theorem quadraticReflection_eq_self_iff (z : ℂ × ℂ) : quadraticReflection z = z ↔ z.1 = 1 / 2 := by
  constructor
  · intro h
    have hfst : 1 - z.1 = z.1 := by
      simpa only [quadraticReflection_fst] using congrArg Prod.fst h
    linear_combination -hfst / 2
  · intro hs
    apply Prod.ext <;> simp only [quadraticReflection_fst, quadraticReflection_snd, hs] <;> ring

end TauCeti.LFunctions.DoubleDirichlet
