/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The Eisenstein field

The `EisensteinField` models the imaginary quadratic field `ℚ(ω)`, and `eisensteinOmega` is the
chosen primitive cube root of unity in its ring of integers. This ring is the coefficient ring of
the Bianchi group `PSL₂(𝓞_{ℚ(ω)})`. The lemmas `coe_eisensteinOmega` and
`eisensteinOmega_sq_add_self_add_one` relate this root to `IsCyclotomicExtension.zeta` and give the
quadratic relation it satisfies, respectively. The exported instance
`IsCyclotomicExtension {3} ℚ EisensteinField` lets downstream code synthesize the cyclotomic
extension on `EisensteinField`.
-/

public section

open scoped NumberField

namespace TauCeti

/-- The Eisenstein field `ℚ(ω)`, realized as the third cyclotomic field over `ℚ`. -/
abbrev EisensteinField : Type := CyclotomicField 3 ℚ

/-- Use the cyclotomic-field instance when synthesizing the extension on `EisensteinField`. -/
instance : IsCyclotomicExtension {3} ℚ EisensteinField :=
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- The chosen primitive cube root of unity in the ring of integers of `EisensteinField`. -/
noncomputable def eisensteinOmega : 𝓞 EisensteinField :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).toInteger

/-- Coercing the integral root `eisensteinOmega` to `EisensteinField` gives the chosen cyclotomic
root. -/
@[simp]
theorem coe_eisensteinOmega :
    (eisensteinOmega : EisensteinField) = IsCyclotomicExtension.zeta 3 ℚ EisensteinField := by
  exact (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).coe_toInteger

/-- `eisensteinOmega` is a primitive cube root of unity in the ring of integers of
`EisensteinField`. -/
theorem isPrimitiveRoot_eisensteinOmega : IsPrimitiveRoot eisensteinOmega 3 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ EisensteinField).toInteger_isPrimitiveRoot

/-- The square of `eisensteinOmega` plus `eisensteinOmega` plus one is zero. -/
@[simp]
theorem eisensteinOmega_sq_add_self_add_one : eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := by
  linear_combination isPrimitiveRoot_eisensteinOmega.one_add_add_sq

end TauCeti
