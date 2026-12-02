/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The Gaussian field

`GaussianField` is the fourth cyclotomic field over `ℚ`. Its integral primitive fourth root
`gaussianI` comes from `IsCyclotomicExtension.zeta_spec`; `gaussianI_sq` computes its square.
-/

public section

open scoped NumberField

namespace TauCeti

/-- The Gaussian field `ℚ(i)`, realized as the fourth cyclotomic field over `ℚ`. -/
abbrev GaussianField : Type := CyclotomicField 4 ℚ

/-- Use the cyclotomic-field instance when synthesizing the extension on `GaussianField`. -/
local instance : IsCyclotomicExtension {4} ℚ GaussianField :=
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  CyclotomicField.isCyclotomicExtension 4 ℚ

/-- The chosen primitive fourth root of unity in the ring of integers of `GaussianField`. -/
noncomputable def gaussianI : 𝓞 GaussianField :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger

/-- `gaussianI` is a primitive fourth root of unity in the ring of integers of `GaussianField`. -/
theorem gaussianI_isPrimitiveRoot : IsPrimitiveRoot gaussianI 4 :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger_isPrimitiveRoot

/-- The square of the integral fourth root `gaussianI` is `-1`. -/
@[simp]
theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  exact gaussianI_isPrimitiveRoot.sq_eq_neg_one

end TauCeti
