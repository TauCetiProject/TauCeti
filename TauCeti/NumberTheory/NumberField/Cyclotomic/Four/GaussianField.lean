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

The `GaussianField` models the imaginary quadratic field `ℚ(i)`, and `gaussianI` is the
chosen primitive fourth root in its ring of integers. This ring is the coefficient ring of
the Bianchi (Picard) group `PSL₂(𝓞_{ℚ(i)})`. The lemmas `coe_gaussianI` and `gaussianI_sq`
relate this root to `IsCyclotomicExtension.zeta` and compute its square, respectively.
-/

public section

open scoped NumberField

namespace TauCeti

/-- The Gaussian field `ℚ(i)`, realized as the fourth cyclotomic field over `ℚ`. -/
abbrev GaussianField : Type := CyclotomicField 4 ℚ

/-- Use the cyclotomic-field instance when synthesizing the extension on `GaussianField`. -/
instance : IsCyclotomicExtension {4} ℚ GaussianField :=
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  CyclotomicField.isCyclotomicExtension 4 ℚ

/-- The chosen primitive fourth root of unity in the ring of integers of `GaussianField`. -/
noncomputable def gaussianI : 𝓞 GaussianField :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger

/-- Coercing the integral root `gaussianI` to `GaussianField` gives the chosen cyclotomic root. -/
@[simp]
theorem coe_gaussianI :
    (gaussianI : GaussianField) = IsCyclotomicExtension.zeta 4 ℚ GaussianField := by
  exact (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).coe_toInteger

/-- `gaussianI` is a primitive fourth root of unity in the ring of integers of `GaussianField`. -/
theorem isPrimitiveRoot_gaussianI : IsPrimitiveRoot gaussianI 4 :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianField).toInteger_isPrimitiveRoot

/-- The square of the integral fourth root `gaussianI` is `-1`. -/
@[simp]
theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  exact isPrimitiveRoot_gaussianI.sq_eq_neg_one

end TauCeti
