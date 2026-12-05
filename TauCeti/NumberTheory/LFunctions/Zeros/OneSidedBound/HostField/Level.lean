/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField

/-!
# The quadratic CM base and fourth roots of unity in the cyclotomic host

The base `ℚ(√-d)` is a quadratic CM field, the setting for selecting split auxiliary
primes and computing norms by complex conjugation. The host `ℚ(√-d)(ζ)` contains a
primitive fourth root of unity, so representations of primes as sums of two squares give
integral norm witnesses in the host.

These facts are used in `New.Parameters.IsLargeScale.exists_isAdmissibleData` in
`New/Reduction/Data/Existence.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open NumberField

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters)

/-- The imaginary quadratic base is a quadratic extension of `ℚ`. -/
instance instIsQuadraticExtensionBaseField : Algebra.IsQuadraticExtension ℚ P.baseField :=
  ⟨P.finrank_baseField⟩

/-- The imaginary quadratic base is a CM field, with complex conjugation over `ℚ`. -/
instance instIsCMFieldBaseField : IsCMField P.baseField :=
  IsCMField.ofCMExtension ℚ P.baseField

/-- The host contains a primitive fourth root of unity. -/
theorem exists_isPrimitiveRoot_four_hostField (s : ℕ) :
    ∃ i : P.hostField s, IsPrimitiveRoot i 4 := by
  have h : 4 ∣ P.q₁ s := ((by decide : 4 ∣ 18480).trans P.dvd_q₀).trans (P.q₀_dvd_q₁ s)
  obtain ⟨k, hk⟩ := h
  exact ⟨_, (P.isPrimitiveRoot_hostRoot s).pow (P.q₁_pos s) (hk.trans (mul_comm 4 k))⟩

end TauCeti.OneSidedBound.Parameters
