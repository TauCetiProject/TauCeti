/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Non-`p`-th powers in separable extensions

Let `E / F` be a separable extension of exponential characteristic `p`. A `p`-th root in `E` of
an element of `F` is purely inseparable over `F`, so it lies in the perfect closure of `F` in `E`,
which is `F` itself (`perfectClosure.eq_bot_of_isSeparable`). Hence an element of `F` that is not
a `p`-th power in `F` is not a `p`-th power in `E` either
(`TauCeti.pow_ne_algebraMap_of_isSeparable`).
-/

public section

namespace TauCeti

/-- In a separable extension `E / F` of exponential characteristic `p`, an element of `F` that is
not a `p`-th power in `F` is not a `p`-th power in `E`. -/
theorem pow_ne_algebraMap_of_isSeparable {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] (p : ℕ) [ExpChar F p] {a : F} (ha : ∀ c : F, c ^ p ≠ a) (b : E) :
    b ^ p ≠ algebraMap F E a := by
  intro hb
  have hb' : b ∈ perfectClosure F E :=
    (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, a, by rw [pow_one, hb]⟩
  rw [perfectClosure.eq_bot_of_isSeparable, IntermediateField.mem_bot] at hb'
  obtain ⟨c, rfl⟩ := hb'
  rw [← map_pow] at hb
  exact ha c ((algebraMap F E).injective hb)

end TauCeti
