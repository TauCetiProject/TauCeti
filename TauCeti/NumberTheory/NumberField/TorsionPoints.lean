/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# Torsion points of a ring-of-integers-stable subgroup

Let `K` be a number field, `ι : K →+* ℂ` an embedding and `Λ ⊂ ℂ` a subgroup stable under the
integers of `K` acting through `ι`. Every element `ι t · p` with `t ∈ K` and `p ∈ Λ` is then a
torsion point modulo `Λ`: a nonzero natural multiple `n • t` is a base integer, so
`n • (ι t · p) = ι (n • t) · p` stays inside `Λ`.

## Main results

* `RingHom.map_mul_mem_torsionPoints_of_ringOfIntegers_stable`: `ι t · p` is a torsion point
  modulo an `𝓞 K`-stable subgroup `Λ ∋ p`.

## Provenance

Extracted and generalized from the frame-period computations of `New.Parameters` in
`src/New/Derivatives/Vacuum/TightFrames.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from lsernau/grh-lean), where the same denominator-clearing argument appears inline for
the host CM lattice.
-/

public section

open NumberField
open scoped nonZeroDivisors NumberField

/-- **Torsion points from ring-of-integers stability.** If `Λ ⊂ ℂ` is stable under the integers
of the number field `K` acting through `ι : K →+* ℂ`, and `p ∈ Λ`, then `ι t · p` is a torsion
point modulo `Λ` for every `t ∈ K`: a nonzero natural multiple of `t` is a base integer, which
clears the denominator of `t`. -/
theorem RingHom.map_mul_mem_torsionPoints_of_ringOfIntegers_stable {K : Type*} [Field K]
    [NumberField K] (ι : K →+* ℂ) {Λ : Submodule ℤ ℂ}
    (hΛ : ∀ a : 𝓞 K, ∀ l ∈ Λ, ι (a : K) * l ∈ Λ) {p : ℂ} (hp : p ∈ Λ) (t : K) :
    ι t * p ∈ Λ.torsionPoints := by
  obtain ⟨m, hm, h⟩ := RingOfIntegers.exists_nat_mul_mem_of_forall_mem one_ne_zero ι
    (S := {a | a * p ∈ Λ}) (fun a ↦ by simpa using hΛ a p hp)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ t))
  exact Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, by simpa [nsmul_eq_mul, mul_assoc] using h⟩
