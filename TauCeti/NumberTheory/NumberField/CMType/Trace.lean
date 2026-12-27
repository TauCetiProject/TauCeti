/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RingTheory.Trace.RingHom
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The Hermitian trace over a CM type

For a CM extension `E/K` of number fields and a base embedding `ι : K →+* ℂ`, the image under
`ι` of the relative trace `Tr_{E/K}(x · star y)` is the finite sum over a CM type `Φ` lying over
`ι` of `φ x · conj (φ y)`. This is the Hermitian form attached to the trace pairing, expressed in
the complex coordinates of `Φ`; it underlies the integral pairing of a Weil lattice.

## Main results

* `RingHom.apply_trace_mul_star_eq_finsum`: `ι (Tr_{E/K}(x · star y)) = ∑_{φ ∈ Φ} φ x · conj (φ y)`
  when the CM type `Φ` consists of all extensions of `ι`.
-/

public section

open NumberField NumberField.IsCMField
open scoped ComplexConjugate

namespace TauCeti

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [IsCMField E] {Φ : CMType E}

/-- The image under `ι` of the relative trace `Tr_{E/K}(x · star y)` is the finite sum over the
CM type `Φ` of `φ x · conj (φ y)`, when `Φ` consists of all extensions of `ι`. -/
theorem _root_.RingHom.apply_trace_mul_star_eq_finsum (ι : K →+* ℂ)
    (hΦ : (Φ : Set (E →+* ℂ)) = {φ | φ.comp (algebraMap K E) = ι}) (x y : E) :
    ι (Algebra.trace K E (x * star y)) = ∑ᶠ φ ∈ (Φ : Set (E →+* ℂ)), φ x * star (φ y) := by
  let : FiniteDimensional K E := FiniteDimensional.right ℚ K E
  rw [ι.apply_trace_eq_finsum, hΦ]
  refine finsum_mem_congr rfl fun φ _ ↦ ?_
  simp only [map_mul, star_eq_complexConj, complexEmbedding_complexConj, Complex.star_def]

end TauCeti
