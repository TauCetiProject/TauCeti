/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Trace.RingHom

/-!
# Relative trace pairing of a Weil lattice

When the imaginary scalar of the Weil datum generates the extended absolute inverse different
of the base field, the relative trace pairing of two Weil lattice vectors is a base integer.
If the CM type consists of all extensions of a fixed base embedding, the Hermitian pairing in
complex coordinates is the image of that integer. This gives base periods when computing
translations of products of theta functions along a frame.

The integral pairing is the one in `New.Parameters.sum_mul_conj_mem_quadInt` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of lsernau/grh-lean (commit `72fead1`).
-/

public section

open IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField nonZeroDivisors

namespace TauCeti.WeilData

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [IsCMField E] {Φ : CMType E}

/-- The complex Hermitian pairing in the CM coordinates of the Weil lattice is the image of a
base integer if the imaginary scalar generates the extended absolute inverse different of the
base and the CM type consists of all extensions of the chosen base embedding. -/
theorem exists_apply_ringOfIntegers_eq_finsum_mul_star (W : WeilData Φ)
    (hbase : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).extendedHom E (𝓞 E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ W.j)
    (ι : K →+* ℂ) (hΦ : (Φ : Set (E →+* ℂ)) = {φ | φ.comp (algebraMap K E) = ι})
    {x y : E} (hx : x ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E))
    (hy : y ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E)) :
    ∃ a : 𝓞 K, ι (a : K) = ∑ᶠ φ ∈ (Φ : Set (E →+* ℂ)), φ x * star (φ y) := by
  let : FiniteDimensional K E := FiniteDimensional.right ℚ K E
  have hint := W.isIntegral_trace_mul_star_of_mem_weil_lattice hbase hx hy
  refine ⟨⟨Algebra.trace K E (x * star y), hint⟩, ?_⟩
  rw [hΦ]
  calc
    ι (↑(⟨Algebra.trace K E (x * star y), hint⟩ : 𝓞 K)) =
        ι (Algebra.trace K E (x * star y)) := congrArg ι (RingOfIntegers.coe_mk hint)
    _ = _ := by
      simpa only [map_mul, star_eq_complexConj, complexEmbedding_complexConj, Complex.star_def]
        using ι.apply_trace_eq_finsum (x * star y)

end TauCeti.WeilData
