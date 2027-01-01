/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.SpectralSequence
public import TauCeti.Geometry.Manifold.DifferentialForm.Frolicher.Numerical
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.FiniteDimensional

/-!
# Frölicher's inequality and degeneration at the first page

On a compact complex manifold the Dolbeault groups are finite dimensional. Apply
the diagonal rank formula to obtain Frölicher's inequality, its equality criterion
and the identity of Euler characteristics. The equality criterion takes the numerical
form of Hodge decomposition as input in the compact Kähler case.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, VI, §11.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Module Finset

namespace TauCeti

open Frolicher

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Frölicher's inequality.** The real Betti number of a compact complex manifold
is at most the sum of the Hodge numbers on the corresponding diagonal. -/
theorem finrank_deRhamCohomology_le_sum_dolbeault (k : ℕ) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) ≤
      ∑ p ∈ range (k + 1), finrank ℂ (dolbeaultCohomology E M ℂ p (k - p)) := by
  rw [← diagonal_one]
  exact betti_le_diagonal E M k (fun p q _ ↦ finiteDimensional_dolbeaultCohomology E M p q) le_rfl

/-- **Frölicher's equality criterion.** The spectral sequence degenerates at its first
page if and only if equality holds in Frölicher's inequality in every total degree. -/
theorem Frolicher.degeneratesAt_one_iff :
    (spectralSequence E M).DegeneratesAt 1 ↔
      ∀ k, finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k) =
        ∑ p ∈ range (k + 1), finrank ℂ (dolbeaultCohomology E M ℂ p (k - p)) := by
  rw [(filtration E M).degeneratesAt_iff_pageD_eq_zero le_rfl,
    ← diagonal_eq_iff E M (finiteDimensional_dolbeaultCohomology E M)]
  simp only [diagonal_one]

/-- **Euler characteristic via Hodge numbers.** The alternating sum of the real Betti
numbers is the alternating sum of Dolbeault dimensions, with sign given by total degree. -/
theorem alternatingSum_finrank_deRhamCohomology_eq_dolbeault :
    (∑ k ∈ range (2 * finrank ℂ E + 1),
      (-1 : ℤ) ^ k * finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M k)) =
    ∑ k ∈ range (2 * finrank ℂ E + 1),
      (-1 : ℤ) ^ k * (∑ p ∈ range (k + 1), finrank ℂ (dolbeaultCohomology E M ℂ p (k - p))) := by
  have : Subsingleton ((complexDeRhamComplex 𝓘(ℝ, E) M).X (2 * finrank ℂ E + 1)) := by
    rcases isEmpty_or_nonempty M with h | h
    · exact (complexDeRhamComplex.formEquiv 𝓘(ℝ, E) (M := M) _).injective.subsingleton
    have := FiniteDimensional.of_locallyCompact_manifold M 𝓘(ℂ, E)
    apply complexDeRhamComplex.subsingleton_X_of_finrank_lt
    rw [finrank_real_of_complex]
    exact Nat.lt_succ_self _
  simpa only [diagonal_one] using
    alternating_betti_eq_diagonal E M (finiteDimensional_dolbeaultCohomology E M) (2 * finrank ℂ E)

end TauCeti
