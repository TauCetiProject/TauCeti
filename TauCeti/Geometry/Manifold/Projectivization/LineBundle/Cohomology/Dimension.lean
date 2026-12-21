/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Sum

/-!
# First cohomology of split holomorphic bundles on the projective line

On the complex projective line the summand `𝒪(k)` contributes `max(-k - 1, 0)` to the
dimension of the first Čech cohomology of the sheaf of holomorphic sections. For twists
of a direct sum, this determines the exact vanishing threshold from the least summand degree.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16–17.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

/-- The first cohomology of the holomorphic line bundle `𝒪(k)` on `ℂℙ¹` has dimension
`max(-k - 1, 0)`. -/
@[simp]
theorem finrank_holomorphicSectionCechCohomology_one_twistCore (k : ℤ) :
    Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := 1) k).Fiber 1) = (-k - 1).toNat := by
  rw [← (asIso (TopCat.Hom.cechCohomologyPullback projectiveLineToSphere 1
    (twistCoreDivisorHom k))).toLinearEquiv.finrank_eq]
  simp [map_zsmul]

/-- On `ℂℙ¹` the dimension of the first cohomology of a split holomorphic bundle
`⨁ᵢ 𝒪(kᵢ)` is the sum of the contributions `max(-kᵢ - 1, 0)` of its summands. -/
@[simp]
theorem finrank_holomorphicSectionCechCohomology_one_twistSumCore {ι : Type} [Fintype ι]
    (k : ι → ℤ) :
    Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ι → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1) = ∑ i, (-k i - 1).toNat := by
  simp [finrank_holomorphicSectionCechCohomology_twistSumCore]

/-- On the projective line the first cohomology of a line vanishes exactly from degree
`-1` onwards. -/
theorem isZero_holomorphicSectionCechCohomology_one_twistCore_iff (k : ℤ) :
    Limits.IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := 1) k).Fiber 1) ↔ -1 ≤ k := by
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_zero_iff (R := ℂ),
    finrank_holomorphicSectionCechCohomology_one_twistCore]
  omega

/-- First cohomology vanishes precisely when each summand has degree at least `-1`. -/
theorem isZero_holomorphicSectionCechCohomology_one_twistSumCore_iff {ι : Type} [Fintype ι]
    (k : ι → ℤ) :
    Limits.IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ι → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1) ↔ ∀ i, -1 ≤ k i := by
  rw [isZero_holomorphicSectionCechCohomology_twistSumCore_iff]
  exact forall_congr' fun i ↦ isZero_holomorphicSectionCechCohomology_one_twistCore_iff (k i)

end Projectivization
