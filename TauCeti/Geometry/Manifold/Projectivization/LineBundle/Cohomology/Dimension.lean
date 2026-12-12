/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Sum
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Topology.Sheaves.Cech.ClosedEmbedding

/-!
# First cohomology of split holomorphic bundles on the projective line

On the complex projective line the summand `𝒪(k)` contributes `max(-k - 1, 0)` to the
dimension of the first Čech cohomology of the sheaf of holomorphic sections. For twists
of a direct sum, this determines the exact vanishing threshold from the least summand degree.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16–17.
-/

public noncomputable section

open CategoryTheory Limits OnePoint
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

/-- The comparison between the sections of `𝒪(k[∞])` on the Riemann sphere and those of
`𝒪(k)` on the projective line induces an isomorphism in each cohomological degree. -/
instance (k : ℤ) (q : ℕ) :
    IsIso (TopCat.Hom.cechCohomologyPullback projectiveLineToSphere q (twistCoreDivisorHom k)) := by
  have : IsIso (twistCoreDivisorHom k) := isIso_twistCoreDivisorHom
  have he : (projectiveLineToSphere : _ → _) = (equivProjectivization ℂ).symm :=
    funext projectiveLineToSphere_apply
  apply TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range
  · rw [he]
    simpa [Diffeomorph.coe_toHomeomorph] using
      (diffeomorphProjectivization ℂ ω).symm.toHomeomorph.isInducing
  · rw [he, (equivProjectivization ℂ).symm.surjective.range_eq]
    exact isClosed_univ

/-- Finiteness of sphere divisor cohomology transfers to the corresponding line bundle on
`ℂℙ¹`. In degrees zero and one the divisor groups are finite-dimensional for every `k`. -/
instance (k : ℤ) (q : ℕ)
    [FiniteDimensional ℂ (divisorCechCohomology (k • WeilDivisor.ofPoint (∞ : OnePoint ℂ)) q)] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := 1) k).Fiber q) :=
  Module.Finite.equiv (asIso (TopCat.Hom.cechCohomologyPullback projectiveLineToSphere q
    (twistCoreDivisorHom k))).toLinearEquiv

/-- Cohomology of a split holomorphic bundle on `ℂℙⁿ` is finite-dimensional in every degree
in which the cohomology of each summand is finite-dimensional. -/
instance {ι : Type} [Fintype ι] (n : ℕ) (k : ι → ℤ) (q : ℕ)
    [∀ i, FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) ℂ
      (twistCore (𝕜 := ℂ) (n := n) (k i)).Fiber q)] :
    FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (ι → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) k).Fiber q) := by
  classical
  have := ModuleCat.finite_biproduct fun i ↦ holomorphicSectionCechCohomology
    𝓘(ℂ, Fin n → ℂ) ℂ (twistCore (𝕜 := ℂ) (n := n) (k i)).Fiber q
  exact Module.Finite.equiv (twistSumCechIso n k q).symm.toLinearEquiv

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
  classical
  rw [(twistSumCechIso 1 k 1).toLinearEquiv.finrank_eq, ModuleCat.finrank_biproduct]
  simp

end Projectivization
