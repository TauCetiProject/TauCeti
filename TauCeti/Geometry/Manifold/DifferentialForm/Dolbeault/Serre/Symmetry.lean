/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Serre.Cohomology
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Serre symmetry for scalar Dolbeault cohomology

Choose a Hermitian metric and the complex orientation. The conjugate Hodge star on harmonic
representatives identifies the cohomology groups in complementary bidegrees conjugate-linearly,
so their complex dimensions agree. No Kähler assumption is needed.

## References

* Jean-Pierre Demailly, *Complex Analytic and Differential Geometry*, Chapter VI,
  (7.3) and (8.12).
-/

public section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Serre symmetry of the Hodge diamond.** On a compact complex manifold of complex
dimension `n`, the Hodge numbers `h^(p,q)` and `h^(n-p,n-q)` agree for `p,q ≤ n`. -/
theorem finrank_dolbeaultCohomology_serre {p q : ℕ} (hp : p ≤ finrank ℂ E)
    (hq : q ≤ finrank ℂ E) :
    finrank ℂ (dolbeaultCohomology E M ℂ p q) =
      finrank ℂ (dolbeaultCohomology E M ℂ (finrank ℂ E - p) (finrank ℂ E - q)) := by
  by_cases hn : finrank ℂ E = 0
  · obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [hn, Nat.sub_zero]
  have : FiniteDimensional ℂ E := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero hn)
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let J := ofComplexManifold E M
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := Bundle.instIsContMDiffRiemannianBundle g
  have hJ := J.inner_apply_left_eq_neg hg
  exact (dolbeaultCohomology.barHodgeStarEquiv (complexManifoldOrientation E M) hJ
    (Nat.add_sub_of_le hp) (Nat.add_sub_of_le hq)).finrank_eqₛₗ

end TauCeti
