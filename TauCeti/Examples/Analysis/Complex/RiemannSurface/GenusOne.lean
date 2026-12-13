/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Torus.Genus
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Basic
import TauCeti.Analysis.Complex.RiemannSurface.WeierstrassMap

/-!
# Checks of Riemann–Roch, Serre duality and the genus in genus one

These examples check the cohomology of divisor sheaves on a compact connected Hausdorff Riemann
surface `X` of analytic genus `g_an = dim H¹(X, 𝒪) = 1`, with the Riemann sphere `ℙ¹` for
contrast, and both genus formulas on the Weierstrass double cover of a complex torus `ℂ / L`.

* On `ℙ¹`, `𝒪` has `(h⁰, h¹) = (1, 0)` and every canonical divisor has degree `-2`. On `X`, `𝒪`
  has `(h⁰, h¹) = (1, 1)` and every canonical divisor has degree `0`. So Riemann–Roch for `𝒪` on
  `X` reads `1 - 1 = 0 + 1 - 1`, and without `h¹` it would read `1 = 0`.
* `𝒪` has degree `0 = 2 g - 2` on `X`, and `H¹(X, 𝒪) ≠ 0`. So the vanishing of `H¹(𝒪(D))` for
  `deg D > 2 g - 2` (`TauCeti.RiemannSurface.subsingleton_divisorCechCohomology_one_of_degree_gt`)
  fails at `deg D = 2 g - 2`. The divisor sheaf `𝒪(D)` of a divisor of degree one has
  `(h⁰, h¹) = (1, 0)`.
* The Weierstrass map `℘ : ℂ / L → ℙ¹` (`PeriodPair.weierstrassSphereMap`) has degree `2`. Its
  ramification degree `4` comes from the canonical-divisor form `deg K = -2 deg f + deg R_f` of
  Riemann–Hurwitz with `deg K = 0` (`PeriodPair.ramificationDegree_weierstrassSphereMap`), and the
  ramification sits at the four half periods
  (`PeriodPair.setOf_one_lt_localMultiplicity_weierstrassSphereMap`). The last example checks
  these invariants against both genus formulas: the analytic genus of `ℂ / L` is `1`
  (`TauCeti.RiemannSurface.analyticGenus_torus`), and the canonical-divisor form reads
  `2 g_an - 2 = -2 · 2 + 4`; its topological genus is `1` (`Submodule.genus_orbitRelQuotient`),
  and the topological form `2 - 2 g = χ = 2 deg f - deg R_f` reads `0 = 2 · 2 - 4`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§16–17.
-/

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-! ### `𝒪` on `ℙ¹` and in genus one -/

/-- **`𝒪` has `(h⁰, h¹) = (1, 0)` on `ℙ¹` and `(1, 1)` in genus one; canonical divisors have degree
`-2` on `ℙ¹` and `0` in genus one.** -/
example (hX : analyticGenus X = 1) {K : WeilDivisor (OnePoint ℂ)} (hK : IsCanonicalDivisor K)
    {K' : WeilDivisor X} (hK' : IsCanonicalDivisor K') :
    Module.finrank ℂ ((divisorSheaf (0 : WeilDivisor (OnePoint ℂ))).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor (OnePoint ℂ)) 1) = 0 ∧
      WeilDivisor.degree K = -2 ∧
      Module.finrank ℂ ((divisorSheaf (0 : WeilDivisor X)).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor X) 1) = 1 ∧
      WeilDivisor.degree K' = 0 := by
  refine ⟨finrank_divisorSheaf_zero, finrank_divisorCechCohomology_zero_one_sphere,
    hK.degree_eq_neg_two_of_sphere, finrank_divisorSheaf_zero, ?_, ?_⟩
  · rw [← analyticGenus_eq_finrank_divisorCechCohomology, hX]
  · rw [hK'.degree_eq_two_mul_analyticGenus_sub_two, hX]
    norm_num

/-- **Riemann–Roch needs `h¹`.** In genus one, `h⁰(𝒪) = 1` while `deg 0 + 1 - g_an = 0`. -/
example (hX : analyticGenus X = 1) :
    (Module.finrank ℂ ((divisorSheaf (0 : WeilDivisor X)).obj.obj (op ⊤)) : ℤ) ≠
      WeilDivisor.degree (0 : WeilDivisor X) + 1 - analyticGenus X := by
  rw [finrank_divisorSheaf_zero, map_zero, hX]
  norm_num

/-! ### The vanishing threshold `deg D > 2 g - 2` -/

/-- **The vanishing threshold is strict.** In genus one, `𝒪` has degree `0 = 2 g_an - 2`, and
`H¹(𝒪)` is not zero. -/
example (hX : analyticGenus X = 1) :
    WeilDivisor.degree (0 : WeilDivisor X) = 2 * (analyticGenus X : ℤ) - 2 ∧
      ¬ Subsingleton (divisorCechCohomology (0 : WeilDivisor X) 1) :=
  ⟨by simp [hX], not_subsingleton_iff_nontrivial.mpr <| Module.nontrivial_of_finrank_eq_succ
    (n := 0) (by rw [← analyticGenus_eq_finrank_divisorCechCohomology, hX])⟩

/-- **A divisor of degree one has `(h⁰, h¹) = (1, 0)` in genus one**: its degree is
`1 > 2 g_an - 2 = 0`. -/
example (hX : analyticGenus X = 1) {D : WeilDivisor X} (hD : WeilDivisor.degree D = 1) :
    Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology D 1) = 0 := by
  have hgt : 2 * (analyticGenus X : ℤ) - 2 < WeilDivisor.degree D := by simp [hX, hD]
  have h0 := finrank_divisorSheaf_of_degree_gt hgt
  have := subsingleton_divisorCechCohomology_one_of_degree_gt hgt
  rw [hD, hX] at h0
  exact ⟨by omega, Module.finrank_zero_of_subsingleton⟩

/-! ### The Weierstrass double cover -/

/-- **`℘` agrees with both genus formulas.** The Weierstrass map `℘ : ℂ / L → ℙ¹` has degree `2`
and ramification degree `4`. With `g_an = 1` (`TauCeti.RiemannSurface.analyticGenus_torus`) the
canonical-divisor form of Riemann–Hurwitz reads `2 g_an - 2 = -2 · 2 + 4`, and with the topological
genus `g = 1` (`Submodule.genus_orbitRelQuotient`) the topological form reads
`2 - 2 g = 2 · 2 - 4`. -/
example (L : PeriodPair) :
    2 * (analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) : ℤ) - 2 =
        -2 * (degree L.weierstrassSphereMap : ℤ) + ramificationDegree L.weierstrassSphereMap ∧
      2 - 2 * (genus (AddAction.orbitRel.Quotient L.lattice ℂ) : ℤ) =
        2 * (degree L.weierstrassSphereMap : ℤ) - ramificationDegree L.weierstrassSphereMap := by
  rw [analyticGenus_torus, Submodule.genus_orbitRelQuotient, L.degree_weierstrassSphereMap,
    L.ramificationDegree_weierstrassSphereMap]
  norm_num
