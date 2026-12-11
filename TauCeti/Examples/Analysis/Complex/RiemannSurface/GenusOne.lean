/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Complex.RiemannSurface.Branch.Sphere
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Basic
import TauCeti.Analysis.Complex.RiemannSurface.WeierstrassMap

/-!
# Checks of Riemann–Roch, Serre duality and the genus on a complex torus

These examples check the cohomology of divisor sheaves and the genus of the complex torus
`E = ℂ / L` of a period pair `L`, a compact Riemann surface of genus one, with the Riemann sphere
`ℙ¹` for contrast.

* On `ℙ¹`, `𝒪` has `(h⁰, h¹) = (1, 0)` and every canonical divisor has degree `-2`. On `E`, `𝒪`
  has `(h⁰, h¹) = (1, 1)` and every canonical divisor has degree `0`. So Riemann–Roch for `𝒪` on
  `E` reads `1 - 1 = 0 + 1 - 1`, and without `h¹` it would read `1 = 0`.
* `𝒪` has degree `0 = 2 g - 2` on `E`, and `H¹(E, 𝒪) ≠ 0`. So the vanishing of `H¹(𝒪(D))` for
  `deg D > 2 g - 2` (`TauCeti.RiemannSurface.subsingleton_divisorCechCohomology_one_of_degree_gt`)
  fails at `deg D = 2 g - 2`. The divisor sheaf `𝒪(P)` of a point has degree one and
  `(h⁰, h¹) = (1, 0)`.
* The Weierstrass map `℘ : E → ℙ¹` (`PeriodPair.weierstrassSphereMap`) has degree `2` and
  ramification degree `4`, at the four half periods. The canonical-divisor form
  `2 g_an - 2 = -2 deg f + deg R_f` of Riemann–Hurwitz reads `0 = -4 + 4`, so the analytic genus
  is `1`. The topological form `χ = 2 deg f - deg R_f` gives `χ(E) = 0`, so the topological genus
  is `1` too.

The analytic genus of `E` is computed from its holomorphic `1`-forms: they are the multiples of
`dz` (`TauCeti.RiemannSurface.finrank_holomorphicOneForms_torus`), and `h⁰(K) = g_an`
(`TauCeti.RiemannSurface.finrank_holomorphicOneForms_eq_analyticGenus`).

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§16–17.
-/

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

variable (L : PeriodPair)

/-! ### `𝒪` on `ℙ¹` and on a torus -/

/-- **`𝒪` has `(h⁰, h¹) = (1, 0)` on `ℙ¹` and `(1, 1)` on `ℂ / L`; canonical divisors have degree
`-2` on `ℙ¹` and `0` on `ℂ / L`.** -/
example {K : WeilDivisor (OnePoint ℂ)} (hK : IsCanonicalDivisor K)
    {K' : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ)} (hK' : IsCanonicalDivisor K') :
    Module.finrank ℂ ((divisorSheaf (0 : WeilDivisor (OnePoint ℂ))).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor (OnePoint ℂ)) 1) = 0 ∧
      WeilDivisor.degree K = -2 ∧
      Module.finrank ℂ ((divisorSheaf
        (0 : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ))).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ
        (divisorCechCohomology (0 : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ)) 1) = 1 ∧
      WeilDivisor.degree K' = 0 := by
  refine ⟨finrank_divisorSheaf_zero, finrank_divisorCechCohomology_zero_one_sphere,
    hK.degree_eq_neg_two_of_sphere, finrank_divisorSheaf_zero, ?_,
    degree_eq_zero_of_isCanonicalDivisor_torus hK'⟩
  rw [← analyticGenus_eq_finrank_divisorCechCohomology,
    ← finrank_holomorphicOneForms_eq_analyticGenus, finrank_holomorphicOneForms_torus]

/-- **Riemann–Roch needs `h¹`.** On `ℂ / L`, `h⁰(𝒪) = 1` while `deg 0 + 1 - g_an = 0`. -/
example :
    (Module.finrank ℂ ((divisorSheaf
        (0 : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ))).obj.obj (op ⊤)) : ℤ) ≠
      WeilDivisor.degree (0 : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ)) + 1 -
        analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) := by
  rw [finrank_divisorSheaf_zero, map_zero, ← finrank_holomorphicOneForms_eq_analyticGenus,
    finrank_holomorphicOneForms_torus]
  norm_num

/-! ### The vanishing threshold `deg D > 2 g - 2` -/

/-- **The vanishing threshold is strict.** On `ℂ / L`, `𝒪` has degree `0 = 2 g_an - 2`, and
`H¹(𝒪)` is not zero. -/
example :
    WeilDivisor.degree (0 : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ)) =
        2 * (analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) : ℤ) - 2 ∧
      ¬ Subsingleton
        (divisorCechCohomology (0 : WeilDivisor (AddAction.orbitRel.Quotient L.lattice ℂ)) 1) := by
  have hg : analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) = 1 := by
    rw [← finrank_holomorphicOneForms_eq_analyticGenus, finrank_holomorphicOneForms_torus]
  refine ⟨by simp [hg], fun h ↦ ?_⟩
  have h1 := analyticGenus_eq_finrank_divisorCechCohomology
    (X := AddAction.orbitRel.Quotient L.lattice ℂ)
  rw [hg, Module.finrank_zero_of_subsingleton] at h1
  exact one_ne_zero h1

/-- **A point has `(h⁰, h¹) = (1, 0)` on `ℂ / L`**: `𝒪(P)` has degree `1 > 2 g_an - 2 = 0`. -/
example (x : AddAction.orbitRel.Quotient L.lattice ℂ) :
    Module.finrank ℂ ((divisorSheaf (WeilDivisor.ofPoint x)).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology (WeilDivisor.ofPoint x) 1) = 0 := by
  have hg : analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) = 1 := by
    rw [← finrank_holomorphicOneForms_eq_analyticGenus, finrank_holomorphicOneForms_torus]
  have hD : 2 * (analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) : ℤ) - 2 <
      WeilDivisor.degree (WeilDivisor.ofPoint x) := by
    simp [hg]
  have h0 := finrank_divisorSheaf_of_degree_gt hD
  have := subsingleton_divisorCechCohomology_one_of_degree_gt hD
  rw [WeilDivisor.degree_ofPoint, hg] at h0
  exact ⟨by omega, Module.finrank_zero_of_subsingleton⟩

/-! ### The Weierstrass double cover -/

/-- **Both genera of `ℂ / L` are `1`.** The Weierstrass map `℘ : ℂ / L → ℙ¹` has degree `2` and
ramification degree `4`. A canonical divisor `K` has `2 g_an - 2 = deg K = -2 · 2 + 4`, and
`2 - 2 g = χ(ℂ / L) = 2 · 2 - 4`. -/
example :
    analyticGenus (AddAction.orbitRel.Quotient L.lattice ℂ) = 1 ∧
      genus (AddAction.orbitRel.Quotient L.lattice ℂ) = 1 := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := AddAction.orbitRel.Quotient L.lattice ℂ)
  have h₁ := hK.degree_eq_two_mul_analyticGenus_sub_two
  rw [hK.degree_eq_neg_two_mul_degree_add_ramificationDegree L.weierstrassSphereMap,
    L.degree_weierstrassSphereMap, L.ramificationDegree_weierstrassSphereMap] at h₁
  have h₂ := L.weierstrassSphereMap.eulerChar_eq_two_mul_degree_sub_ramificationDegree
  rw [L.degree_weierstrassSphereMap, L.ramificationDegree_weierstrassSphereMap] at h₂
  exact ⟨by omega, genus_eq_of_eulerChar_eq (by rw [h₂]; norm_num)⟩
