/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.LineBundle.MeromorphicSection
public import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Trivialization

/-!
# The degree of the tangent bundle of a compact Riemann surface

The holomorphic tangent bundle `TX` of a compact connected Hausdorff Riemann surface `X` is a
holomorphic line bundle, with fibres `TangentSpace 𝓘(ℂ) x`. This file computes its degree,
`deg TX = χ(X) = 2 - 2g`, where `g` is the topological genus defined by `χ(X) = 2 - 2g`, and draws
the consequences of Riemann–Roch for the holomorphic vector fields `H⁰(X, TX)` and the first
cohomology `H¹(X, TX)`: `h⁰(TX) - h¹(TX) = 3 - 3g`; in genus at least two there are no nonzero
holomorphic vector fields and `h¹(TX) = 3g - 3`; in genus zero `H¹(X, TX) = 0` and the holomorphic
vector fields form a space of dimension three.

The degree is read off a meromorphic section. A `1`-form `η` meromorphic and of finite order
everywhere has a canonical divisor `K = div η` of degree `-χ(X)`
(`TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_neg_eulerChar`). The vector field `v` dual
to `η`, with `η(v) = 1` wherever `η` does not vanish, is a meromorphic section of `TX`. In the chart
`z` at a point, `η = f dz` and the coordinate of `v` in the trivialization of `TX` is `dz(v)`
(`TauCeti.Manifold.trivializationAt_snd_eq_mfderiv_chartAt`), so the coordinate of `v` is `1 / f`.
Hence `v` has divisor `-K` and `deg TX = -deg K = χ(X)`.

## Main results

All in the namespace `TauCeti.RiemannSurface`:

* `lineBundleDegree_tangentSpace`: `deg TX = χ(X)`.
* `lineBundleDegree_tangentSpace_eq_two_sub_two_mul_genus`: `deg TX = 2 - 2g`.
* `finrank_holomorphicSectionSheaf_tangentSpace_euler_characteristic`:
  `h⁰(TX) - h¹(TX) = 3 - 3g`.
* `finrank_holomorphicSectionSheaf_tangentSpace_eq_zero_of_two_le_genus` and
  `finrank_holomorphicSectionCechCohomology_tangentSpace_one_of_two_le_genus`: for `g ≥ 2`,
  `h⁰(TX) = 0` and `h¹(TX) = 3g - 3`.
* `subsingleton_holomorphicSectionCechCohomology_tangentSpace_one_of_genus_eq_zero` and
  `finrank_holomorphicSectionSheaf_tangentSpace_of_genus_eq_zero`: for `g = 0`, `h¹(TX) = 0` and
  `h⁰(TX) = 3`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§16–17 (the Riemann–Roch theorem and the degree of the canonical divisor) and §29 (holomorphic
  line bundles and their degree).
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter V §1 (canonical divisors) and Chapter VI §3
  (Riemann–Roch).
-/

public noncomputable section

open Bundle CategoryTheory Filter Module Opposite Set Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

open _root_.TauCeti.AlgebraicGeometry (WeilDivisor)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

local instance instIsManifoldAnalyticTangent : IsManifold 𝓘(ℂ) ω X :=
  IsManifold.of_ne_zero ω one_ne_zero inferInstance

/-! ### The vector field dual to a `1`-form -/

/-- **`η = f dz` pairs with the trivialization of the tangent bundle.** In the chart `z` at `x`,
the coefficient `f` of a `1`-form `η` times the coordinate of a tangent vector `v` in the
trivialization of the tangent bundle at `x` is `η(v)`. -/
private theorem coeff_mul_trivializationAt_tangentSpace_snd (η : OneForm X) {x z : X}
    (hz : z ∈ (chartAt ℂ x).source) (v : TangentSpace 𝓘(ℂ) z) :
    η.coeff (chartAt ℂ x) (chartAt ℂ x z) * (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x ⟨z, v⟩).2 =
      η z v := by
  have h := OneForm.coeff_smul_mvfderiv η (IsManifold.chart_mem_maximalAtlas x)
    ((chartAt ℂ x).map_source hz)
  rw [(chartAt ℂ x).left_inv hz] at h
  rw [Manifold.trivializationAt_snd_eq_mfderiv_chartAt hz, ← h, smul_apply, smul_eq_mul]
  -- `mvfderiv` of the chart is its `mfderiv`, read in `ℂ`
  rfl

/-- The vector field dual to a `1`-form `η`: at `z` the tangent vector `v` with `η(v) = 1` when
`η z ≠ 0`, and `0` when `η z = 0`. -/
private def dualVectorField (η : OneForm X) (z : X) : TangentSpace 𝓘(ℂ) z :=
  (η z ((tangentSpaceCastModel 𝓘(ℂ) z).symm 1))⁻¹ • (tangentSpaceCastModel 𝓘(ℂ) z).symm 1

/-- In the chart `z` at `x`, the coordinate of the vector field dual to `η = f dz` is `1 / f`. -/
private theorem trivializationAt_dualVectorField (η : OneForm X) {x z : X}
    (hz : z ∈ (chartAt ℂ x).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x ⟨z, dualVectorField η z⟩).2 =
      (η.coeff (chartAt ℂ x) (chartAt ℂ x z))⁻¹ := by
  have h := coeff_mul_trivializationAt_tangentSpace_snd η hz (dualVectorField η z)
  by_cases hu : η z ((tangentSpaceCastModel 𝓘(ℂ) z).symm 1) = 0
  · -- `η` vanishes at `z`, so both its coefficient and the dual vector are zero
    have hη : η z = 0 := covector_ext (v := (tangentSpaceCastModel 𝓘(ℂ) z).symm 1)
      (by simp) (by simpa using hu)
    have hc := OneForm.coeff_smul_mvfderiv η (IsManifold.chart_mem_maximalAtlas x)
      ((chartAt ℂ x).map_source hz)
    rw [(chartAt ℂ x).left_inv hz, hη, smul_eq_zero] at hc
    have hv : dualVectorField η z = 0 := by simp [dualVectorField, hu]
    rw [hv, Manifold.trivializationAt_snd_eq_mfderiv_chartAt hz, map_zero,
      hc.resolve_right (OneForm.mvfderiv_ne_zero (IsManifold.chart_mem_maximalAtlas x) hz),
      inv_zero]
    -- the zero of the model fibre `TangentSpace 𝓘(ℂ) (chartAt ℂ x z)` is the zero of `ℂ`
    rfl
  · rw [dualVectorField, map_smul, smul_eq_mul, inv_mul_cancel₀ hu] at h
    exact eq_inv_of_mul_eq_one_right h

/-! ### The degree of the tangent bundle -/

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **The degree of the tangent bundle is the Euler characteristic.** The holomorphic tangent
bundle of a compact connected Hausdorff Riemann surface `X` has degree `χ(X)`. -/
theorem lineBundleDegree_tangentSpace :
    lineBundleDegree (TangentSpace 𝓘(ℂ) : X → Type) = eulerChar X := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := X)
  obtain ⟨η, hη, hη₀, rfl⟩ := hK.exists_divisor_eq
  have hdeg := hK.degree_eq_neg_eulerChar
  -- in the chart at `x`, the dual vector field has coordinate the inverse of `η`'s coefficient
  have hev (x : X) : (fun z ↦ (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x
      ⟨z, dualVectorField η z⟩).2) ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      (η.coeff (chartAt ℂ x))⁻¹ := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
    rw [Function.comp_apply, Pi.inv_apply,
      trivializationAt_dualVectorField η ((chartAt ℂ x).map_target hw), (chartAt ℂ x).right_inv hw]
  rw [lineBundleDegree_eq_degree_of_meromorphicOrderAt_eq (s := dualVectorField η)
    (D := -η.divisor) (fun x ↦ ?_) (fun x ↦ ?_), map_neg, hdeg, neg_neg]
  · rw [meromorphicAt_def]
    exact ((OneForm.meromorphicAt_def η x).1 (hη x)).inv.congr
      ((hev x).symm.filter_mono nhdsWithin_le_nhds)
  · rw [meromorphicOrderAt_def,
      _root_.meromorphicOrderAt_congr ((hev x).filter_mono nhdsWithin_le_nhds),
      _root_.meromorphicOrderAt_inv, ← OneForm.order_def]
    have hc := OneForm.coeff_divisor hη x
    rw [WeilDivisor.coeff] at hc
    rw [neg_apply, hc, WithTop.LinearOrderedAddCommGroup.coe_neg,
      WithTop.coe_untop₀_of_ne_top (hη₀ x)]

/-- **`deg TX = 2 - 2g`.** The holomorphic tangent bundle of a compact connected Hausdorff Riemann
surface of genus `g` has degree `2 - 2g`. -/
theorem lineBundleDegree_tangentSpace_eq_two_sub_two_mul_genus :
    lineBundleDegree (TangentSpace 𝓘(ℂ) : X → Type) = 2 - 2 * (genus X : ℤ) := by
  rw [lineBundleDegree_tangentSpace, eulerChar_eq_two_sub_two_mul_genus]

/-! ### Holomorphic vector fields and `H¹(X, TX)` -/

/-- **Riemann–Roch for the tangent bundle.** On a compact connected Hausdorff Riemann surface of
genus `g`, the holomorphic vector fields and the first cohomology of the tangent bundle satisfy
`h⁰(TX) - h¹(TX) = 3 - 3g`. -/
theorem finrank_holomorphicSectionSheaf_tangentSpace_euler_characteristic :
    (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ (TangentSpace 𝓘(ℂ) : X → Type)).obj.obj
        (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ (TangentSpace 𝓘(ℂ) : X → Type) 1) =
      3 - 3 * (genus X : ℤ) := by
  rw [finrank_holomorphicSectionSheaf_euler_characteristic,
    lineBundleDegree_tangentSpace_eq_two_sub_two_mul_genus, analyticGenus_eq_genus]
  ring

/-- **No holomorphic vector fields in genus at least two.** A compact connected Hausdorff Riemann
surface of genus at least two has no nonzero holomorphic vector fields. -/
theorem finrank_holomorphicSectionSheaf_tangentSpace_eq_zero_of_two_le_genus (hg : 2 ≤ genus X) :
    finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ (TangentSpace 𝓘(ℂ) : X → Type)).obj.obj
      (op ⊤)) = 0 :=
  finrank_holomorphicSectionSheaf_eq_zero_of_lineBundleDegree_neg <| by
    rw [lineBundleDegree_tangentSpace_eq_two_sub_two_mul_genus]
    omega

/-- **`h¹(TX) = 3g - 3` in genus at least two.** On a compact connected Hausdorff Riemann surface
of genus `g ≥ 2`, the first cohomology of the tangent bundle has dimension `3g - 3`. -/
theorem finrank_holomorphicSectionCechCohomology_tangentSpace_one_of_two_le_genus
    (hg : 2 ≤ genus X) :
    (finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ (TangentSpace 𝓘(ℂ) : X → Type) 1) : ℤ) =
      3 * genus X - 3 := by
  have h := finrank_holomorphicSectionSheaf_tangentSpace_euler_characteristic (X := X)
  rw [finrank_holomorphicSectionSheaf_tangentSpace_eq_zero_of_two_le_genus hg] at h
  omega

/-- **`H¹(X, TX) = 0` in genus zero.** On a compact connected Hausdorff Riemann surface of genus
zero, the tangent bundle has degree `2 > 2g - 2`, so its first cohomology vanishes. -/
theorem subsingleton_holomorphicSectionCechCohomology_tangentSpace_one_of_genus_eq_zero
    (hg : genus X = 0) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ (TangentSpace 𝓘(ℂ) : X → Type) 1) :=
  subsingleton_holomorphicSectionCechCohomology_one_of_lineBundleDegree_gt <| by
    rw [lineBundleDegree_tangentSpace_eq_two_sub_two_mul_genus, analyticGenus_eq_genus, hg]
    norm_num

/-- **Three holomorphic vector fields in genus zero.** On a compact connected Hausdorff Riemann
surface of genus zero, the holomorphic vector fields form a complex vector space of dimension
three. -/
theorem finrank_holomorphicSectionSheaf_tangentSpace_of_genus_eq_zero (hg : genus X = 0) :
    finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ (TangentSpace 𝓘(ℂ) : X → Type)).obj.obj
      (op ⊤)) = 3 := by
  have := subsingleton_holomorphicSectionCechCohomology_tangentSpace_one_of_genus_eq_zero hg
  have h := finrank_holomorphicSectionSheaf_tangentSpace_euler_characteristic (X := X)
  rw [finrank_zero_of_subsingleton (M := holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
    (TangentSpace 𝓘(ℂ) : X → Type) 1), hg] at h
  omega

end TauCeti.RiemannSurface
