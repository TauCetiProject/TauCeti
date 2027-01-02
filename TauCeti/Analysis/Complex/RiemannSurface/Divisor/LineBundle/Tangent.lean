/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.LineBundle.MeromorphicSection
public import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality

/-!
# The degree of the tangent bundle of a compact Riemann surface

The holomorphic tangent bundle `TX` of a compact connected Hausdorff Riemann surface `X` is a
holomorphic line bundle, with fibres `TangentSpace 𝓘(ℂ) x`. This file computes its degree,
`deg TX = χ(X) = 2 - 2g`, where `g` is the topological genus defined by `χ(X) = 2 - 2g`, and draws
the consequences of Riemann–Roch for the holomorphic vector fields `H⁰(X, TX)` and the first
cohomology `H¹(X, TX)`: `h⁰(TX) - h¹(TX) = 3 - 3g`; in genus at least two there are no nonzero
holomorphic vector fields and `h¹(TX) = 3g - 3`; in genus zero `H¹(X, TX) = 0` and the holomorphic
vector fields form a space of dimension three.

The same count applies to the tangent bundle twisted down at finitely many points
`p₀, …, pₖ`, repetitions allowed: the line bundle `TX(-D)`, for `D = p₀ + ⋯ + pₖ`, whose
holomorphic sections are the holomorphic vector fields vanishing on `D` (the infinitesimal
automorphisms of `X` fixing the marks, when `D` is the set of marks), built as the iterated
negative point twist `TauCeti.iteratedNegPointTwistCore`. It has degree `2 - 2g - |D|`, where
`|D| = k + 1` counts the points with multiplicity, and Riemann–Roch gives
`h⁰(TX(-D)) - h¹(TX(-D)) = 3 - 3g - |D|`. When `2g - 2 + |D| > 0`, the stability condition of a
marked curve, the degree is negative, so there are no nonzero holomorphic vector fields vanishing
on `D` and `h¹(TX(-D)) = 3g - 3 + |D|`. In genus zero with `|D| ≤ 3` the first cohomology
vanishes and `h⁰(TX(-D)) = 3 - |D|`; with `|D| ≥ 3` there are no such vector fields.

The degree is read off a meromorphic section. A `1`-form `η` meromorphic and of finite order
everywhere has a canonical divisor `K = div η` of degree `-χ(X)`
(`TauCeti.RiemannSurface.IsCanonicalDivisor.degree_eq_neg_eulerChar`). The vector field `v` dual
to `η`, with `η(v) = 1` wherever `η` does not vanish, is a meromorphic section of `TX`. In the chart
`z` at a point, `η = f dz` and `f` times the coordinate of `v` in the trivialization of `TX` is
`η(v)` (`TauCeti.RiemannSurface.OneForm.coeff_mul_trivializationAt_snd`), so the coordinate of `v`
is `1 / f`.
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
* `lineBundleDegree_iteratedNegPointTwist_tangentSpace`: `deg TX(-D) = 2 - 2g - |D|`.
* `finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_euler_characteristic`:
  `h⁰(TX(-D)) - h¹(TX(-D)) = 3 - 3g - |D|`.
* `finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_eq_zero_of_pos` and
  `finrank_holomorphicSectionCechCohomology_iteratedNegPointTwist_tangentSpace_one_of_pos`: if
  `2g - 2 + |D| > 0`, then `h⁰(TX(-D)) = 0` and `h¹(TX(-D)) = 3g - 3 + |D|`.
* `subsingleton_holomorphicSectionCechCohomology_iteratedNegPointTwist_tangentSpace_one_of_lt`: if
  `4g + |D| < 4`, that is, in genus zero with `|D| ≤ 3`, then `h¹(TX(-D)) = 0`.
* `finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_of_genus_eq_zero`: for
  `g = 0`, `h⁰(TX(-D)) = 3 - |D|` when `|D| ≤ 3`, and `h⁰(TX(-D)) = 0` otherwise.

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

/-- The vector field dual to a `1`-form `η`: at `z` the tangent vector `v` with `η(v) = 1` when
`η z ≠ 0`, and `0` when `η z = 0`. -/
private def dualVectorField (η : OneForm X) (z : X) : TangentSpace 𝓘(ℂ) z :=
  (η z ((tangentSpaceCastModel 𝓘(ℂ) z).symm 1))⁻¹ • (tangentSpaceCastModel 𝓘(ℂ) z).symm 1

/-- In the chart `z` at `x`, the coordinate of the vector field dual to `η = f dz` is `1 / f`. -/
private theorem trivializationAt_dualVectorField (η : OneForm X) {x z : X}
    (hz : z ∈ (chartAt ℂ x).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x ⟨z, dualVectorField η z⟩).2 =
      (η.coeff (chartAt ℂ x) (chartAt ℂ x z))⁻¹ := by
  have h := η.coeff_mul_trivializationAt_snd hz (dualVectorField η z)
  by_cases hu : η z ((tangentSpaceCastModel 𝓘(ℂ) z).symm 1) = 0
  · -- `η` vanishes at `z`, so both its coefficient and the dual vector are zero
    have hη : η z = 0 := covector_ext (v := (tangentSpaceCastModel 𝓘(ℂ) z).symm 1)
      (by simp) (by simpa using hu)
    have hc : η.coeff (chartAt ℂ x) (chartAt ℂ x z) = 0 :=
      (η.coeff_eq_iff (IsManifold.chart_mem_maximalAtlas x) hz).2 (by rw [zero_smul, hη])
    have hv : dualVectorField η z = 0 := by simp [dualVectorField, hu]
    rw [hv, ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) _ (by simpa using hz),
      map_zero, hc, inv_zero]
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

/-! ### Holomorphic vector fields vanishing at finitely many points -/

/-- **The degree of the twisted tangent bundle.** Twisting the tangent bundle of a compact
connected Hausdorff Riemann surface of genus `g` down at the points `p, l₀, l₁, …`, repetitions
allowed, gives a line bundle `TX(-D)` of degree `2 - 2g - |D|`, where `|D| = l.length + 1`. -/
theorem lineBundleDegree_iteratedNegPointTwist_tangentSpace (p : X) (l : List X) :
    lineBundleDegree (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber =
      2 - 2 * (genus X : ℤ) - (l.length + 1) := by
  rw [lineBundleDegree_iteratedNegPointTwist,
    lineBundleDegree_tangentSpace_eq_two_sub_two_mul_genus]

/-- **Riemann–Roch for the tangent bundle twisted at the marks.** On a compact connected Hausdorff
Riemann surface of genus `g`, the tangent bundle twisted down at the points `p, l₀, l₁, …`,
repetitions allowed, satisfies `h⁰(TX(-D)) - h¹(TX(-D)) = 3 - 3g - |D|`, where
`|D| = l.length + 1`. Its holomorphic sections are the holomorphic vector fields vanishing on
`D`. -/
theorem finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_euler_characteristic
    (p : X) (l : List X) :
    (finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ
        (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber).obj.obj
          (op ⊤)) : ℤ) -
        finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
          (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber 1) =
      3 - 3 * (genus X : ℤ) - (l.length + 1) := by
  rw [finrank_holomorphicSectionSheaf_euler_characteristic,
    lineBundleDegree_iteratedNegPointTwist_tangentSpace, analyticGenus_eq_genus]
  ring

/-- **No holomorphic vector fields vanish at the marks of a stable curve.** On a compact connected
Hausdorff Riemann surface of genus `g` with points `p, l₀, l₁, …`, repetitions allowed, and
`|D| = l.length + 1`, if `2g - 2 + |D| > 0` then no nonzero holomorphic vector field vanishes on
`D`: `h⁰(TX(-D)) = 0`. -/
theorem finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_eq_zero_of_pos
    {p : X} {l : List X} (hD : 0 < 2 * (genus X : ℤ) - 2 + (l.length + 1)) :
    finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ
      (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber).obj.obj
        (op ⊤)) = 0 :=
  finrank_holomorphicSectionSheaf_eq_zero_of_lineBundleDegree_neg <| by
    rw [lineBundleDegree_iteratedNegPointTwist_tangentSpace]
    omega

/-- **`h¹(TX(-D)) = 3g - 3 + |D|` for a stable marked curve.** On a compact connected Hausdorff
Riemann surface of genus `g` with points `p, l₀, l₁, …`, repetitions allowed, and
`|D| = l.length + 1`, if `2g - 2 + |D| > 0` then the first cohomology of the tangent bundle
twisted down on `D` has dimension `3g - 3 + |D|`. -/
theorem finrank_holomorphicSectionCechCohomology_iteratedNegPointTwist_tangentSpace_one_of_pos
    {p : X} {l : List X} (hD : 0 < 2 * (genus X : ℤ) - 2 + (l.length + 1)) :
    (finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
        (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber 1) : ℤ) =
      3 * genus X - 3 + (l.length + 1) := by
  have h := finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_euler_characteristic
    p l
  rw [finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_eq_zero_of_pos hD] at h
  omega

/-- **Vanishing of the first cohomology of the twisted tangent bundle.** On a compact connected
Hausdorff Riemann surface of genus `g` with points `p, l₀, l₁, …`, repetitions allowed, and
`|D| = l.length + 1`, if `4g + |D| < 4` then `H¹(X, TX(-D)) = 0`. The hypothesis says
`deg TX(-D) = 2 - 2g - |D| > 2g - 2`; it holds exactly in genus zero with at most three points. -/
theorem subsingleton_holomorphicSectionCechCohomology_iteratedNegPointTwist_tangentSpace_one_of_lt
    {p : X} {l : List X} (hD : 4 * (genus X : ℤ) + (l.length + 1) < 4) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
      (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber 1) :=
  subsingleton_holomorphicSectionCechCohomology_one_of_lineBundleDegree_gt <| by
    rw [lineBundleDegree_iteratedNegPointTwist_tangentSpace, analyticGenus_eq_genus]
    omega

/-- **Holomorphic vector fields vanishing at finitely many points in genus zero.** On a compact
connected Hausdorff Riemann surface of genus zero with points `p, l₀, l₁, …`, repetitions allowed,
the holomorphic vector fields vanishing on `D` form a space of dimension `3 - |D|` when
`|D| = l.length + 1 ≤ 3`, and of dimension `0` when `|D| ≥ 3`; as a natural number this dimension
is `2 - l.length`. -/
theorem finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_of_genus_eq_zero
    (hg : genus X = 0) (p : X) (l : List X) :
    finrank ℂ ((holomorphicSectionSheaf 𝓘(ℂ) ℂ
      (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber).obj.obj
        (op ⊤)) = 2 - l.length := by
  rcases le_or_gt 2 l.length with hl | hl
  · -- at least three points: the degree `2 - |D|` is negative
    rw [finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_eq_zero_of_pos
      (by rw [hg]; omega)]
    omega
  · -- at most two points: `H¹` vanishes and Riemann–Roch gives `h⁰ = 3 - |D|`
    have :=
      subsingleton_holomorphicSectionCechCohomology_iteratedNegPointTwist_tangentSpace_one_of_lt
        (p := p) (l := l) (by rw [hg]; omega)
    have h :=
      finrank_holomorphicSectionSheaf_iteratedNegPointTwist_tangentSpace_euler_characteristic p l
    rw [finrank_zero_of_subsingleton (M := holomorphicSectionCechCohomology 𝓘(ℂ) ℂ
      (iteratedNegPointTwistCore ℂ (TangentSpace 𝓘(ℂ) : X → Type) p l).Fiber 1), hg] at h
    omega

end TauCeti.RiemannSurface
