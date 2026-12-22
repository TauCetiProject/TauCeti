/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.StandardCap.Profile
public import TauCeti.Geometry.Manifold.Cone
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.WarpedProd

/-!
# The standard cap away from its tip

A standard cap profile `f` gives a smooth positive definite metric
`dr² + f(r)² g_(Sⁿ)` on `(0, ∞) × Sⁿ`. We construct this metric using the native
warped-product construction and compute its scalar curvature from the native
Levi-Civita connection. It is nonnegative, and on the cylindrical end equals
`n(n-1)/2`, hence equals one when `n = 2`.

This is the punctured cap: the origin has not been added, and no completeness
assertion is made. The same formula will identify the restriction of a smooth
cap metric in polar coordinates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Clay Mathematics
  Monographs 3 (2007), Definition 12.1.
* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7,
  Proposition 42 and Corollary 43 (warped-product curvature).
-/

public noncomputable section

open Bundle Set Real TopologicalSpace
open TauCeti.Manifold.Cone (radiusDomain coe_radiusDomain_pos mem_radiusDomain)
open TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace Topology

namespace TauCeti.IsStandardCapProfile

variable {f : ℝ → ℝ} (hf : TauCeti.IsStandardCapProfile f)
  (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]

/-- The standard cap metric `dr² + f(r)² g_(Sⁿ)` away from the tip, with the
radial coordinate first. The sphere is the unit sphere in `V`. -/
def puncturedMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod (𝓡 n)) ∞ (ℝ × EuclideanSpace ℝ (Fin n))
      (fun p : radiusDomain × Metric.sphere (0 : V) 1 ↦
        TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :=
  (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
    radiusDomain).warpedProdTangentSpace (fun r ↦ f r)
      (hf.contDiff.contMDiff.comp contMDiff_subtypeVal)
      (fun r ↦ (hf.apply_pos (coe_radiusDomain_pos r)).ne')
      ((sphereRoundMetric (E := V)).ofLE (m := ∞) le_top)

variable {V}

/-- The punctured metric is the warped product of the radial half-line with the round sphere,
with warping function `f`. -/
theorem puncturedMetric_def :
    hf.puncturedMetric (n := n) V =
      (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
        radiusDomain).warpedProdTangentSpace (fun r ↦ f r)
        (hf.contDiff.contMDiff.comp contMDiff_subtypeVal)
        (fun r ↦ (hf.apply_pos (coe_radiusDomain_pos r)).ne')
        ((sphereRoundMetric (E := V)).ofLE (m := ∞) le_top) :=
  (rfl)

/-- The punctured metric is the orthogonal sum of the radial metric and the
round sphere metric multiplied by `f(r)²`. -/
@[simp]
theorem puncturedMetric_inner
    (p : radiusDomain × Metric.sphere (0 : V) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    (hf.puncturedMetric (n := n) V).inner p v w =
      (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
        radiusDomain).inner p.1 (tangentSpaceProdEquiv p v).1
          (tangentSpaceProdEquiv p w).1 +
      f p.1 ^ 2 * ((sphereRoundMetric (E := V)).ofLE (m := ∞) le_top).inner p.2
        (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [puncturedMetric, ContMDiffRiemannianMetric.warpedProdTangentSpace_inner]

/-- Scalar curvature of the punctured standard cap, using ordinary radial derivatives.
For a two-dimensional sphere fibre the two terms are
`2(1-f'²)/f² - 4f''/f`. -/
theorem scalarCurvature_puncturedMetric
    (p : radiusDomain × Metric.sphere (0 : V) 1) :
    (hf.puncturedMetric (n := n) V).scalarCurvature p =
      (n : ℝ) * (n - 1) * (1 - deriv f p.1 ^ 2) / f p.1 ^ 2 -
        2 * n * deriv (deriv f) p.1 / f p.1 := by
  rw [puncturedMetric]
  exact scalarCurvature_warpedProdTangentSpace_real_sphere radiusDomain
    (hf.contDiff.contMDiff.comp contMDiff_subtypeVal)
    (fun r ↦ (hf.apply_pos (coe_radiusDomain_pos r)).ne') p

/-- The tangential term is a lower bound for the scalar curvature of the punctured cap. -/
theorem tangentialTerm_le_scalarCurvature_puncturedMetric
    (p : radiusDomain × Metric.sphere (0 : V) 1) :
    (n : ℝ) * (n - 1) * (1 - deriv f p.1 ^ 2) / f p.1 ^ 2 ≤
      (hf.puncturedMetric (n := n) V).scalarCurvature p := by
  rw [hf.scalarCurvature_puncturedMetric (n := n)]
  have h₂ := hf.deriv_deriv_nonpos (coe_radiusDomain_pos p.1).le
  have hpos := hf.apply_pos (coe_radiusDomain_pos p.1)
  have hradial : 2 * (n : ℝ) * deriv (deriv f) p.1 / f p.1 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₂) hpos.le
  linarith

/-- The punctured standard cap has nonnegative scalar curvature in every sphere dimension. -/
theorem scalarCurvature_puncturedMetric_nonneg
    (p : radiusDomain × Metric.sphere (0 : V) 1) :
    0 ≤ (hf.puncturedMetric (n := n) V).scalarCurvature p := by
  refine le_trans ?_ (hf.tangentialTerm_le_scalarCurvature_puncturedMetric p)
  have h₀ := hf.deriv_nonneg (coe_radiusDomain_pos p.1).le
  have h₁ := hf.deriv_le_one (coe_radiusDomain_pos p.1).le
  have hderiv : 0 ≤ 1 - deriv f p.1 ^ 2 := by nlinarith
  cases n with
  | zero => simp
  | succ n =>
    have hn : (0 : ℝ) ≤ (n + 1 : ℕ) - 1 := by simp
    positivity

/-- The punctured standard cap has positive scalar curvature when the sphere has dimension
at least two. -/
theorem scalarCurvature_puncturedMetric_pos
    (hn : 2 ≤ n) (p : radiusDomain × Metric.sphere (0 : V) 1) :
    0 < (hf.puncturedMetric (n := n) V).scalarCurvature p := by
  have hr := coe_radiusDomain_pos p.1
  have h₀ := hf.deriv_nonneg hr.le
  have h₁ := hf.deriv_lt_one hr
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < 1 - deriv f p.1 ^ 2 :=
    sub_pos.mpr (by simpa only [one_pow] using (sq_lt_sq₀ h₀ zero_le_one).mpr h₁)
  have hterm : 0 < (n : ℝ) * (n - 1) * (1 - deriv f p.1 ^ 2) / f p.1 ^ 2 :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) ht) (pow_pos (hf.apply_pos hr) _)
  exact hterm.trans_le (hf.tangentialTerm_le_scalarCurvature_puncturedMetric p)

/-- On a sufficiently far cylindrical end, scalar curvature is `n(n-1)/2`.
In particular it is one for the punctured three-dimensional cap. -/
theorem exists_scalarCurvature_puncturedMetric_eq_cylinder :
    ∃ R > 0, ∀ p : radiusDomain × Metric.sphere (0 : V) 1,
      R ≤ (p.1 : ℝ) →
      (hf.puncturedMetric (n := n) V).scalarCurvature p = (n : ℝ) * (n - 1) / 2 := by
  obtain ⟨R, hR⟩ := hf.exists_eq_sqrt_two
  refine ⟨max R 0 + 1, by positivity, fun p hp ↦ ?_⟩
  have hr : R < (p.1 : ℝ) := by linarith [le_max_left R 0]
  have heq : f =ᶠ[𝓝 (p.1 : ℝ)] fun _ ↦ √2 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using hR s hs.le
  have hd : deriv f =ᶠ[𝓝 (p.1 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [heq.deriv] with s hs
    simpa only [deriv_const] using hs
  rw [hf.scalarCurvature_puncturedMetric, heq.eq_of_nhds, hd.eq_of_nhds,
    hd.deriv_eq, deriv_const, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Near its missing tip, the punctured metric has scalar curvature `n(n+1)/4`,
the scalar curvature of a round sphere of sectional curvature `1/4`. -/
theorem exists_scalarCurvature_puncturedMetric_eq_round :
    ∃ r₀ > 0, ∀ p : radiusDomain × Metric.sphere (0 : V) 1,
      (p.1 : ℝ) < r₀ →
      (hf.puncturedMetric (n := n) V).scalarCurvature p = (n : ℝ) * (n + 1) / 4 := by
  obtain ⟨r₀, hr₀, h⟩ :=
    hf.exists_eq_two_mul_sin_and_deriv_eq_cos_and_deriv_deriv_eq_neg_sin_div_two
  refine ⟨r₀, hr₀, fun p hp ↦ ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := h p.1 ⟨(coe_radiusDomain_pos p.1).le, hp⟩
  have hsin : sin ((p.1 : ℝ) / 2) ≠ 0 := by
    have := hf.apply_pos (coe_radiusDomain_pos p.1)
    rw [h₀] at this
    exact ne_of_gt (by linarith)
  have htrig : 1 - cos ((p.1 : ℝ) / 2) ^ 2 = sin ((p.1 : ℝ) / 2) ^ 2 := by
    nlinarith [sin_sq_add_cos_sq ((p.1 : ℝ) / 2)]
  rw [hf.scalarCurvature_puncturedMetric, h₀, h₁, h₂, htrig]
  field_simp
  ring

end TauCeti.IsStandardCapProfile
