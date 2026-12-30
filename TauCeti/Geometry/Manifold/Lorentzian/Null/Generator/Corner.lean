/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.Depth
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Generator.Basic
import TauCeti.Geometry.Manifold.Corners.Flow
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Velocity
import TauCeti.Geometry.Manifold.VectorField.Immersion

/-!
# Null generators at the boundary and corners of a null hypersurface

Let `F : N → M` be a `C²` null hypersurface of a `C¹` nondegenerate metric, of any signature, with a
`C¹` null normal `L`, and let `X` be the field on `N` with `dF X = L`. The null generators are the
images in `M` of the integral curves of `X`. Through an interior point of `N` there is always one
(`IsNormalOn.exists_isGeodesicOn_comp`). At a boundary point of `N` the integral curve may leave `N`
at once, as for the null half-plane `{t = x, t ≥ 0}` with `L = ∂_t + ∂_x`.

This file treats hypersurfaces with corners, over a model with corners on `ℝ^ι` whose range is cut
out by the nonnegativity of the coordinates of a set `S`, whose null normal is tangent to every
boundary face: `L y` is the image under `dF` of a vector tangent to all the faces of `N` through
`y`, that is, of a vector whose `i`-th coordinate in the preferred chart at `y` vanishes for each
`i ∈ S` at which that of `y` does. Then the null generators through boundary points and corners
exist in both directions, they form a `C¹` local flow, and this flow preserves every face. So a
generator which meets a face of `N` stays in it, and one through a corner stays in the corner
stratum.

The same holds for the generators of the levels of an optical function `u` on a manifold with
corners, when `-grad u` is tangent to the faces of the manifold.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsNormalOn.exists_contMDiffOn_localFlow_of_range_eq`: the local flow of null generators near an
  arbitrary point of the hypersurface.
* `IsNormalOn.exists_isGeodesicOn_comp_of_range_eq`: the null geodesic in the hypersurface through
  an arbitrary point, which stays in the depth stratum of the point.
* `IsOpticalFunctionOn.exists_contMDiffOn_localFlow_of_range_eq`: the local flow of `-grad u` for an
  optical function `u`, by null geodesics in the levels of `u`.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, Proposition 3.1, p. 5.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), Theorem 6.7,
  p. 164.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {ι : Type*} [Fintype ι] {S : Set ι} {k : ℕ∞ω}

namespace IsNormalOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ ι) H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : N → M} {L : (y : N) → TangentSpace I (F y)} {U : Set N} {y : N}

/-- The flow of the field `X` on `N` with `dF X = L`, from which the null generators are obtained:
`X` exists because `L` is tangent to `N`, it is `C¹` because `F` is an immersion, and it is tangent
to the faces. -/
private theorem exists_vectorField_localFlow [IsManifold J 2 N]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (hF : g.IsNullHypersurface J F) (hU : IsOpen U)
    (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hLS : ∀ y ∈ U, ∃ w : TangentSpace J y,
      (∀ i ∈ S, J (chartAt H' y y) i = 0 → WithLp.ofLp (p := 2) w i = 0) ∧
        mfderiv J I F y w = L y) (hy : y ∈ U) :
    ∃ X : (z : N) → TangentSpace J z, (∀ z ∈ U, mfderiv J I F z (X z) = L z) ∧
      ∃ V ∈ 𝓝 y, ∃ ε > 0, ∃ Φ : N → ℝ → N,
        ContMDiffOn (J.prod 𝓘(ℝ)) J 1 (fun p : N × ℝ ↦ Φ p.1 p.2) (V ×ˢ Ioo (-ε) ε) ∧
        ∀ z ∈ V, Φ z 0 = z ∧ IsMIntegralCurveOn (Φ z) X (Ioo (-ε) ε) ∧
          ∀ t ∈ Ioo (-ε) ε, Φ z t ∈ U ∩ (chartAt H' y).source ∧
            (∀ u, Φ z (t + u) = Φ (Φ z t) u) ∧
            (∀ i ∈ S, J (chartAt H' y (Φ z t)) i = 0 ↔ J (chartAt H' y z) i = 0) ∧
            J.depth (Φ z t) = J.depth z := by
  have : IsManifold J 1 N := .of_le (n := 2) one_le_two
  have : IsManifold J ((0 : ℕ) + 2) N := by simpa
  choose! X hXS hX using hLS
  have hX1 := hF.isImmersion.contMDiffOn_vectorField_of_mfderiv_eq one_ne_zero hU hF2
    one_add_one_eq_two.le hL1 hX
  obtain ⟨V, hV, ε, hε, Φ, hΦ, h⟩ :=
    TauCeti.exists_contMDiffOn_localFlow_of_range_eq (n := 0) hJ
      (by simpa using hX1) (hU.mem_nhds hy) hXS
  exact ⟨X, hX, V, hV, ε, hε, Φ, by simpa using hΦ, h⟩

/-- **The local flow of null generators at boundary points and corners.** Let `L` be a `C¹` null
normal, on an open set `U`, of a `C²` null hypersurface `F : N → M` of a `C¹` nondegenerate metric,
where `N` is modelled on the region `{z | ∀ i ∈ S, 0 ≤ z i}`. Suppose that `L` is tangent on `U` to
every boundary face: `L y = dF w` for a vector `w` whose `i`-th coordinate in the chart at `y`
vanishes for each `i ∈ S` at which that of `y` does. Then every point `y ∈ U` has a neighbourhood
with a `C¹` local flow `Φ z t`, for `|t| < ε`, of curves in `U` whose images under `F` are null
generators: they have velocity `L` and are pregeodesics of the Levi-Civita connection. The flow
preserves every boundary face of the chart at `y`, and the depth. -/
theorem exists_contMDiffOn_localFlow_of_range_eq [IsManifold J 2 N]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (hL : g.IsNormalOn J F L U)
    (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hU : IsOpen U) (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hLS : ∀ y ∈ U, ∃ w : TangentSpace J y,
      (∀ i ∈ S, J (chartAt H' y y) i = 0 → WithLp.ofLp (p := 2) w i = 0) ∧
        mfderiv J I F y w = L y) (hy : y ∈ U) :
    ∃ V ∈ 𝓝 y, ∃ ε > 0, ∃ Φ : N → ℝ → N,
      ContMDiffOn (J.prod 𝓘(ℝ)) J 1 (fun p : N × ℝ ↦ Φ p.1 p.2) (V ×ˢ Ioo (-ε) ε) ∧
      ∀ z ∈ V, Φ z 0 = z ∧ cov.IsPregeodesicOn (F ∘ Φ z) (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, Φ z t ∈ U ∩ (chartAt H' y).source ∧
          curveVelocity I (F ∘ Φ z) t = L (Φ z t) ∧ (∀ u, Φ z (t + u) = Φ (Φ z t) u) ∧
          (∀ i ∈ S, J (chartAt H' y (Φ z t)) i = 0 ↔ J (chartAt H' y z) i = 0) ∧
          J.depth (Φ z t) = J.depth z := by
  obtain ⟨X, hX, V, hV, ε, hε, Φ, hΦ, h⟩ :=
    exists_vectorField_localFlow hJ hF hU hF2 hL1 hLS hy
  refine ⟨V, hV, ε, hε, Φ, hΦ, fun z hz ↦ ?_⟩
  obtain ⟨h0, hcurve, hmem⟩ := h z hz
  refine ⟨h0, hL.isPregeodesicOn_comp hF hcov hk hU hF2 hL1 hX hcurve isOpen_Ioo.uniqueDiffOn
    fun t ht ↦ (hmem t ht).1.1, fun t ht ↦ ⟨(hmem t ht).1, ?_, (hmem t ht).2⟩⟩
  rw [← curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
    curveVelocityWithin_comp_of_isMIntegralCurveOn hcurve (isOpen_Ioo.uniqueDiffOn t ht) ht
      (hF.isImmersion.contMDiff.mdifferentiable one_ne_zero _), hX _ (hmem t ht).1.1]

/-- **Null geodesics through boundary points and corners.** Let `L` be a `C¹` null normal, on an
open set `U`, of a `C²` null hypersurface `F : N → M` of a `C¹` nondegenerate metric, where `N` is
modelled on the region `{z | ∀ i ∈ S, 0 ≤ z i}`, and suppose that `L` is tangent on `U` to every
boundary face, as in `exists_contMDiffOn_localFlow_of_range_eq`. Through every point `y ∈ U` there
is a curve `τ` in `U`, defined on an open interval around `0`, whose image `F ∘ τ` is a geodesic of
the Levi-Civita connection with initial velocity `L y`, and whose velocity is everywhere null, being
a positive multiple of `L`. The curve stays in the depth stratum of `y`. -/
theorem exists_isGeodesicOn_comp_of_range_eq [IsManifold J 2 N]
    (hJ : range J = {z | ∀ i ∈ S, 0 ≤ z i}) (hL : g.IsNormalOn J F L U)
    (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hU : IsOpen U) (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hLS : ∀ y ∈ U, ∃ w : TangentSpace J y,
      (∀ i ∈ S, J (chartAt H' y y) i = 0 → WithLp.ofLp (p := 2) w i = 0) ∧
        mfderiv J I F y w = L y) (hy : y ∈ U) :
    ∃ (τ : ℝ → N) (u : Set ℝ), IsOpen u ∧ u.OrdConnected ∧ 0 ∈ u ∧ τ 0 = y ∧ MapsTo τ u U ∧
      ContinuousOn τ u ∧ cov.IsGeodesicOn (F ∘ τ) u ∧
      curveVelocityLift I (F ∘ τ) 0 = TotalSpace.mk' E (F y) (L y) ∧
      ∀ t ∈ u, J.depth (τ t) = J.depth y ∧
        (g (F (τ t))).toBilinForm.IsNull (curveVelocity I (F ∘ τ) t) ∧
        ∃ c : ℝ, 0 < c ∧ curveVelocity I (F ∘ τ) t = c • L (τ t) := by
  obtain ⟨X, hX, V, hV, ε, hε, Φ, -, h⟩ :=
    exists_vectorField_localFlow hJ hF hU hF2 hL1 hLS hy
  obtain ⟨h0, hcurve, hmem⟩ := h y (mem_of_mem_nhds hV)
  obtain ⟨φ, u, hu, hu', h0u, hφ0, himage, hφ, hgeo, hvel, hnull⟩ :=
    hL.exists_isGeodesicOn_comp_of_isMIntegralCurveOn hF hcov hk hU hF2 hL1 hX hcurve
      isOpen_Ioo ordConnected_Ioo (fun t ht ↦ (hmem t ht).1.1) ⟨neg_lt_zero.2 hε, hε⟩
  have hφu : MapsTo φ u (Ioo (-ε) ε) := himage ▸ mapsTo_image φ u
  rw [h0] at hvel
  exact ⟨Φ y ∘ φ, u, hu, hu', h0u, (congrArg (Φ y) hφ0).trans h0,
    fun t ht ↦ (hmem _ (hφu ht)).1.1,
    ContinuousOn.comp (fun t ht ↦ (hcurve t ht).continuousWithinAt) hφ hφu, hgeo, hvel,
    fun t ht ↦ ⟨(hmem _ (hφu ht)).2.2.2, hnull t ht⟩⟩

end IsNormalOn

/-- **Null generators of an optical function at boundary points and corners.** Let `u` be an optical
function of class `C²` on an open set `U` of a manifold with corners, for a `C¹` nondegenerate
metric, and suppose that `-grad u` is tangent on `U` to every boundary face: its `i`-th coordinate
in the preferred chart at `x` vanishes for each `i ∈ S` at which that of `x` does. Then every point
`a ∈ U` has a neighbourhood with a `C¹` local flow `Φ x t`, for `|t| < ε`, of integral curves of
`-grad u` in `U`. They are geodesics of the Levi-Civita connection in the levels of `u`, and the
flow preserves every boundary face of the chart at `a`, and the depth. -/
theorem IsOpticalFunctionOn.exists_contMDiffOn_localFlow_of_range_eq {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ ι) H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    {cov : CovariantDerivative I (EuclideanSpace ℝ ι) (fun x : M ↦ TangentSpace I x)}
    {u : M → ℝ} {U : Set M} {a : M} (hI : range I = {z | ∀ i ∈ S, 0 ≤ z i})
    (hu : g.IsOpticalFunctionOn u U) (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u U)
    (huS : ∀ x ∈ U, ∀ i ∈ S, I (chartAt H x x) i = 0 →
      WithLp.ofLp (p := 2) (-g.gradient u x) i = 0) (ha : a ∈ U) :
    ∃ V ∈ 𝓝 a, ∃ ε > 0, ∃ Φ : M → ℝ → M,
      ContMDiffOn (I.prod 𝓘(ℝ)) I 1 (fun p : M × ℝ ↦ Φ p.1 p.2) (V ×ˢ Ioo (-ε) ε) ∧
      ∀ x ∈ V, Φ x 0 = x ∧ IsMIntegralCurveOn (Φ x) (fun x ↦ -g.gradient u x) (Ioo (-ε) ε) ∧
        cov.IsGeodesicOn (Φ x) (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, Φ x t ∈ U ∩ (chartAt H a).source ∧ u (Φ x t) = u x ∧
          (∀ r, Φ x (t + r) = Φ (Φ x t) r) ∧
          (∀ i ∈ S, I (chartAt H a (Φ x t)) i = 0 ↔ I (chartAt H a x) i = 0) ∧
          I.depth (Φ x t) = I.depth x := by
  have : IsManifold I ((0 : ℕ) + 2) M := .of_le (n := ∞) (by simp)
  obtain ⟨V, hV, ε, hε, Φ, hΦ, h⟩ := TauCeti.exists_contMDiffOn_localFlow_of_range_eq (n := 0) hI
    (X := fun x ↦ -g.gradient u x)
    (fun x hx ↦ by simpa using (hu.contMDiffAt_neg_gradient hk hu2 hx).contMDiffWithinAt)
    (hu.isOpen.mem_nhds ha) huS
  refine ⟨V, hV, ε, hε, Φ, by simpa using hΦ, fun x hx ↦ ?_⟩
  obtain ⟨h0, hcurve, hmem⟩ := h x hx
  have hmaps : MapsTo (Φ x) (Ioo (-ε) ε) U := fun t ht ↦ (hmem t ht).1.1
  refine ⟨h0, hcurve, hu.isGeodesicOn_of_isMIntegralCurveOn hcov hk hu2 hcurve
    isOpen_Ioo.uniqueDiffOn hmaps, fun t ht ↦ ⟨(hmem t ht).1, ?_, (hmem t ht).2⟩⟩
  simpa only [h0] using hu.eq_of_isMIntegralCurveOn hcurve isPreconnected_Ioo hmaps ht
    (⟨neg_lt_zero.2 hε, hε⟩ : (0 : ℝ) ∈ Ioo (-ε) ε)

end TauCeti.Manifold.ContMDiffNondegenerateMetric
