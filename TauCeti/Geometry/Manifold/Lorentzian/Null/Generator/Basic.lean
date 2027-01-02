/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Null.OpticalFunction
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pregeodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.IntegralCurve.Velocity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Topology.VectorBundle.Smul

/-!
# Null generators of null hypersurfaces

Let `g` be a `C¹` nondegenerate metric of any signature with Levi-Civita connection `∇`, let
`F : S → M` be a `C²` null hypersurface and let `L` be a `C¹` null normal of `F` on an open set
`U` of `S`. The null normal is tangent to `F`, so there is a unique field `X` on `U` with
`dF X = L` (`IsNormalOn.exists_mfderiv_eq`), and it is `C¹`
(`Manifold.IsImmersion.contMDiffOn_vectorField_of_mfderiv_eq`). Then

`∇_L L = κ L`

for a continuous function `κ` on `U`: by metric compatibility and the torsion identity `∇_L L` is
orthogonal to the tangent image of `F`, and the normal line is spanned by `L`. Here `∇_L L` is the
covariant derivative of `L` along `F` in the direction `X` (`CovariantDerivative.alongMap`).

The integral curves of `X`, mapped to `M`, are the *null generators*. They stay in the
hypersurface, their velocity is `L`, and they are null pregeodesics: a change of parameter makes
them null geodesics. So through every interior point `y` of `U` there is a null geodesic with
initial velocity `L y` that stays in `F(U)` and whose velocity is a positive multiple of `L`.

For an optical function `u` of class `C²` and `L = -grad u` one has `κ = 0`, since
`∇_{grad u} (grad u) = ½ grad (g⁻¹(du, du))`. The integral curves of `-grad u` are then themselves
null geodesics, and `u` is constant along each of them.

The hypersurface `S` may have boundary and corners; only the existence of integral curves is
restricted to interior points here. At boundary points and corners they exist when the null normal
is tangent to the faces, see `TauCeti.Geometry.Manifold.Lorentzian.Null.Generator.Corner`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsNormalOn.exists_continuousOn_alongMap_eq_smul`: `∇_L L = κ L`.
* `IsNormalOn.isPregeodesicOn_comp`: null generators are pregeodesics.
* `IsNormalOn.exists_isGeodesicOn_comp_of_isMIntegralCurveOn`: null generators are null geodesics
  after a change of parameter.
* `IsNormalOn.exists_isGeodesicOn_comp`: the null geodesic in the hypersurface through an interior
  point.
* `IsOpticalFunctionOn.cov_neg_gradient_eq_zero` and
  `IsOpticalFunctionOn.alongMap_neg_gradient_eq_zero`: `∇_L L = 0` for `L = -grad u`, on `M` and
  along the levels of `u`.
* `IsOpticalFunctionOn.isGeodesicOn_of_isMIntegralCurveOn` and
  `IsOpticalFunctionOn.eq_of_isMIntegralCurveOn`: the integral curves of `-grad u` are geodesics in
  the levels of `u`.
* `IsOpticalFunctionOn.isPregeodesicOn_of_isMIntegralCurveOn_smul` and
  `IsOpticalFunctionOn.eq_of_isMIntegralCurveOn_smul`: the integral curves of `-f grad u`, `f ≠ 0`,
  are pregeodesics in the levels of `u`.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, Proposition 3.1, p. 5.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), Theorem 6.7,
  p. 164.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

namespace IsNormalOn

variable {F : S → M} {L : (y : S) → TangentSpace I (F y)} {U : Set S}
  {X : Π y : S, TangentSpace J y}

/-! ### The acceleration of a null normal -/

/-- **A null normal is parallel along itself up to scale.** Let `L` be a `C¹` null normal, on an
open set `U`, of a `C²` null hypersurface `F` of a `C¹` nondegenerate metric, and let `dF X = L`.
Then `∇_L L = κ L` on `U` for a continuous function `κ`, where `∇` is the Levi-Civita connection. -/
theorem exists_continuousOn_alongMap_eq_smul [IsManifold J 2 S] (hL : g.IsNormalOn J F L U)
    (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hU : IsOpen U) (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hX : ∀ y ∈ U, mfderiv J I F y (X y) = L y) :
    ∃ κ : S → ℝ, ContinuousOn κ U ∧ ∀ y ∈ U, cov.alongMap J F L y (X y) = κ y • L y := by
  have hX1 := hF.isImmersion.contMDiffOn_vectorField_of_mfderiv_eq one_ne_zero hU hF2
    one_add_one_eq_two.le hL1 hX
  have hinj (y : S) := hF.isImmersion.mfderiv_injective one_ne_zero y
  -- `∇_L L` is orthogonal to the tangent image, so it is a multiple of `L`.
  have hex (y : S) (hy : y ∈ U) : ∃ c : ℝ, c • L y = cov.alongMap J F L y (X y) := by
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have := hF.isImmersion.completeSpace y
    refine Submodule.mem_span_singleton.mp ?_
    rw [← hL.orthogonal_eq_span (hinj y) hF.finrank_add_one hy,
      LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨w, rfl⟩
    have hUy := hU.mem_nhds hy
    have h := hcov.apply_alongMap_mfderiv_eq_zero (zero_lt_one.trans_le hk).ne'
      (hF2.contMDiffAt hUy) ((hX1.contMDiffAt hUy).mdifferentiableAt one_ne_zero)
      (Filter.eventually_of_mem hUy fun z hz v ↦ by rw [hX z hz]; exact hL.apply_mfderiv z hz v) w
    rw [cov.alongMap_congr F _ (Filter.eventually_of_mem hUy hX)] at h
    rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]
    exact h
  choose! κ hκ using hex
  refine ⟨κ, fun y hy ↦ ContinuousAt.continuousWithinAt ?_, fun y hy ↦ (hκ y hy).symm⟩
  -- `∇_L L` is continuous, and `L` is continuous and nonzero, so the factor is continuous.
  have hUy := hU.mem_nhds hy
  have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
    rw [zero_add]
    infer_instance
  have hA : ContinuousAt (fun z ↦ TotalSpace.mk' E (E := TangentSpace I) (F z)
      (cov.alongMap J F L z (X z))) y :=
    (cov.contMDiffAt_alongMap_apply_of_contMDiffCovariantDerivativeOn (n := 0)
      ((trivializationAt E (TangentSpace I) (F y)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (F y))) subset_rfl
      ⟨fun hY ↦ hcov.contMDiffOn (by simp) (by simpa using hk)
        (trivializationAt E (TangentSpace I) (F y)).open_baseSet hY⟩
      ((hF2.contMDiffAt hUy).of_le (by norm_num)) (by simpa using hL1.contMDiffAt hUy)
      ((hX1.contMDiffAt hUy).of_le zero_le_one)).continuousAt
  exact VectorBundle.continuousAt_of_eventually_eq_smul (𝕜 := ℝ)
    (hL1.contMDiffAt hUy).continuousAt hA
    (Filter.eventually_of_mem hUy fun z hz ↦ congrArg (TotalSpace.mk' E (F z)) (hκ z hz).symm)
    (hL.ne_zero y hy)

/-! ### Null generators -/

variable {σ : ℝ → S} {s : Set ℝ}

/-- **Null generators are pregeodesics.** Let `L` be a `C¹` null normal, on an open set `U`, of a
`C²` null hypersurface `F` of a `C¹` nondegenerate metric, and let `dF X = L`. The image in `M` of
an integral curve of `X` in `U` is a pregeodesic of the Levi-Civita connection. It lies in the
hypersurface, and its velocity is the null vector `L`, see
`TauCeti.Manifold.curveVelocityWithin_comp_of_isMIntegralCurveOn` and `isNull`. The parameter set of
the integral curve has unique derivatives, as an interval with nonempty interior does. -/
theorem isPregeodesicOn_comp [IsManifold J 2 S] (hL : g.IsNormalOn J F L U)
    (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hU : IsOpen U) (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hX : ∀ y ∈ U, mfderiv J I F y (X y) = L y) (hσ : IsMIntegralCurveOn σ X s)
    (hs : UniqueDiffOn ℝ s) (hσU : MapsTo σ s U) : cov.IsPregeodesicOn (F ∘ σ) s := by
  have : IsManifold J 1 S := .of_le (n := 2) one_le_two
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  obtain ⟨κ, hκ, hacc⟩ := hL.exists_continuousOn_alongMap_eq_smul hF hcov hk hU hF2 hL1 hX
  have hX1 := hF.isImmersion.contMDiffOn_vectorField_of_mfderiv_eq one_ne_zero hU hF2
    one_add_one_eq_two.le hL1 hX
  exact isPregeodesicOn_comp_of_isMIntegralCurveOn hσ hs
    (fun t ht ↦ (hX1.contMDiffAt (hU.mem_nhds (hσU ht))).continuousAt)
    (fun t ht ↦ hL1.contMDiffAt (hU.mem_nhds (hσU ht))) (fun t ht ↦ hX _ (hσU ht))
    (fun t ht ↦ hL.ne_zero _ (hσU ht))
    (hκ.comp (fun t ht ↦ (hσ t ht).continuousWithinAt) hσU) fun t ht ↦ hacc _ (hσU ht)

/-- **Null generators are null geodesics up to a change of parameter.** Let `L` be a `C¹` null
normal, on an open set `U`, of a `C²` null hypersurface `F` of a `C¹` nondegenerate metric, and let
`dF X = L`. Let `σ` be an integral curve of `X` in `U` on an open interval `s`, and `t₀ ∈ s`; the
point `σ t₀` may lie on the boundary of the hypersurface. There is a change of parameter `φ`, from
an open interval around `0` onto `s`, with `φ 0 = t₀`, for which `F ∘ σ ∘ φ` is a geodesic of the
Levi-Civita connection with initial velocity `L (σ t₀)`, and whose velocity is everywhere null,
being a positive multiple of `L`. -/
theorem exists_isGeodesicOn_comp_of_isMIntegralCurveOn [IsManifold J 2 S]
    (hL : g.IsNormalOn J F L U) (hF : g.IsNullHypersurface J F)
    (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hU : IsOpen U) (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    (hX : ∀ y ∈ U, mfderiv J I F y (X y) = L y) (hσ : IsMIntegralCurveOn σ X s) (hs : IsOpen s)
    (hs' : s.OrdConnected) (hσU : MapsTo σ s U) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∃ (φ : ℝ → ℝ) (u : Set ℝ), IsOpen u ∧ u.OrdConnected ∧ 0 ∈ u ∧ φ 0 = t₀ ∧ φ '' u = s ∧
      ContinuousOn φ u ∧ cov.IsGeodesicOn (F ∘ σ ∘ φ) u ∧
      curveVelocityLift I (F ∘ σ ∘ φ) 0 = TotalSpace.mk' E (F (σ t₀)) (L (σ t₀)) ∧
      ∀ t ∈ u, (g (F (σ (φ t)))).toBilinForm.IsNull (curveVelocity I (F ∘ σ ∘ φ) t) ∧
        ∃ c : ℝ, 0 < c ∧ curveVelocity I (F ∘ σ ∘ φ) t = c • L (σ (φ t)) := by
  obtain ⟨φ, u, hu, hu', h0u, hφ0, hφ1, -, himage, hφ, hpos, hgeo⟩ :=
    (hL.isPregeodesicOn_comp hF hcov hk hU hF2 hL1 hX hσ hs.uniqueDiffOn
      hσU).exists_isGeodesicOn_comp_of_mem hs hs' ht₀
  have hmaps : MapsTo φ u s := himage ▸ mapsTo_image φ u
  have hvel (t : ℝ) (ht : t ∈ u) :
      curveVelocity I (F ∘ σ ∘ φ) t = deriv φ t • L (σ (φ t)) := by
    have hφd := ((hφ.differentiableOn two_ne_zero).differentiableAt (hu.mem_nhds ht)).hasDerivAt
    have hFd := hF.isImmersion.contMDiff.mdifferentiable one_ne_zero (σ (φ t))
    rw [← curveVelocityWithin_of_mem_nhds (hu.mem_nhds ht), ← hX _ (hσU (hmaps ht)),
      ← curveVelocityWithin_comp_of_isMIntegralCurveOn hσ
        (hs.uniqueDiffOn _ (hmaps ht)) (hmaps ht) hFd]
    exact curveVelocityWithin_comp (γ := F ∘ σ) hφd.hasDerivWithinAt hmaps
      (hFd.comp_mdifferentiableWithinAt _ (hσ _ (hmaps ht)).mdifferentiableWithinAt)
      (hu.uniqueDiffOn t ht)
  refine ⟨φ, u, hu, hu', h0u, hφ0, himage, hφ.continuousOn, hgeo, ?_,
    fun t ht ↦ ⟨?_, deriv φ t, hpos t ht, hvel t ht⟩⟩
  · rw [curveVelocityLift_apply, hvel 0 h0u, hφ1, one_smul, comp_apply, comp_apply, hφ0]
  · rw [hvel t ht]
    exact (LinearMap.BilinForm.isNull_smul_iff (hpos t ht).ne').mpr (hL.isNull hF (hσU (hmaps ht)))

/-- **Null geodesics in a null hypersurface.** Let `L` be a `C¹` null normal, on an open set `U`,
of a `C²` null hypersurface `F` of a `C¹` nondegenerate metric. Through every interior point `y` of
the hypersurface in `U` there is a curve `τ` in `U` whose image `F ∘ τ` is a geodesic of the
Levi-Civita connection with initial velocity `L y`, and whose velocity is everywhere null, being a
positive multiple of `L`. -/
theorem exists_isGeodesicOn_comp [IsManifold J 2 S] (hL : g.IsNormalOn J F L U)
    (hF : g.IsNullHypersurface J F) (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hU : IsOpen U) (hF2 : ContMDiffOn J I 2 F U)
    (hL1 : ContMDiffOn J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) U)
    {y : S} (hy : y ∈ U) (hyJ : J.IsInteriorPoint y) :
    ∃ (τ : ℝ → S) (u : Set ℝ), IsOpen u ∧ u.OrdConnected ∧ 0 ∈ u ∧ τ 0 = y ∧ MapsTo τ u U ∧
      ContinuousOn τ u ∧ cov.IsGeodesicOn (F ∘ τ) u ∧
      curveVelocityLift I (F ∘ τ) 0 = TotalSpace.mk' E (F y) (L y) ∧
      ∀ t ∈ u, (g (F (τ t))).toBilinForm.IsNull (curveVelocity I (F ∘ τ) t) ∧
        ∃ c : ℝ, 0 < c ∧ curveVelocity I (F ∘ τ) t = c • L (τ t) := by
  have : IsManifold J 1 S := .of_le (n := 2) one_le_two
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have := hF.isImmersion.completeSpace y
  obtain ⟨X, hX⟩ := hL.exists_mfderiv_eq hF
  have hX1 := hF.isImmersion.contMDiffOn_vectorField_of_mfderiv_eq one_ne_zero hU hF2
    one_add_one_eq_two.le hL1 hX
  -- An integral curve `σ` of `X` through `y`, on an interval mapped into `U`.
  obtain ⟨σ, rfl, hσ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt 0 (hX1.contMDiffAt (hU.mem_nhds hy)) hyJ
  obtain ⟨ε, hε, hσε, hσU⟩ : ∃ ε > 0, IsMIntegralCurveOn σ X (Metric.ball 0 ε) ∧
      MapsTo σ (Metric.ball 0 ε) U := by
    obtain ⟨ε₁, hε₁, h₁⟩ := isMIntegralCurveAt_iff'.mp hσ
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.mem_nhds_iff.mp
      (hσ.continuousAt.preimage_mem_nhds (hU.mem_nhds hy))
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, h₁.mono (Metric.ball_subset_ball (min_le_left _ _)),
      fun t ht ↦ h₂ (Metric.ball_subset_ball (min_le_right _ _) ht)⟩
  -- Reparametrize it to a geodesic.
  obtain ⟨φ, u, hu, hu', h0u, hφ0, himage, hφ, hgeo, hvel, hnull⟩ :=
    hL.exists_isGeodesicOn_comp_of_isMIntegralCurveOn hF hcov hk hU hF2 hL1 hX hσε
      Metric.isOpen_ball (convex_ball 0 ε).ordConnected hσU (Metric.mem_ball_self hε)
  have hφu : MapsTo φ u (Metric.ball 0 ε) := himage ▸ mapsTo_image φ u
  exact ⟨σ ∘ φ, u, hu, hu', h0u, congrArg σ hφ0, hσU.comp hφu,
    ContinuousOn.comp (fun t ht ↦ (hσε t ht).continuousWithinAt) hφ hφu, hgeo, hvel, hnull⟩

end IsNormalOn

/-! ### Optical functions -/

namespace IsOpticalFunctionOn

variable {u : M → ℝ} {U : Set M}

/-- **The null normal of an optical function is geodesic.** For an optical function `u` of class
`C²` for a `C¹` nondegenerate metric, `L = -grad u` satisfies `∇_L L = 0`. -/
theorem cov_neg_gradient_eq_zero (hu : g.IsOpticalFunctionOn u U)
    (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {x : M} (hx : x ∈ U) : cov (fun y ↦ -g.gradient u y) x (-g.gradient u x) = 0 := by
  have hUx := hu.isOpen.mem_nhds hx
  have h := hcov.cov_gradient_gradient_eq_zero hk (u := -u) (hu2.contMDiffAt hUx).neg (c := 0)
    (Filter.eventually_of_mem hUx fun y hy ↦ by simpa using hu.eikonal y hy)
  rwa [gradient_neg, show g.gradient (-u) = fun y ↦ -g.gradient u y from
    funext (g.gradient_neg u)] at h

/-- **The null normal of the levels of an optical function is geodesic.** Let `u` be an optical
function of class `C²` for a `C¹` nondegenerate metric, and `F` a map, differentiable at `y`, with
`F y` in the domain of `u` and `dF X = -grad u` at `y`, for instance for `F` a level and `X` the
tangent field of the null normal `-grad u` of a level. Then `∇_L L = 0` for `L = -grad u`,
differentiated along `F`. -/
theorem alongMap_neg_gradient_eq_zero (hu : g.IsOpticalFunctionOn u U)
    (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {F : S → M} {y : S} (hy : F y ∈ U) (hF : MDifferentiableAt J I F y) {v : TangentSpace J y}
    (hv : mfderiv J I F y v = -g.gradient u (F y)) :
    cov.alongMap J F (fun z ↦ -g.gradient u (F z)) y v = 0 := by
  have hG : MDiffAt (T% (fun x ↦ -g.gradient u x)) (F y) := by
    simpa only [gradient_neg] using
      g.mdifferentiableAt_gradient (u := -u) hk (hu2.contMDiffAt (hu.isOpen.mem_nhds hy)).neg
  rw [cov.alongMap_pullback F (X := fun x ↦ -g.gradient u x) hF hG,
    ContinuousLinearMap.comp_apply, hv]
  exact hu.cov_neg_gradient_eq_zero hcov hk hu2 hy

variable {γ : ℝ → M} {s : Set ℝ}

/-- The null normal `-grad u` of an optical function `u` of class `C²` for a `C¹` metric is `C¹`. -/
theorem contMDiffAt_neg_gradient (hu : g.IsOpticalFunctionOn u U) (hk : 1 ≤ k)
    (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u U) {x : M} (hx : x ∈ U) :
    ContMDiffAt I I.tangent 1 (T% fun x ↦ -g.gradient u x) x := by
  have h2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) (-u) x := by
    rw [one_add_one_eq_two]
    exact (hu2.contMDiffAt (hu.isOpen.mem_nhds hx)).neg
  simpa only [gradient_neg] using g.contMDiffAt_gradient hk h2

/-- **Null generators of the levels of an optical function.** For an optical function `u` of class
`C²` for a `C¹` nondegenerate metric, the integral curves of `-grad u` in the domain of `u`, on
parameter sets with unique derivatives, are geodesics. -/
theorem isGeodesicOn_of_isMIntegralCurveOn (hu : g.IsOpticalFunctionOn u U)
    (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u U)
    (hγ : IsMIntegralCurveOn γ (fun x ↦ -g.gradient u x) s) (hs : UniqueDiffOn ℝ s)
    (hγU : MapsTo γ s U) : cov.IsGeodesicOn γ s := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  refine CovariantDerivative.isGeodesicOn_of_isMIntegralCurveOn hγ hs
    (fun t ht ↦ hu.contMDiffAt_neg_gradient hk hu2 (hγU ht))
    fun t ht ↦ hu.cov_neg_gradient_eq_zero hcov hk hu2 (hγU ht)

/-- **Null generators with an arbitrary parameter.** For an optical function `u` of class `C²` for a
`C¹` nondegenerate metric and a `C¹` function `f` without zeros on the domain of `u`, the integral
curves of `-f grad u` in the domain of `u`, on parameter sets with unique derivatives, are
pregeodesics. For `f = 1` they are geodesics, by `isGeodesicOn_of_isMIntegralCurveOn`. -/
theorem isPregeodesicOn_of_isMIntegralCurveOn_smul (hu : g.IsOpticalFunctionOn u U)
    (hcov : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f U) (hf0 : ∀ x ∈ U, f x ≠ 0)
    (hγ : IsMIntegralCurveOn γ (fun x ↦ f x • -g.gradient u x) s) (hs : UniqueDiffOn ℝ s)
    (hγU : MapsTo γ s U) : cov.IsPregeodesicOn γ s := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hN (t : ℝ) (ht : t ∈ s) : ContMDiffAt I I.tangent 1 (T% fun x ↦ -g.gradient u x) (γ t) :=
    hu.contMDiffAt_neg_gradient hk hu2 (hγU ht)
  have hf1 (t : ℝ) (ht : t ∈ s) : ContMDiffAt I 𝓘(ℝ) 1 f (γ t) :=
    hf.contMDiffAt (hu.isOpen.mem_nhds (hγU ht))
  refine CovariantDerivative.isPregeodesicOn_of_isMIntegralCurveOn hγ hs
    (fun t ht ↦ (hf1 t ht).smul_section (hN t ht))
    (fun t ht ↦ smul_ne_zero (hf0 _ (hγU ht))
      (neg_ne_zero.mpr (hu.isNull_gradient (hγU ht)).ne_zero))
    (κ := fun x ↦ g x (g.gradient f x) (-g.gradient u x)) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · exact (g.continuousAt_apply (g.continuousAt_gradient (hf1 t ht))
      (hN t ht).continuousAt).comp_continuousWithinAt (hγ t ht).continuousWithinAt
  · have h := cov.isCovariantDerivativeOnUniv.leibniz_apply
      ((hN t ht).mdifferentiableAt one_ne_zero) ((hf1 t ht).mdifferentiableAt one_ne_zero)
      (f (γ t) • -g.gradient u (γ t))
    refine h.trans ?_
    rw [map_smul, hu.cov_neg_gradient_eq_zero hcov hk hu2 (hγU ht), map_smul, apply_gradient_left]
    simp only [smul_zero, zero_add, smul_smul, smul_eq_mul, mul_comm]

/-- An optical function is constant along the integral curves of every multiple `-f grad u` of its
null normal in its domain, with preconnected parameter set, so these stay in a level. -/
theorem eq_of_isMIntegralCurveOn_smul (hu : g.IsOpticalFunctionOn u U) {f : M → ℝ}
    (hγ : IsMIntegralCurveOn γ (fun x ↦ f x • -g.gradient u x) s) (hs : IsPreconnected s)
    (hγU : MapsTo γ s U) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : u (γ a) = u (γ b) := by
  refine IsPreconnected.eq_of_hasDerivWithinAt_zero (f := u ∘ γ) hs (fun t ht ↦ ?_) ha hb
  have h := hasDerivWithinAt_comp_curve
    ((hu.contMDiffAt (hγU ht)).mdifferentiableAt one_ne_zero) (hγ t ht)
  rwa [map_smul, map_neg, ← apply_gradient_left, hu.eikonal _ (hγU ht), neg_zero, smul_zero] at h

/-- An optical function is constant along the integral curves of `-grad u` in its domain with
preconnected parameter set, so these stay in a level. -/
theorem eq_of_isMIntegralCurveOn (hu : g.IsOpticalFunctionOn u U)
    (hγ : IsMIntegralCurveOn γ (fun x ↦ -g.gradient u x) s) (hs : IsPreconnected s)
    (hγU : MapsTo γ s U) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : u (γ a) = u (γ b) :=
  hu.eq_of_isMIntegralCurveOn_smul (f := fun _ ↦ 1) (by simpa only [one_smul] using hγ) hs
    hγU ha hb

end IsOpticalFunctionOn

end TauCeti.Manifold.ContMDiffNondegenerateMetric
