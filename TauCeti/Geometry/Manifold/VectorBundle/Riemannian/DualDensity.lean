/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Density
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.PairingDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The dual-density bundle of a bundle with a fibre metric

Let `V` be a smooth real vector bundle of finite rank over a manifold `M`, and let `|Λ|` be the
density line of `M` (`TauCeti.DensityBundle`). A smooth fibre metric `g` on `V` and a smooth density
`μ` without zeros identify `V` with its dual-density bundle `Hom(V, |Λ|)` by
`v ↦ (w ↦ g(v, w) μ)` (`TauCeti.dualDensityEquiv g hμ`): the map is injective since `g` is positive
definite, between fibres of the same dimension. This is the metric generalization of the scalar
identification `TauCeti.scalarDualDensityEquiv`, and it is smooth on total spaces
(`TauCeti.contMDiff_dualDensityEquiv`): it is `v ↦ g(v, ·)`, a smooth map into the dual bundle,
followed by the smooth family `t ↦ t μ` of maps from the trivial line to the density line.

On smooth sections it gives an isomorphism `Γ(V) ≃ Γ(Hom(V, |Λ|))`
(`TauCeti.dualDensitySectionEquiv g hμ`) which, with its inverse, is a differential operator of
order `0` (`TauCeti.dualDensitySectionEquiv_mem_differentialOperators`) and preserves closed
supports (`TauCeti.tsupport_dualDensitySectionEquiv`). This is how smooth sections of `V` are read
as test sections of the dual-density bundle, on which distributional sections of `V` act. For the
Riemannian density `ρ` of a smooth metric on `M`, the pairing of `t ↦ g(t, ·) ρ` with a section `s`
integrates to `∫ g(t, s) dV` against the Riemannian volume
(`TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection`).

On bundle tests it gives an isomorphism of topological vector spaces between the tests of `V` and
the dual-density tests (`TauCeti.BundleTest.dualDensityCLE g hμ`).

## Main definitions

* `TauCeti.dualDensityEquiv g hμ x`: the fibre isomorphism `v ↦ (w ↦ g(v, w) μ_x)`.
* `TauCeti.dualDensitySectionEquiv g hμ`: the induced isomorphism of smooth sections.
* `TauCeti.BundleTest.dualDensityCLE g hμ`: the induced isomorphism of bundle tests with
  dual-density tests.

## Main results

* `TauCeti.inner_dualDensityEquiv_symm_apply_smul`,
  `TauCeti.inner_dualDensitySectionEquiv_symm_apply_smul`: the inverses send `φ` to the `v` with
  `g(v, ·) μ = φ`; `TauCeti.BundleTest.inner_dualDensityCLE_symm_apply_smul` is the same for
  tests.
* `TauCeti.contMDiff_dualDensityEquiv`: the fibre isomorphisms are smooth on total spaces.
* `TauCeti.dualDensityEquiv_I_smul_apply`: on a complex bundle, for a metric invariant under `i`,
  they are conjugate-linear.
* `TauCeti.dualDensitySectionEquiv_mem_differentialOperators`,
  `TauCeti.dualDensitySectionEquiv_symm_mem_differentialOperators`: the isomorphism of sections
  and its inverse are differential operators of order `0`.
* `TauCeti.tsupport_dualDensitySectionEquiv`, `TauCeti.tsupport_dualDensitySectionEquiv_symm`: they
  preserve closed supports.
* `TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection`: for the Riemannian
  density, the pairing of `g(t, ·) ρ` with `s` integrates to `∫ g(t, s) dV`.
* `Bundle.ContMDiffRiemannianMetric.integralDensity_inner_smul_riemannianDensitySection`: the same
  for the density `g(t, s) ρ`, `∫ g(t, s) ρ = ∫ g(t, s) dV`.
* `TauCeti.integralDensity_inner_smul_riemannianDensitySection`: the same for fibres carrying
  their own inner products, `∫ ⟪s, t⟫ ρ = ∫ ⟪s, t⟫ dV`.
* `TauCeti.BundleTest.integralDensity_dualDensityCLE_riemannianDensitySection`: for a fibre
  metric given by the fibre inner products, the dual-density test `⟪w, ·⟫ ρ` pairs with a smooth
  section `u` as `∫ ⟪w, u⟫ dV`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities on manifolds).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Chapter 16
  (densities).
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {μ : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A fibre metric and a density without zeros identify each fibre of `V` with its dual densities:
the map is injective, since `g(v, v) > 0` for `v ≠ 0`, between spaces of the same dimension. -/
private theorem bijective_dualDensityMap (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) : Function.Bijective (pairingDensityMap μ g.inner x) := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional ℝ ℝ (DensityBundle I M) x
  have : FiniteDimensional ℝ (V x →L[ℝ] DensityBundle I M x) :=
    (LinearMap.toContinuousLinearMap :
      (V x →ₗ[ℝ] DensityBundle I M x) ≃ₗ[ℝ] _).finiteDimensional
  have hinj : Function.Injective (pairingDensityMap μ g.inner x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv₀ ↦ ?_
    have h : g.inner x v v = 0 := by
      simpa [pairingDensityMap_apply_apply, hμ x] using DFunLike.congr_fun hv v
    exact (g.pos x v hv₀).ne' h
  have hrank : Module.finrank ℝ (V x) = Module.finrank ℝ (V x →L[ℝ] DensityBundle I M x) := by
    rw [← (LinearMap.toContinuousLinearMap :
        (V x →ₗ[ℝ] DensityBundle I M x) ≃ₗ[ℝ] _).finrank_eq]
    simp [Module.finrank_linearMap, VectorBundle.finrank_eq ℝ ℝ (DensityBundle I M) x]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- A fibre metric `g` and a density `μ` without zeros identify `V` with its dual-density bundle:
`v ↦ (w ↦ g(v, w) μ)`, the map `TauCeti.pairingDensityMap` of the pairing `g`. -/
def dualDensityEquiv (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0)
    (x : M) : V x ≃L[ℝ] (V x →L[ℝ] DensityBundle I M x) :=
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  (LinearEquiv.ofBijective _ (bijective_dualDensityMap g hμ x)).toContinuousLinearEquiv

@[simp]
theorem dualDensityEquiv_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (v w : V x) :
    dualDensityEquiv g hμ x v w = g.inner x v w • μ x := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  rw [dualDensityEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply,
    pairingDensityMap_apply_apply]

/-- The inverse fibre isomorphism sends a dual density `φ` to the vector `v` with
`g(v, w) μ_x = φ w` for every `w`. -/
@[simp]
theorem inner_dualDensityEquiv_symm_apply_smul (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (φ : V x →L[ℝ] DensityBundle I M x) (w : V x) :
    g.inner x ((dualDensityEquiv g hμ x).symm φ) w • μ x = φ w := by
  rw [← dualDensityEquiv_apply_apply g hμ, ContinuousLinearEquiv.apply_symm_apply]

/-- If a fibre metric on a complex bundle is invariant under multiplication by `i`, the
identification of the bundle with its dual densities is conjugate-linear for the complex structure
`τ ↦ τ ∘ i` of the latter: `g(i v, w) = -g(v, i w)`. -/
theorem dualDensityEquiv_I_smul_apply [∀ x, Module ℂ (V x)]
    (g : ContMDiffRiemannianMetric I ∞ F V)
    (hg : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (v w : V x) :
    dualDensityEquiv g hμ x (Complex.I • v) w = -dualDensityEquiv g hμ x v (Complex.I • w) := by
  have h := hg x v (Complex.I • w)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_eq_iff_eq_neg] at h
  rw [dualDensityEquiv_apply_apply, dualDensityEquiv_apply_apply, h, neg_smul]

/-- The identification of `V` with its dual-density bundle is smooth on total spaces. -/
theorem contMDiff_dualDensityEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun p : TotalSpace F V ↦
      TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] DensityBundle I M x) p.proj
        (dualDensityEquiv g hμ p.proj p.snd) := by
  -- It is the map of the pairing `g` into the dual-density bundle.
  refine (contMDiff_pairingDensityMap (ρ := μ) g.contMDiff).congr fun p ↦ ?_
  have h : dualDensityEquiv g hμ p.proj p.snd = pairingDensityMap μ g.inner p.proj p.snd := by
    ext w
    simp [dualDensityEquiv_apply_apply]
  rw [h]

/-- A fibre metric `g` and a density `μ` without zeros identify the smooth sections of `V` with
those of its dual-density bundle: `t ↦ (x ↦ (v ↦ g(t x, v) μ x))`. -/
def dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) :
    Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ :=
  ContMDiffSection.mapEquiv (fun x ↦ (dualDensityEquiv g hμ x).toLinearEquiv)
    (contMDiff_dualDensityEquiv g hμ) (by
      simpa only [ContinuousLinearEquiv.coe_symm_toLinearEquiv] using
        contMDiff_bundle_symm _ (contMDiff_dualDensityEquiv g hμ))

@[simp]
theorem dualDensitySectionEquiv_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (t : Cₛ^∞⟮I; F, V⟯) (x : M) (v : V x) :
    dualDensitySectionEquiv g hμ t x v = g.inner x (t x) v • μ x := by
  simp [dualDensitySectionEquiv, dualDensityEquiv_apply_apply]

/-- The inverse isomorphism of sections sends a dual-density section `σ` to the section `t` with
`g(t x, v) μ x = σ x v` for every `x` and `v`. -/
@[simp]
theorem inner_dualDensitySectionEquiv_symm_apply_smul (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0)
    (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) (x : M) (v : V x) :
    g.inner x ((dualDensitySectionEquiv g hμ).symm σ x) v • μ x = σ x v := by
  rw [← dualDensitySectionEquiv_apply_apply g hμ, LinearEquiv.apply_symm_apply]

/-- The identification of the smooth sections of `V` with those of its dual-density bundle is a
differential operator of order `0`. -/
theorem dualDensitySectionEquiv_mem_differentialOperators
    (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    (dualDensitySectionEquiv g hμ).toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ 0 := by
  rw [dualDensitySectionEquiv, ContMDiffSection.mapEquiv_toLinearMap]
  exact mapLinearMap_mem_differentialOperators_zero _ _

/-- The inverse identification of the smooth sections of the dual-density bundle of `V` with those
of `V` is a differential operator of order `0`. -/
theorem dualDensitySectionEquiv_symm_mem_differentialOperators
    (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    (dualDensitySectionEquiv g hμ).symm.toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ Cₛ^∞⟮I; F, V⟯ 0 := by
  simp only [dualDensitySectionEquiv, ContMDiffSection.mapEquiv_symm,
    ContMDiffSection.mapEquiv_toLinearMap]
  exact mapLinearMap_mem_differentialOperators_zero _ _

/-- The identification of the smooth sections of `V` with those of its dual-density bundle
preserves closed supports. -/
@[simp]
theorem tsupport_dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (t : Cₛ^∞⟮I; F, V⟯) :
    (dualDensitySectionEquiv g hμ t).tsupport = t.tsupport := by
  simp [dualDensitySectionEquiv]

/-- The inverse identification of the smooth sections of the dual-density bundle of `V` with those
of `V` preserves closed supports. -/
@[simp]
theorem tsupport_dualDensitySectionEquiv_symm (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0)
    (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) :
    ((dualDensitySectionEquiv g hμ).symm σ).tsupport = σ.tsupport := by
  rw [← tsupport_dualDensitySectionEquiv g hμ, LinearEquiv.apply_symm_apply]

/-! ### Bundle tests -/

section BundleTest

variable [ContMDiffVectorBundle ∞ F V I]

/-- A fibre metric `g` and a density `μ` without zeros identify the tests of `V` with its
dual-density tests, as topological vector spaces: a test `s` goes to `x ↦ (v ↦ g(s x, v) μ x)`. -/
def BundleTest.dualDensityCLE (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    BundleTest I F V ≃L[ℝ] DualDensityTest I M F V :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (BundleTest.mapCLM (fun x ↦ (dualDensityEquiv g hμ x).toLinearMap)
      (contMDiff_dualDensityEquiv g hμ))
    (BundleTest.mapCLM (fun x ↦ (dualDensityEquiv g hμ x).symm.toLinearMap)
      (contMDiff_bundle_symm _ (contMDiff_dualDensityEquiv g hμ)))
    (ContinuousLinearMap.ext fun φ ↦ BundleTest.ext fun x ↦ by simp)
    (ContinuousLinearMap.ext fun s ↦ BundleTest.ext fun x ↦ by simp)

/-- The identification sends a test `s` to the dual-density test `v ↦ g(s x, v) μ x` at `x`. -/
@[simp]
theorem BundleTest.dualDensityCLE_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (s : BundleTest I F V) (x : M) (v : V x) :
    BundleTest.dualDensityCLE g hμ s x v = g.inner x (s x) v • μ x := by
  simp [BundleTest.dualDensityCLE, dualDensityEquiv_apply_apply]

/-- At each point, the identification is the fibre isomorphism `TauCeti.dualDensityEquiv g hμ x`
applied to the value of the test. -/
theorem BundleTest.dualDensityCLE_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (s : BundleTest I F V) (x : M) :
    BundleTest.dualDensityCLE g hμ s x = dualDensityEquiv g hμ x (s x) :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [BundleTest.dualDensityCLE_apply_apply, dualDensityEquiv_apply_apply]

/-- The inverse identification sends a dual-density test `φ` to the test `s` with
`g(s x, v) μ x = φ x v` for every `x` and `v`. -/
@[simp]
theorem BundleTest.inner_dualDensityCLE_symm_apply_smul (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (φ : DualDensityTest I M F V) (x : M) (v : V x) :
    g.inner x ((BundleTest.dualDensityCLE g hμ).symm φ x) v • μ x = φ x v := by
  rw [← BundleTest.dualDensityCLE_apply_apply g hμ, ContinuousLinearEquiv.apply_symm_apply]

end BundleTest

section Riemannian

open MeasureTheory Module
open scoped RealInnerProductSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleTangentSpaceDualDensity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Writing a section of the dual-density bundle as `g(t, ·) ρ`, for the Riemannian density `ρ`,
its pairing with `s` integrates to `∫ g(t, s) dV` against the Riemannian volume, provided `t` or
`s` has compact support. -/
theorem integralDensity_dualDensitySectionEquiv_riemannianDensitySection
    (g : ContMDiffRiemannianMetric I ∞ F V) {t s : Cₛ^∞⟮I; F, V⟯}
    (h : IsCompact t.tsupport ∨ IsCompact s.tsupport) :
    integralDensity (fun x ↦ dualDensitySectionEquiv g riemannianDensitySection_ne_zero t x (s x)) =
      ∫ x, ⟪WithFiberMetric.contMDiffSectionEquiv g.toContinuousRiemannianMetric t x,
        WithFiberMetric.contMDiffSectionEquiv g.toContinuousRiemannianMetric s x⟫
        ∂riemannianVolume I M := by
  set e := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g.toContinuousRiemannianMetric
  have hc : IsCompact (e t).tsupport ∨ IsCompact (e s).tsupport := by
    simpa [e, WithFiberMetric.tsupport_contMDiffSectionEquiv] using h
  rw [integral_riemannianVolume_eq_integralDensity_riemannianDensitySection
    (ContMDiffSection.continuous_inner (e t) (e s)) (ContMDiffSection.hasCompactSupport_inner hc)]
  congr 1
  funext x
  simp [e]

/-- For a smooth fibre metric `g`, the density `g(t, s) ρ`, for the Riemannian density `ρ`,
integrates to `∫ g(t, s) dV` against the Riemannian volume, provided `t` or `s` has compact support.
This is `TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection` stated for
`g.inner` itself. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.integralDensity_inner_smul_riemannianDensitySection
    (g : ContMDiffRiemannianMetric I ∞ F V) {t s : Cₛ^∞⟮I; F, V⟯}
    (h : IsCompact t.tsupport ∨ IsCompact s.tsupport) :
    integralDensity (fun x ↦ g.inner x (t x) (s x) • riemannianDensitySection I M x) =
      ∫ x, g.inner x (t x) (s x) ∂riemannianVolume I M := by
  -- Unfold the dual density `g(t, ·) ρ` and the fibre metric of `WithFiberMetric`.
  simpa only [riemannianDensitySection_apply, dualDensitySectionEquiv_apply_apply,
    WithFiberMetric.contMDiffSectionEquiv_apply, WithFiberMetric.inner_toWithFiberMetric,
    ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner] using
    TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection g h

/-- For a bundle whose fibres are inner product spaces, forming a continuous Riemannian bundle,
the pairing of smooth sections `s` and `t` integrates the same against the Riemannian density `ρ`
as against the Riemannian volume, `∫ ⟪s, t⟫ ρ = ∫ ⟪s, t⟫ dV`, provided `s` or `t` has compact
support. This is the form of
`TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection` for fibres carrying
their own inner products. -/
theorem integralDensity_inner_smul_riemannianDensitySection {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
    [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℝ (V' x)] [FiberBundle F' V']
    [VectorBundle ℝ F' V'] [IsContinuousRiemannianBundle F' V'] {s t : Cₛ^∞⟮I; F', V'⟯}
    (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    integralDensity (fun x ↦ ⟪s x, t x⟫ • riemannianDensitySection I M x) =
      ∫ x, ⟪s x, t x⟫ ∂riemannianVolume I M :=
  (integral_riemannianVolume_eq_integralDensity_riemannianDensitySection
    (ContMDiffSection.continuous_inner s t) (ContMDiffSection.hasCompactSupport_inner h)).symm

/-- For a bundle whose fibres are inner product spaces, forming a continuous Riemannian bundle, and
a smooth fibre metric `g` given by the fibre inner products, the dual-density test `⟪w, ·⟫ ρ` of a
test `w`, for the Riemannian density `ρ` (`TauCeti.BundleTest.dualDensityCLE`), pairs with a smooth
section `u` as `∫ ⟪w, u⟫ dV` against the Riemannian volume. -/
theorem BundleTest.integralDensity_dualDensityCLE_riemannianDensitySection {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {V' : M → Type*}
    [TopologicalSpace (TotalSpace F' V')] [∀ x, NormedAddCommGroup (V' x)]
    [∀ x, InnerProductSpace ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
    [ContMDiffVectorBundle ∞ F' V' I] [IsContinuousRiemannianBundle F' V']
    (g : ContMDiffRiemannianMetric I ∞ F' V') (hg : ∀ x (v w : V' x), g.inner x v w = ⟪v, w⟫)
    (w : BundleTest I F' V') (u : Cₛ^∞⟮I; F', V'⟯) :
    integralDensity (fun x ↦ BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero w x
        (u x)) =
      ∫ x, ⟪w x, u x⟫ ∂riemannianVolume I M := by
  set w' := ((BundleTest.ofCompactlySupported I F' V').symm w).val
  have hw' : IsCompact w'.tsupport :=
    ContMDiffSection.mem_compactlySupported.1
      ((BundleTest.ofCompactlySupported I F' V').symm w).property
  refine (congrArg integralDensity (funext fun x ↦ ?_)).trans
    (integralDensity_inner_smul_riemannianDensitySection (s := w') (t := u) (.inl hw'))
  rw [BundleTest.dualDensityCLE_apply_apply, hg]

end Riemannian

end TauCeti
