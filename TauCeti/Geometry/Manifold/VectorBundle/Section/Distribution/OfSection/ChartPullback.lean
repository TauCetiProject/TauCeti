/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.Measure.SmoothDensity.CutoffPairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff

/-!
# Pairing dual-density tests with sections pulled back from a chart

Let `E` be a smooth complex vector bundle of finite rank over a manifold `M` modelled on `ℝⁿ`, let
`w` be a smooth section of `E`, `c` a chart of the maximal smooth atlas and `χ` a cutoff on its
target. A smooth function `f` on `ℝⁿ` gives the section `((χ f) ∘ c) w` of `E`, supported in the
chart. This file shows that a dual-density test `φ` of `E` pairs with these sections as a Schwartz
function `b` on `ℝⁿ` pairs with the functions `f`:

`∫ φ(((χ f) ∘ c) w) = Re ∫ ⟪f, b⟫ dy`

(`TauCeti.BundleDistribution.exists_forall_ofSection_complexCutoffPullback_smul_apply_eq`). So the
pairings with a fixed `φ` are bounded by any norm of `f` in duality with a norm that is finite on
Schwartz functions, such as the Bessel-potential norms of negative order.

For a Riemannian metric on `M` with volume `dV` and a fibre metric `g` on `E`, the test `φ` is
`g(s, ·) dV` for a test `s` of `E`, and `b` is the reading in the chart of the function
`g(s, w) + i g(s, i w)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities on manifolds).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions SchwartzMap InnerProductSpace

namespace TauCeti.BundleDistribution

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- For a fibre metric `g` on a complex bundle and smooth sections `s`, `w`, the real pairing of `s`
with the multiples `z w` by complex functions `z` is `Re ⟪z, m⟫` for the smooth function
`m = g(s, w) + i g(s, i w)`. -/
private theorem exists_forall_inner_smul_eq_re
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (s w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ m : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ (z : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
        g.inner x (s x) ((z • w) x) = (⟪z x, m x⟫_ℂ).re := by
  have hg (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℝ) ∞ fun x ↦ g.inner x (s x) (u x) :=
    contMDiffOn_univ.1 (ContMDiffOn.clm_bundle_apply₂_trivial (b := id) g.contMDiff.contMDiffOn
      s.contMDiff.contMDiffOn u.contMDiff.contMDiffOn)
  refine ⟨⟨fun x ↦ Complex.equivRealProdCLM.symm (g.inner x (s x) (w x),
    g.inner x (s x) ((Complex.I • w) x)), Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((hg w).prodMk_space (hg (Complex.I • w)))⟩, fun z x ↦ ?_⟩
  have h : (z • w) x = (z x).re • w x + (z x).im • (Complex.I • w) x := by
    rw [ContMDiffSection.smul_eq_re_smul_add_im_smul_I_smul]
    simp [ContMDiffMap.re_apply, ContMDiffMap.im_apply]
  rw [h, map_add, map_smul, map_smul]
  simp
  ring

/-- **Dual-density tests on sections pulled back from a chart.** For a dual-density test `φ` of a
complex bundle `E`, a smooth section `w` of `E` and a cutoff `χ` in a chart `c`, there is a Schwartz
function `b` on `ℝⁿ` with `∫ φ(((χ f) ∘ c) w) = Re ∫ ⟪f, b⟫ dy` for every smooth function `f` on
`ℝⁿ`. -/
theorem exists_forall_ofSection_complexCutoffPullback_smul_apply_eq
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :
    ∃ b : 𝓢(CoordinateSpace n, ℂ),
      ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ℂ), ℂ⟯,
        ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑(c.complexCutoffPullback hc χ f • w)) φ =
          (∫ y, ⟪f y, b y⟫_ℂ).re := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have (x : M) : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ V E x
  have (x : M) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℝ V E x
  borelize M
  -- Choose a Riemannian metric on `M` and a fibre metric `g` on `E`, so that `φ = g(s, ·) dV`.
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤)
    (F := CoordinateSpace n) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤)
    (F := V) (E := E)
  obtain ⟨s, rfl⟩ := (BundleTest.dualDensityCLE g riemannianDensitySection_ne_zero).surjective φ
  set s' := BundleTest.toSection ℝ 𝓘(ℝ, CoordinateSpace n) V E s
  have hs' : IsCompact s'.tsupport :=
    BundleTest.mem_range_toSection.1 (LinearMap.mem_range_self _ s)
  obtain ⟨m, hm⟩ := exists_forall_inner_smul_eq_re g s' w
  obtain ⟨ψ, hψ⟩ := exists_forall_integral_inner_complexCutoffPullback_eq hc
    (hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace n) (M := M)) χ
  refine ⟨c.cutoffPushforwardSchwartz hc ψ m, fun f ↦ ?_⟩
  set z := c.complexCutoffPullback hc χ f
  have hint : Integrable (fun x ↦ ⟪z x, m x⟫_ℂ) (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) :=
    (z.contMDiff.continuous.inner m.contMDiff.continuous).integrable_of_hasCompactSupport
      ((c.hasCompactSupport_complexCutoffPullback hc χ f).mono fun x hx h ↦ hx (by simp [z, h]))
  rw [ofSection_apply ((z • w).contMDiff.continuous.locallyIntegrableSection _), ← hψ]
  simp only [BundleTest.dualDensityCLE_apply_apply]
  calc _ = ∫ x, g.inner x (s x) ((z • w) x) ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
        simpa only [s', BundleTest.toSection_apply] using
          g.integralDensity_inner_smul_riemannianDensitySection (s := z • w) (.inl hs')
    _ = _ := by
        simp only [← BundleTest.toSection_apply (𝕜 := ℝ) s, s', hm]
        exact integral_re hint

end TauCeti.BundleDistribution
