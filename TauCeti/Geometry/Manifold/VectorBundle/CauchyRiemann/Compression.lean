/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Splitting

/-!
# Smoothness of the restriction of a smooth operator to an invariant subbundle

Let `D` be an operator on the sections of a complex vector bundle `W`, let `i : V → W` be a
fibrewise complex linear map of bundles, and let `r x : W x → V x` be complex linear left inverses
of the maps `i x`. The *compression* of `D` to `V` is the operator `σ ↦ r ∘ D (i σ)` on the sections
of `V` (`TauCeti.operatorCompression`).

Let `D` send `C^(k+1)` sections over a set `u` to `Cᵏ` one-forms over `u`, let `i` be `C^(k+1)`, and
suppose that over `u` the values of `D (i σ)` lie in the image of `i` for every `C^(k+1)` section
`σ`, so that the compression is the restriction of `D` to the subbundle `V`. This file proves that
the compression then sends `C^(k+1)` sections over `u` to `Cᵏ` one-forms over `u`
(`TauCeti.contMDiffCovariantDerivativeOn_operatorCompression`); in particular it is smooth if `D`
and `i` are. It is not assumed that `r x` is regular in `x`, nor that `D` is a Cauchy–Riemann
operator.

The file `TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Constructions` defines the
compression, proves that the compression of a real Cauchy–Riemann operator is a real Cauchy–Riemann
operator (`TauCeti.IsRealCauchyRiemannOperator.compression`), and proves
`i ∘ (r ∘ D (i σ)) = D (i σ)` when `D (i σ)` takes values in the image of `i`
(`TauCeti.comp_operatorCompression`).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section Bundle

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {i : Π x : M, V x →L[ℂ] W x} {r : Π x : M, W x →L[ℂ] V x}
  {D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W I]

/-- **The restriction of a regular operator to an invariant subbundle is regular.** Let `D` send
sections of `W` that are `C^(k + 1)` on a set `u` to `W`-valued one-forms that are `Cᵏ` on `u`, and
let `i : V → W` be a `C^(k + 1)` bundle map, complex linear with left inverse `r x` in every fibre,
such that over `u` the values of `D (i σ)` lie in the image of `i` for every section `σ` of `V` that
is `C^(k + 1)` on `u`. Then `σ ↦ r ∘ D (i σ)` sends sections of `V` that are `C^(k + 1)` on `u` to
one-forms that are `Cᵏ` on `u`, although `r x` need not be regular in `x`. -/
theorem contMDiffCovariantDerivativeOn_operatorCompression {k : ℕ∞} {u : Set M}
    (hDs : ContMDiffCovariantDerivativeOn G k D u)
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) (k + 1) fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x ((i x).restrictScalars ℝ))
    (hr : ∀ x v, r x (i x v) = v)
    (hinv : ∀ ⦃σ : Π x : M, V x⦄, CMDiff[u] (k + 1) (T% σ) →
      ∀ x ∈ u, ∀ v, D (fun y ↦ i y (σ y)) x v ∈ range (i x)) :
    ContMDiffCovariantDerivativeOn F k (operatorCompression i r D) u where
  contMDiff {σ} hσ := by
    have : ContMDiffVectorBundle k F V I := .of_le (n := ∞) (mod_cast le_top)
    have : ContMDiffVectorBundle k G W I := .of_le (n := ∞) (mod_cast le_top)
    obtain ⟨r', hr', hri⟩ := (hi.of_le le_self_add).exists_contMDiff_clm_bundle_complexLeftInverse
      fun x ↦ Function.LeftInverse.injective (g := r x) (hr x)
    have hiσ : CMDiff[u] (k + 1) (T% fun y ↦ i y (σ y)) :=
      ContMDiffOn.clm_bundle_apply hi.contMDiffOn hσ
    -- On the image of `i` the left inverses `r` and `r'` agree.
    refine ContMDiffOn.congr (fun x hx ↦ (hr' x).contMDiffWithinAt.clm_bundle_comp
      (V₁ := TangentSpace I) (hDs.contMDiff hiσ x hx)) fun x hx ↦ ?_
    refine congrArg (TotalSpace.mk x) (ContinuousLinearMap.ext fun v ↦ ?_)
    obtain ⟨w, hw⟩ := hinv hσ x hx v
    simp [← hw, hr, hri]

end Bundle

end TauCeti
