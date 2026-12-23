/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Smoothness of the restriction of a smooth operator to an invariant subbundle

Let `D` be an operator on the sections of a complex vector bundle `W`, let `i : V → W` be a
fibrewise complex linear map of bundles, and let `r x : W x → V x` be complex linear maps. The
*compression* of `D` to `V` is the operator `σ ↦ r ∘ D (i σ)` on the sections of `V`
(`TauCeti.operatorCompression`).

Let `D` send `C^(k+1)` sections over a set `u` to `Cᵏ` one-forms over `u`, let `i` be `C^(k+1)`, and
suppose that over `u` the maps `r x` are left inverses of the maps `i x` and the values of `D (i σ)`
lie in the image of `i` for every `C^(k+1)` section `σ`, so that the compression is the restriction
of `D` to the subbundle `V`. This file proves that the compression then sends `C^(k+1)` sections
over `u` to `Cᵏ` one-forms over `u`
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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section Bundle

variable [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [VectorBundle ℝ G W]
  {i : Π x : M, V x →L[ℂ] W x} {r : Π x : M, W x →L[ℂ] V x}
  {D : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}

/-- **The restriction of a regular operator to an invariant subbundle is regular.** Let `D` send
sections of `W` that are `C^(k + 1)` on a set `u` to `W`-valued one-forms that are `Cᵏ` on `u`, and
let `i : V → W` be a `C^(k + 1)` bundle map, complex linear in every fibre, such that over `u` the
maps `r x` are left inverses of the maps `i x` and the values of `D (i σ)` lie in the image of `i`
for every section `σ` of `V` that is `C^(k + 1)` on `u`. Then `σ ↦ r ∘ D (i σ)` sends sections of
`V` that are `C^(k + 1)` on `u` to one-forms that are `Cᵏ` on `u`, although `r x` need not be
regular in `x`. -/
theorem contMDiffCovariantDerivativeOn_operatorCompression {k : WithTop ℕ∞} {u : Set M}
    [ContMDiffVectorBundle k F V I] [ContMDiffVectorBundle k G W I]
    (hDs : ContMDiffCovariantDerivativeOn G k D u)
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) (k + 1) fun x ↦
      TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x ((i x).restrictScalars ℝ))
    (hr : ∀ x ∈ u, ∀ v, r x (i x v) = v)
    (hinv : ∀ ⦃σ : Π x : M, V x⦄, CMDiff[u] (k + 1) (T% σ) →
      ∀ x ∈ u, ∀ v, D (fun y ↦ i y (σ y)) x v ∈ range (i x)) :
    ContMDiffCovariantDerivativeOn F k (operatorCompression i r D) u where
  contMDiff {σ} hσ := by
    have hiσ : CMDiff[u] (k + 1) (T% fun y ↦ i y (σ y)) :=
      ContMDiffOn.clm_bundle_apply hi.contMDiffOn hσ
    intro x₀ hx₀
    -- Near `x₀` the maps `i x` have `Cᵏ` real linear left inverses `r' x`.
    obtain ⟨t, ht, -, r', hr', hri⟩ :=
      (hi.of_le le_self_add).contMDiffOn.exists_mem_nhds_clm_bundle_leftInverse Filter.univ_mem
        ⟨(r x₀).restrictScalars ℝ, hr x₀ hx₀⟩
    have hri' (x : M) (hx : x ∈ t) (w : V x) : r' x (i x w) = w := DFunLike.congr_fun (hri x hx) w
    -- On the image of `i` the left inverses `r` and `r'` agree.
    have heq (x : M) (hx : x ∈ t) (hxu : x ∈ u) :
        operatorCompression i r D σ x = (r' x).comp (D (fun y ↦ i y (σ y)) x) :=
      ContinuousLinearMap.ext fun v ↦ by
        obtain ⟨w, hw⟩ := hinv hσ x hxu v
        simp [← hw, hr x hxu, hri' x hx]
    refine ((hr'.contMDiffAt ht).contMDiffWithinAt.clm_bundle_comp (V₁ := TangentSpace I)
      (hDs.contMDiff hiσ x₀ hx₀)).congr_of_eventuallyEq ?_
      (congrArg (TotalSpace.mk x₀) (heq x₀ (mem_of_mem_nhds ht) hx₀))
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with x hx hxu
    exact congrArg (TotalSpace.mk x) (heq x hx hxu)

end Bundle

end TauCeti
