/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential

/-!
# The Leibniz rule for products of Sobolev sections

Let `V₁`, `V₂`, `V₃` be vector bundles with smooth connections `∇₁`, `∇₂`, `∇₃` over a compact
manifold `M`, and let `Q : V₁ × V₂ → V₃` be a smooth fibrewise bilinear map. Suppose that smooth
sections satisfy the Leibniz rule

`∇₃ (Q(σ, τ)) = L(∇₁ σ, τ) + R(∇₂ τ, σ)`

for smooth fibrewise bilinear maps `L : (T*M ⊗ V₁) × V₂ → T*M ⊗ V₃` and
`R : (T*M ⊗ V₂) × V₁ → T*M ⊗ V₃`. For `dim M < 2 s` and `s + 1 ≤ r`, the bilinear maps induced on
Sobolev sections (`TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL`) satisfy the same
rule in `H^s(T*M ⊗ V₃)`, for sections of `V₁` and `V₂` of class `H^r`.

Examples are the composition of endomorphism fields and their evaluation on sections, for the
connection induced on `End V`.

## Main results

* `CovariantDerivative.sobolevCovariantDerivativeCLM_sobolevBilinOfFinrankLtTwoMulL`: the Leibniz
  rule for a fibrewise bilinear map on Sobolev sections.
-/

public section

noncomputable section

open Bundle Module TauCeti
open TauCeti.SquareChartPartition (sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection)
open scoped Manifold ContDiff

namespace CovariantDerivative

/-- The operator norm on bilinear maps, the instance that is found by unification. Instance search
does not reach it inside the spaces of trilinear maps below. -/
local instance instNormedAddCommGroupCLMCLM {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] : NormedAddCommGroup (F →L[ℝ] E →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The companion of `CovariantDerivative.instNormedAddCommGroupCLMCLM` for scalar
multiplication. -/
local instance instNormedSpaceCLMCLM {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] : NormedSpace ℝ (F →L[ℝ] E →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, E)]
  {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂]
  [Fintype κ₃]
  {cov₁ : _root_.CovariantDerivative 𝓘(ℝ, E) F₁ V₁} [ContMDiffCovariantDerivative cov₁ ∞]
  {cov₂ : _root_.CovariantDerivative 𝓘(ℝ, E) F₂ V₂} [ContMDiffCovariantDerivative cov₂ ∞]
  {cov₃ : _root_.CovariantDerivative 𝓘(ℝ, E) F₃ V₃} [ContMDiffCovariantDerivative cov₃ ∞]
  (A₁ : SquareChartPartition ι₁ 𝓘(ℝ, E) (F₁ →L[ℝ] ℝ)
    fun x : M ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A₂ : SquareChartPartition ι₂ 𝓘(ℝ, E) (F₂ →L[ℝ] ℝ)
    fun x : M ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A₃ : SquareChartPartition ι₃ 𝓘(ℝ, E) (F₃ →L[ℝ] ℝ)
    fun x : M ↦ V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (B₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((E →L[ℝ] F₁) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₁ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (B₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) ((E →L[ℝ] F₂) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (B₃ : SquareChartPartition κ₃ 𝓘(ℝ, E) ((E →L[ℝ] F₃) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₃ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  {Q : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂ →L[ℝ] F₃, fun x : M ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x⟯}
  {L : Cₛ^∞⟮𝓘(ℝ, E); (E →L[ℝ] F₁) →L[ℝ] F₂ →L[ℝ] E →L[ℝ] F₃, fun x : M ↦
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₁ x) →L[ℝ] V₂ x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₃ x⟯}
  {R : Cₛ^∞⟮𝓘(ℝ, E); (E →L[ℝ] F₂) →L[ℝ] F₁ →L[ℝ] E →L[ℝ] F₃, fun x : M ↦
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₂ x) →L[ℝ] V₁ x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] V₃ x⟯}
  {r s : ℝ}

/-- **Leibniz rule for a fibrewise bilinear map on Sobolev sections.** Let `Q : V₁ × V₂ → V₃`,
`L : (T*M ⊗ V₁) × V₂ → T*M ⊗ V₃` and `R : (T*M ⊗ V₂) × V₁ → T*M ⊗ V₃` be smooth fibrewise bilinear
maps with `∇₃ (Q(σ, τ)) = L(∇₁ σ, τ) + R(∇₂ τ, σ)` for smooth sections. If `dim M < 2 s` and
`s + 1 ≤ r`, then `∇₃ (Q(u, v)) = L(∇₁ u, v) + R(∇₂ v, u)` in `H^s(T*M ⊗ V₃)` for `u ∈ H^r(V₁)` and
`v ∈ H^r(V₂)`. -/
theorem sobolevCovariantDerivativeCLM_sobolevBilinOfFinrankLtTwoMulL
    (hQ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, E); F₁, V₁⟯) (τ : Cₛ^∞⟮𝓘(ℝ, E); F₂, V₂⟯),
      cov₃.smoothCovariantDerivative ((Q.clmApply σ).clmApply τ) =
        (L.clmApply (cov₁.smoothCovariantDerivative σ)).clmApply τ +
          (R.clmApply (cov₂.smoothCovariantDerivative τ)).clmApply σ)
    (hs : finrank ℝ E < 2 * s) (h : s + 1 ≤ r)
    (u : A₁.sobolevSpace r) (v : A₂.sobolevSpace r) :
    cov₃.sobolevCovariantDerivativeCLM A₃ B₃ h
        (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ A₃ Q (hs.trans (by linarith)) u v) =
      B₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₃ L hs (cov₁.sobolevCovariantDerivativeCLM A₁ B₁ h u)
          (A₂.inclusion ((lt_add_one s).le.trans h) v) +
        B₂.sobolevBilinOfFinrankLtTwoMulL A₁ B₃ R hs (cov₂.sobolevCovariantDerivativeCLM A₂ B₂ h v)
          (A₁.inclusion ((lt_add_one s).le.trans h) u) := by
  have hsr : s ≤ r := (lt_add_one s).le.trans h
  have hr : finrank ℝ E < 2 * r := hs.trans (by linarith)
  -- Both sides are continuous in `(u, v)`, and agree on smooth sections.
  refine congrFun (((A₁.denseRange_ofContMDiffSection r).prodMap
    (A₂.denseRange_ofContMDiffSection r)).equalizer
    (g := fun p : A₁.sobolevSpace r × A₂.sobolevSpace r ↦ cov₃.sobolevCovariantDerivativeCLM A₃ B₃ h
      (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ A₃ Q hr p.1 p.2))
    (h := fun p ↦
      B₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₃ L hs (cov₁.sobolevCovariantDerivativeCLM A₁ B₁ h p.1)
          (A₂.inclusion hsr p.2) +
        B₂.sobolevBilinOfFinrankLtTwoMulL A₁ B₃ R hs
          (cov₂.sobolevCovariantDerivativeCLM A₂ B₂ h p.2) (A₁.inclusion hsr p.1))
    ((cov₃.sobolevCovariantDerivativeCLM A₃ B₃ h).continuous.comp
      (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ A₃ Q hr).continuous₂)
    (((B₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₃ L hs).continuous₂.comp
      ((cov₁.sobolevCovariantDerivativeCLM A₁ B₁ h).continuous.prodMap
        (A₂.inclusion hsr).continuous)).add
      ((B₂.sobolevBilinOfFinrankLtTwoMulL A₁ B₃ R hs).continuous₂.comp
        (((cov₂.sobolevCovariantDerivativeCLM A₂ B₂ h).continuous.prodMap
          (A₁.inclusion hsr).continuous).comp continuous_swap)))
    (funext fun p ↦ ?_)) (u, v)
  obtain ⟨σ, τ⟩ := p
  simp only [Function.comp_apply, Prod.map_apply,
    sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    sobolevCovariantDerivativeCLM_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection, hQ, map_add]

end CovariantDerivative
