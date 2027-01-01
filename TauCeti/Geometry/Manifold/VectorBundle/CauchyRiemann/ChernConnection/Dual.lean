/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InnerDerivative

/-!
# Chern connections and the Riesz isomorphism

Let `V` and `U` be Hermitian complex vector bundles over a manifold with an almost complex structure
`j`, with Chern connections `∇ⱽ` and `∇ᵁ` of operators `Dⱽ` and `Dᵁ` (`TauCeti.IsChernConnection`).
Let `ρ x : U x → V x` be a field of surjections with `⟪ρ φ, ρ ψ⟫ = ⟪ψ, φ⟫`, for which the operators
satisfy the product rule for the pairing of `U` and `V`,

`∂bar ⟪ρ φ, s⟫ = ⟪ρ (Dᵁ φ), s⟫ + ⟪ρ φ, Dⱽ s⟫`.

The model is the dual bundle `U = V*` with `ρ` the map sending a functional to the vector which
represents it, for which the pairing is `φ(s) = ⟪ρ φ, s⟫`. Then `ρ` is parallel,
`ρ (∇ᵁ φ) = ∇ⱽ (ρ φ)` (`TauCeti.IsChernConnection.map_riesz`), and the connections satisfy the
product rule `d⟪ρ φ, s⟫ = ⟪ρ (∇ᵁ φ), s⟫ + ⟪ρ φ, ∇ⱽ s⟫`
(`TauCeti.IsChernConnection.mvfderiv_inner_riesz`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle FiberBundle Module Set
open scoped ContDiff Manifold Topology InnerProductSpace

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [IsContMDiffRiemannianBundle I 1 F V] [ContMDiffVectorBundle 1 F V I]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace ℂ K] [IsScalarTower ℝ ℂ K]
  [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [∀ x, InnerProductSpace ℂ (U x)]
  [∀ x, IsScalarTower ℝ ℂ (U x)] [FiberBundle K U] [VectorBundle ℝ K U] [VectorBundle ℂ K U]
  [IsContMDiffRiemannianBundle I 1 K U] [ContMDiffVectorBundle 1 K U I]
  {covV : CovariantDerivative I F V} {covU : CovariantDerivative I K U}
  {DV : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {DU : (Π x : M, U x) → Π x : M, TangentSpace I x →L[ℝ] U x}
  {ρ : Π x : M, U x → V x} {x : M}

/-- **The Riesz isomorphism is parallel for Chern connections.** Let `ρ x : U x → V x` be surjective
maps with `⟪ρ φ, ρ ψ⟫ = ⟪ψ, φ⟫` near `x` which preserve differentiability of sections at `x`. If the
operators satisfy the product rule `∂bar ⟪ρ φ, s⟫ = ⟪ρ (Dᵁ φ), s⟫ + ⟪ρ φ, Dⱽ s⟫` at `x`, then
`ρ (∇ᵁ φ) = ∇ⱽ (ρ φ)` at `x`. -/
theorem IsChernConnection.map_riesz (hU : IsChernConnection j DU covU)
    (hV : IsChernConnection j DV covV)
    (hinner : ∀ᶠ y in 𝓝 x, ∀ φ ψ : U y, ⟪ρ y φ, ρ y ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hsurj : Function.Surjective (ρ x))
    (hρ : ∀ ⦃φ : Π y : M, U y⦄, MDiffAt (T% φ) x → MDiffAt (T% fun y ↦ ρ y (φ y)) x)
    (hD : ∀ ⦃φ : Π y : M, U y⦄ ⦃s : Π y : M, V y⦄, MDiffAt (T% φ) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x, j.dbarFunction (fun y ↦ ⟪ρ y (φ y), s y⟫_ℂ) x v =
        ⟪ρ x (DU φ x v), s x⟫_ℂ + ⟪ρ x (φ x), DV s x v⟫_ℂ)
    {φ : Π y : M, U y} (hφ : MDiffAt (T% φ) x) (v : TangentSpace I x) :
    ρ x (covU φ x v) = covV (fun y ↦ ρ y (φ y)) x v := by
  -- Test against the vectors `ρ ψ`, and extend `ψ` to a section differentiable at `x`.
  refine ext_inner_right ℂ fun w ↦ ?_
  obtain ⟨ψ₀, rfl⟩ := hsurj w
  obtain ⟨ψ, hψ, rfl⟩ : ∃ ψ : Π y : M, U y, MDiffAt (T% ψ) x ∧ ψ x = ψ₀ :=
    ⟨_, mdifferentiableAt_extend I K ψ₀, extend_apply_self ..⟩
  set a : Π y : M, V y := fun y ↦ ρ y (φ y)
  set b : Π y : M, V y := fun y ↦ ρ y (ψ y)
  have ha := hρ hφ
  have hb := hρ hψ
  have hconj : j.delFunction (fun y ↦ ⟪a y, b y⟫_ℂ) x v =
      starRingEnd ℂ (j.dbarFunction (fun y ↦ ⟪b y, a y⟫_ℂ) x v) := by
    rw [← delFunction_conj j (fun y ↦ ⟪b y, a y⟫_ℂ)]
    simp only [inner_conj_symm]
    -- The two functions agree up to unfolding the local definitions of `a` and `b`.
    rfl
  -- The four formulas: `∇ᵁ` and `∇ⱽ` in terms of the metric, and the product rule for the pairing.
  have h₁ := hU.inner_complex_apply hψ hφ v
  have h₂ := hV.inner_complex_apply ha hb v
  have h₃ := hV.mvfderiv_inner_complex ha hb v
  have h₄ := hD hφ hb v
  have h₅ := congrArg (starRingEnd ℂ) (hD hψ ha v)
  have h₆ := DFunLike.congr_fun (j.delFunction_add_dbarFunction (fun y ↦ ⟪a y, b y⟫_ℂ) x) v
  have hev : (fun y ↦ ⟪ψ y, φ y⟫_ℂ) =ᶠ[𝓝 x] fun y ↦ ⟪a y, b y⟫_ℂ :=
    hinner.mono fun y hy ↦ (hy ..).symm
  rw [hev.delFunction_eq] at h₁
  simp only [← hinner.self_of_nhds] at h₁
  rw [map_add, inner_conj_symm, inner_conj_symm] at h₅
  rw [add_apply] at h₆
  linear_combination h₁ + h₂ + h₃ - h₄ + h₅ + h₆ + hconj

/-- **The product rule for the pairing of a Hermitian bundle with its dual.** Under the hypotheses
of `TauCeti.IsChernConnection.map_riesz`, `d⟪ρ φ, s⟫ = ⟪ρ (∇ᵁ φ), s⟫ + ⟪ρ φ, ∇ⱽ s⟫` at `x`. -/
theorem IsChernConnection.mvfderiv_inner_riesz (hU : IsChernConnection j DU covU)
    (hV : IsChernConnection j DV covV)
    (hinner : ∀ᶠ y in 𝓝 x, ∀ φ ψ : U y, ⟪ρ y φ, ρ y ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hsurj : Function.Surjective (ρ x))
    (hρ : ∀ ⦃φ : Π y : M, U y⦄, MDiffAt (T% φ) x → MDiffAt (T% fun y ↦ ρ y (φ y)) x)
    (hD : ∀ ⦃φ : Π y : M, U y⦄ ⦃s : Π y : M, V y⦄, MDiffAt (T% φ) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x, j.dbarFunction (fun y ↦ ⟪ρ y (φ y), s y⟫_ℂ) x v =
        ⟪ρ x (DU φ x v), s x⟫_ℂ + ⟪ρ x (φ x), DV s x v⟫_ℂ)
    {φ : Π y : M, U y} {s : Π y : M, V y} (hφ : MDiffAt (T% φ) x) (hs : MDiffAt (T% s) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ⟪ρ y (φ y), s y⟫_ℂ) x v =
      ⟪ρ x (covU φ x v), s x⟫_ℂ + ⟪ρ x (φ x), covV s x v⟫_ℂ := by
  rw [hU.map_riesz hV hinner hsurj hρ hD hφ, hV.mvfderiv_inner_complex (hρ hφ) hs]

end TauCeti
