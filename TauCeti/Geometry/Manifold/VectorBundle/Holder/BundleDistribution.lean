/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent

/-!
# Hölder sections as distributional sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` over a smooth
manifold without boundary modelled on a finite-dimensional real inner product space `E`, and let
`A` be a finite bundle atlas of `V`, so that `M` is compact. An element `w` of the Hölder space
`C^{k,α}(V)` of `TauCeti.HolderSection A k α` is a continuous section
(`TauCeti.HolderSection.continuous_toSection`). This file sends `w` to the distributional section
`TauCeti.BundleDistribution.ofSection` of its section
(`TauCeti.HolderSection.toBundleDistribution`), which determines `w`
(`TauCeti.HolderSection.toBundleDistribution_injective`), also across different orders, exponents
and atlases (`TauCeti.HolderSection.toBundleDistribution_eq_iff_toSection_eq`), and shows that each
evaluation `w ↦ toBundleDistribution w ψ` at a test `ψ` of the dual-density bundle `V →L |Λ|` is
continuous (`TauCeti.HolderSection.continuous_toBundleDistribution_apply`).

The continuity holds since the evaluation of the distributional section of `w` at `ψ` is bounded
by a multiple of the supremum of the readings of `w` in the charts of `A`
(`TauCeti.FiniteBundleAtlas.exists_abs_ofSection_apply_le`), which is at most `‖w‖`.
-/

public section

noncomputable section

open Bundle
open scoped NNReal Manifold ContDiff

universe u

namespace TauCeti.HolderSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {k : ℕ} {α : ℝ≥0}

variable (A k α) in
/-- **The distributional section of a Hölder section**: an element `w` of `C^{k,α}(V)` acts on the
tests of the dual-density bundle `V →L |Λ|` as the distributional section of its section
`TauCeti.HolderSection.toSection w` (`TauCeti.HolderSection.toBundleDistribution_apply`). -/
def toBundleDistribution : HolderSection A k α →ₗ[ℝ] BundleDistribution 𝓘(ℝ, E) M F V where
  toFun w := BundleDistribution.ofSection 𝓘(ℝ, E) F (toSection w)
  map_add' w w' := by
    rw [map_add]
    exact BundleDistribution.ofSection_add ((continuous_toSection w).locallyIntegrableSection _)
      ((continuous_toSection w').locallyIntegrableSection _)
  map_smul' c w := by
    rw [map_smul, RingHom.id_apply]
    exact BundleDistribution.ofSection_smul _ c

omit [FiniteDimensional ℝ F] in
theorem toBundleDistribution_apply (w : HolderSection A k α) :
    toBundleDistribution A k α w = BundleDistribution.ofSection 𝓘(ℝ, E) F (toSection w) :=
  (rfl)

/-- **Comparing Hölder spaces through distributional sections.** Elements of the Hölder spaces
`C^{k,α}(V)` and `C^{k',α'}(V)` of two finite bundle atlases have the same distributional section
exactly when they have the same underlying section. -/
theorem toBundleDistribution_eq_iff_toSection_eq {A' : FiniteBundleAtlas E M F V} {k' : ℕ}
    {α' : ℝ≥0} {w : HolderSection A k α} {w' : HolderSection A' k' α'} :
    toBundleDistribution A k α w = toBundleDistribution A' k' α' w' ↔
      toSection w = toSection w' := by
  rw [toBundleDistribution_apply, toBundleDistribution_apply]
  exact ⟨fun h ↦ BundleDistribution.ofSection_injective_of_continuous (continuous_toSection w)
    (continuous_toSection w') h, fun h ↦ by rw [h]⟩

/-- **Injectivity.** An element of `C^{k,α}(V)` is determined by its distributional section. -/
theorem toBundleDistribution_injective : Function.Injective (toBundleDistribution A k α) :=
  fun _ _ h ↦ toSection_injective (toBundleDistribution_eq_iff_toSection_eq.1 h)

omit [FiniteDimensional ℝ F] in
/-- **Continuity of the evaluations.** For every test `ψ` of the dual-density bundle, the evaluation
`w ↦ toBundleDistribution w ψ` is continuous on `C^{k,α}(V)`. -/
theorem continuous_toBundleDistribution_apply (ψ : DualDensityTest 𝓘(ℝ, E) M F V) :
    Continuous fun w : HolderSection A k α ↦ toBundleDistribution A k α w ψ := by
  obtain ⟨C, hC⟩ := A.exists_abs_ofSection_apply_le ψ
  let L : HolderSection A k α →ₗ[ℝ] ℝ :=
    { toFun w := toBundleDistribution A k α w ψ
      map_add' w w' := by rw [map_add, add_apply]
      map_smul' c w := by rw [map_smul, smul_apply, RingHom.id_apply] }
  exact AddMonoidHomClass.continuous_of_bound L C fun w ↦ by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, toBundleDistribution_apply, Real.norm_eq_abs]
    exact hC ((continuous_toSection w).locallyIntegrableSection _)
      fun i y hy ↦ norm_coord_toSection_le w i ⟨y, hy⟩

end TauCeti.HolderSection
