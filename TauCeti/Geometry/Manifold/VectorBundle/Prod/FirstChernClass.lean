/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.Determinant
import TauCeti.Topology.VectorBundle.Determinant.Prod

/-!
# The Whitney sum formula for the first Chern class over a surface

Let `M` be a compact Hausdorff `C^n` manifold, `1 ≤ n ≤ ∞`, of real dimension at most two, for
instance a closed surface, orientable or not, and let `E₁` and `E₂` be complex vector bundles over
`M`, of any ranks, whose underlying real bundles are `C^n`. Then

`c₁(E₁ ⊕ E₂) = c₁(E₁) + c₁(E₂)` in `H²(M; ℤ)`

(`TauCeti.firstChernClass_prod_eq_add_of_finrank_le_two`).

The first Chern class of a complex vector bundle is that of its determinant line
(`TauCeti.firstChernClass`, `TauCeti.firstChernClass_detBundle`), and the determinant line of a
direct sum is the tensor product of the determinant lines of the summands,
`det (E₁ ⊕ E₂) ≃ det E₁ ⊗ det E₂` (`TauCeti.DetBundle.prodEquiv`, continuous on total spaces by
`TauCeti.DetBundle.continuous_prodEquiv`). So the formula is the additivity of `c₁` for a tensor
product of lines over a surface (`TauCeti.firstChernClass_tensorProduct_eq_add_of_finrank_le_two`),
applied to `det E₁` and `det E₂`. That theorem needs the two lines to be `C^n` as real bundles,
which they are since `E₁` and `E₂` are (`TauCeti.DetBundle.contMDiffVectorBundle_restrictScalars`).

As for the tensor product, the real structures on the fibres are part of the data: the `C^n`
hypotheses are stated for the real vector bundles `VectorBundle.restrictScalars ℝ ℂ`, as for the
complex bundles on which real Cauchy–Riemann operators act. The orientation of `M` plays no role.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the Whitney product formula for Chern classes).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.3.5 (additivity of the Maslov index of a bundle pair under direct sums, which is the
  first Chern class of the doubled bundle).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

variable {n : ℕ∞ω} {X : Type*} {M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, X) n M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : M → Type} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : M → Type} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]

local instance instVectorBundleRealProdFirstChernClass₁ : VectorBundle ℝ F₁ E₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ E₁

local instance instVectorBundleRealProdFirstChernClass₂ : VectorBundle ℝ F₂ E₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ E₂

/-- **The Whitney sum formula for `c₁` over a surface.** Let `M` be a compact Hausdorff `C^n`
manifold, `1 ≤ n ≤ ∞`, modelled on a real normed space of dimension at most two, and let `E₁` and
`E₂` be complex vector bundles over `M` whose underlying real bundles are `C^n`. Then
`c₁(E₁ ⊕ E₂) = c₁(E₁) + c₁(E₂)`. -/
theorem firstChernClass_prod_eq_add_of_finrank_le_two [ENat.LEInfty n]
    [ContMDiffVectorBundle n F₁ E₁ 𝓘(ℝ, X)] [ContMDiffVectorBundle n F₂ E₂ 𝓘(ℝ, X)]
    (hX : finrank ℝ X ≤ 2) (hn : 1 ≤ n := by norm_num) :
    firstChernClass (F₁ × F₂) (E₁ ×ᵇ E₂) = firstChernClass F₁ E₁ + firstChernClass F₂ E₂ := by
  -- The determinant lines of `E₁` and `E₂` are real-`C^n` complex lines.
  have := DetBundle.contMDiffVectorBundle_restrictScalars (IB := 𝓘(ℝ, X)) (n := n) (F := F₁)
    (E := E₁)
  have := DetBundle.contMDiffVectorBundle_restrictScalars (IB := 𝓘(ℝ, X)) (n := n) (F := F₂)
    (E := E₂)
  -- Their tensor product carries the topology of a finite-dimensional complex vector space.
  let _ (x : M) : TopologicalSpace (DetBundle ℂ F₁ E₁ x ⊗[ℂ] DetBundle ℂ F₂ E₂ x) :=
    moduleTopology ℂ _
  have (x : M) : IsModuleTopology ℂ (DetBundle ℂ F₁ E₁ x ⊗[ℂ] DetBundle ℂ F₂ E₂ x) := ⟨rfl⟩
  -- `det (E₁ ⊕ E₂) ≃ det E₁ ⊗ det E₂`, and `c₁` of a tensor product of lines over a surface is
  -- additive.
  rw [← firstChernClass_detBundle, ← firstChernClass_detBundle (E := E₁),
    ← firstChernClass_detBundle (E := E₂),
    ← firstChernClass_eq_of_fiberwise (DetBundle.continuous_prodEquiv (K := ℂ) (F₁ := F₁)
      (E₁ := E₁) (F₂ := F₂) (E₂ := E₂))]
  exact firstChernClass_tensorProduct_eq_add_of_finrank_le_two (finrank_self ℂ) (finrank_self ℂ)
    hX hn

end TauCeti
