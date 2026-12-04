/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Prod.FirstChernClass

/-!
# The Whitney sum formula for `c₁` of complex structures

Let `V` be a `C^n` real vector bundle over a manifold `B` and `J` a continuous complex structure
on `V` (`TauCeti.Bundle.ContinuousComplexStructure`) which is a `C^n` section of the endomorphism
bundle of `V`. Then the complex vector bundle `J.Fiber`, viewed as a real vector bundle, is a
`C^n` vector bundle (`TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_fiber`).

Over a compact surface, the first Chern class of a complex vector bundle is additive under direct
sums when the underlying real bundles are `C^n`, `n ≥ 1`
(`TauCeti.firstChernClass_prod_eq_add_of_finrank_le_two`). This therefore applies to the complex
vector bundles given by `C^n` complex structures:
`c₁(J₁.Fiber ⊕ J₂.Fiber) = c₁(J₁.Fiber) + c₁(J₂.Fiber)`
(`TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_prod_eq_add_of_finrank_le_two`). This
is the form in which the Whitney sum formula enters the adjunction formula for an embedded
pseudoholomorphic curve `u : Σ → X`: the restriction of `(TX, J)` to the curve is the sum of the
tangent bundle of `Σ` and of the normal bundle with the induced complex structure, both given by
complex structures on real bundles.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_prod_eq_add_of_finrank_le_two`: the
  Whitney sum formula for `c₁` over a surface, for complex vector bundles given by `C^n` complex
  structures.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (complex vector bundles as real vector bundles with a complex structure,
  and the Whitney product formula).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem 2.6.4 (the adjunction formula).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {n : ℕ∞ω} {X : Type*} {M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, X) n M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle n F₁ V₁ 𝓘(ℝ, X)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle n F₂ V₂ 𝓘(ℝ, X)]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ F₁ = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ F₂ = 2 * finrank ℂ G₂)]

/-- **The Whitney sum formula for `c₁` over a surface, for complex structures.** Let `M` be a
compact Hausdorff `C^n` manifold, `1 ≤ n ≤ ∞`, of real dimension at most two, and let `J₁` and
`J₂` be complex structures on `C^n` real vector bundles `V₁` and `V₂` over `M` which are `C^n`
sections of their endomorphism bundles. Then the complex vector bundles they define satisfy
`c₁(J₁.Fiber ⊕ J₂.Fiber) = c₁(J₁.Fiber) + c₁(J₂.Fiber)`. -/
theorem firstChernClass_prod_eq_add_of_finrank_le_two [ENat.LEInfty n]
    (J₁ : ContinuousComplexStructure F₁ V₁) (J₂ : ContinuousComplexStructure F₂ V₂)
    (hJ₁ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F₁ →L[ℝ] F₁)) n fun x ↦
      TotalSpace.mk' (F₁ →L[ℝ] F₁) (E := fun x ↦ V₁ x →L[ℝ] V₁ x) x (J₁ x))
    (hJ₂ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F₂ →L[ℝ] F₂)) n fun x ↦
      TotalSpace.mk' (F₂ →L[ℝ] F₂) (E := fun x ↦ V₂ x →L[ℝ] V₂ x) x (J₂ x))
    (hX : finrank ℝ X ≤ 2) (hn : 1 ≤ n := by norm_num) :
    firstChernClass (G₁ × G₂) (J₁.Fiber ×ᵇ J₂.Fiber) =
      firstChernClass G₁ J₁.Fiber + firstChernClass G₂ J₂.Fiber := by
  have := J₁.contMDiffVectorBundle_fiber G₁ hJ₁
  have := J₂.contMDiffVectorBundle_fiber G₂ hJ₂
  exact TauCeti.firstChernClass_prod_eq_add_of_finrank_le_two hX hn

end TauCeti.Bundle.ContinuousComplexStructure
