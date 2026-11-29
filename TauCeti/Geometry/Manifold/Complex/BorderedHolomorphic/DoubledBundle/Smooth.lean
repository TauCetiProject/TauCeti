/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle.CollarForm
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars.Core

/-!
# The native smooth bundle on the Schottky double

The smooth complex transition maps obtained by the collar construction give a native
`ContMDiffVectorBundle` for the underlying real bundle of the doubled complex core.
The lifted sheet swap is a real smooth involution of the native total space, covering
the sheet swap and acting by conjugation in the fibres.
-/

public noncomputable section

open Bundle CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti.SchottkyDouble

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]

local notation "A" => (borderedInterior M : Set M)ᶜ

attribute [local instance] VectorBundleCore.moduleFiberReal VectorBundleCore.vectorBundleReal

/-- Smoothness of the complex transition functions makes the native real bundle of the
doubled core a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_doubledBundleCore (C : FiniteRankBundleCore ℂ M)
    (hC : C.IsRealAlong A) {n : ℕ∞ω}
    (hD : ∀ i j, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin (doubledBundleCore C hC).rank → ℂ) →L[ℂ]
      (Fin (doubledBundleCore C hC).rank → ℂ)) n
      ((doubledBundleCore C hC).core.coordChange i j)
      ((doubledBundleCore C hC).core.baseSet i ∩ (doubledBundleCore C hC).core.baseSet j)) :
    ContMDiffVectorBundle n (Fin (doubledBundleCore C hC).rank → ℂ)
      (doubledBundleCore C hC).core.Fiber 𝓘(ℝ, ℂ) :=
  (doubledBundleCore C hC).core.contMDiffVectorBundle_real_of_contMDiffOn_coordChange hD

/-- The lifted sheet swap on the double is a real `C^n` diffeomorphism of the native total
space. Its underlying equivalence is the conjugation lift `FiniteRankBundleCore.doubleAlongSwap`. -/
def doubleAlongSwapDiffeomorph (C : FiniteRankBundleCore ℂ M) (hC : C.IsRealAlong A)
    (n : ℕ∞ω) :
    (C.doubleAlong hC).core.TotalSpace ≃ₘ^n⟮
      𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (C.doubleAlong hC).rank → ℂ),
      𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (C.doubleAlong hC).rank → ℂ)⟯
        (C.doubleAlong hC).core.TotalSpace where
  toEquiv := (C.doubleAlongSwap hC).toEquiv
  contMDiff_toFun := contMDiff_doubleAlongSwap C hC
  contMDiff_invFun := by
    change ContMDiff _ _ n ((C.doubleAlongSwap hC).symm : _ → _)
    rw [FiniteRankBundleCore.symm_doubleAlongSwap]
    exact contMDiff_doubleAlongSwap C hC

/-- The smooth sheet swap is the topological conjugation lift on points. -/
@[simp]
theorem doubleAlongSwapDiffeomorph_apply (C : FiniteRankBundleCore ℂ M) (hC : C.IsRealAlong A)
    (n : ℕ∞ω) (p : (C.doubleAlong hC).core.TotalSpace) :
    doubleAlongSwapDiffeomorph C hC n p = C.doubleAlongSwap hC p := by
  unfold doubleAlongSwapDiffeomorph
  rfl

/-- The smooth sheet swap is an involution. -/
theorem doubleAlongSwapDiffeomorph_involutive (C : FiniteRankBundleCore ℂ M)
    (hC : C.IsRealAlong A) (n : ℕ∞ω) :
    Function.Involutive (doubleAlongSwapDiffeomorph C hC n) := by
  intro p
  simp only [doubleAlongSwapDiffeomorph_apply, FiniteRankBundleCore.doubleAlongSwap_doubleAlongSwap]

/-- A bundle pair with `C^n` transitions along a compact boundary has an isomorphic pair whose
double carries a native `C^n` vector bundle structure over the real manifold of the Schottky
double. The isomorphism and its inverse have `C^n` chart expressions, and the isomorphism
commutes with conjugation on the boundary. -/
theorem exists_iso_contMDiffVectorBundle_doubledBundleCore
    [HasGroupoid M borderedHolomorphicGroupoid] [T2Space M] [SecondCountableTopology M]
    (hA : IsCompact A) (C : FiniteRankBundleCore ℂ M) (hC : C.IsRealAlong A) {n : ℕ∞}
    (hg : ∀ i j, ContMDiffOn closedUpperHalfPlaneModel
      𝓘(ℝ, (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ)) n
      (C.core.coordChange i j) (C.core.baseSet i ∩ C.core.baseSet j)) :
    ∃ (G : FiniteRankBundleCore ℂ M) (hG : G.IsRealAlong A) (e : G ≅ C),
      (∀ i j, ContMDiffOn closedUpperHalfPlaneModel
        𝓘(ℝ, (Fin G.rank → ℂ) →L[ℂ] (Fin G.rank → ℂ)) n
        (G.core.coordChange i j) (G.core.baseSet i ∩ G.core.baseSet j)) ∧
      (∀ i k, ContMDiffOn closedUpperHalfPlaneModel
        𝓘(ℝ, (Fin G.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ)) n
        (fun x ↦ G.core.inChartCoordinates C.core i k x (e.hom.fiberMap x))
        (G.core.baseSet i ∩ C.core.baseSet k)) ∧
      (∀ k i, ContMDiffOn closedUpperHalfPlaneModel
        𝓘(ℝ, (Fin C.rank → ℂ) →L[ℂ] (Fin G.rank → ℂ)) n
        (fun x ↦ C.core.inChartCoordinates G.core k i x (e.inv.fiberMap x))
        (C.core.baseSet k ∩ G.core.baseSet i)) ∧
      (∀ a ∈ A, ∀ v, e.hom.fiberMap a (star v) = star (e.hom.fiberMap a v)) ∧
      ContMDiffVectorBundle n (Fin (doubledBundleCore G hG).rank → ℂ)
        (doubledBundleCore G hG).core.Fiber 𝓘(ℝ, ℂ) := by
  obtain ⟨G, hG, e, hGcoord, he, hei, hreal, hD⟩ :=
    exists_iso_contMDiffOn_coordChange_doubledBundleCore hA C hC hg
  exact ⟨G, hG, e, hGcoord, he, hei, hreal, contMDiffVectorBundle_doubledBundleCore G hG hD⟩

end TauCeti.SchottkyDouble
