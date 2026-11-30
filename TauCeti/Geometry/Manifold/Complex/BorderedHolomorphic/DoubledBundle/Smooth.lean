/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars.Core

/-!
# The native smooth bundle on the Schottky double

Real-smooth complex transition maps give a native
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

/-- Smoothness of the complex transition functions makes the native real bundle of the
doubled core a `C^n` vector bundle. -/
theorem contMDiffVectorBundle_doubledBundleCore (C : FiniteRankBundleCore ℂ M)
    (hC : C.IsRealAlong A) {n : ℕ∞ω}
    (hD : ∀ i j, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin (doubledBundleCore C hC).rank → ℂ) →L[ℂ]
      (Fin (doubledBundleCore C hC).rank → ℂ)) n
      ((doubledBundleCore C hC).core.coordChange i j)
      ((doubledBundleCore C hC).core.baseSet i ∩ (doubledBundleCore C hC).core.baseSet j)) :
    letI := (doubledBundleCore C hC).core.moduleFiberRestrictScalars ℝ
    letI := (doubledBundleCore C hC).core.vectorBundleRestrictScalars ℝ
    ContMDiffVectorBundle n (Fin (doubledBundleCore C hC).rank → ℂ)
      (doubledBundleCore C hC).core.Fiber 𝓘(ℝ, ℂ) :=
  (doubledBundleCore C hC).core.contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange
    ℝ hD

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
    rw [Homeomorph.coe_symm_toEquiv, FiniteRankBundleCore.symm_doubleAlongSwap]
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

end TauCeti.SchottkyDouble
