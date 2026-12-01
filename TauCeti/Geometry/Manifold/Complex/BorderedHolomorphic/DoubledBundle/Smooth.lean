/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle

/-!
# The smooth sheet swap on the Schottky double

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

/-- The smooth sheet swap is its own inverse. -/
@[simp]
theorem doubleAlongSwapDiffeomorph_symm (C : FiniteRankBundleCore ℂ M) (hC : C.IsRealAlong A)
    (n : ℕ∞ω) : (doubleAlongSwapDiffeomorph C hC n).symm = doubleAlongSwapDiffeomorph C hC n :=
  Diffeomorph.ext fun p ↦ by
    rw [← Diffeomorph.toEquiv_coe_symm, Equiv.symm_apply_eq, Diffeomorph.coe_toEquiv,
      doubleAlongSwapDiffeomorph_apply, doubleAlongSwapDiffeomorph_apply,
      FiniteRankBundleCore.doubleAlongSwap_doubleAlongSwap]

end TauCeti.SchottkyDouble
