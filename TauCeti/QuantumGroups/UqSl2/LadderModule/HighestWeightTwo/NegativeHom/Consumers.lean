/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.NegativeHom.Basic

import Mathlib.Tactic

/-! # Actual native action and coordinates for all negative-character maps -/

public noncomputable section
namespace TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Arbitrary native algebra elements act compatibly with every full coefficient-pair map. -/
theorem coefficient_action (hr : q ^ 2 = -1) (p : ℂ × ℂ)
    (r : UqSl2 q) (v : LadderModule q 2 1) :
    ofCoefficients q hr p (r • v) = r • ofCoefficients q hr p v :=
  (ofCoefficients q hr p).map_smul r v

/-- Both outer basis images and the middle zero are actual native vectors. -/
theorem coefficient_basis_images (hr : q ^ 2 = -1) (p : ℂ × ℂ) :
    ofCoefficients q hr p (LadderModule.basis q 2 1 0) =
        p.1 • LadderModule.basis q 0 (-1) 0 ∧
    ofCoefficients q hr p (LadderModule.basis q 2 1 1) = 0 ∧
    ofCoefficients q hr p (LadderModule.basis q 2 1 2) =
        p.2 • LadderModule.basis q 0 (-1) 0 := by
  simp [ofCoefficients_apply]

/-- The two-parameter equivalence evaluates and reconstructs arbitrary actual native maps. -/
theorem coordinate_reconstruction (hr : q ^ 2 = -1)
    (φ : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    linearEquiv q hr φ = coefficients q φ ∧
    ofCoefficients q hr (linearEquiv q hr φ) = φ := by
  constructor
  · rfl
  · ext v
    exact (apply_eq q φ v).symm

/-- Every postmap is an actual Uq-linear map, with arbitrary native algebra action preserved. -/
theorem postmap_action {M : Type*} [AddCommGroup M] [Module (UqSl2 q) M]
    (hr : q ^ 2 = -1) (p : ℂ × ℂ)
    (f : LadderModule q 0 (-1) →ₗ[UqSl2 q] M) (r : UqSl2 q) (v : LadderModule q 2 1) :
    (f.comp (ofCoefficients q hr p)) (r • v) =
      r • (f.comp (ofCoefficients q hr p)) v :=
  (f.comp (ofCoefficients q hr p)).map_smul r v

/-- Actual Hom coordinates are linear under all scalar and additive combinations. -/
theorem coordinate_linearity (hr : q ^ 2 = -1) (c : ℂ)
    (φ ψ : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    linearEquiv q hr (c • φ + ψ) = c • linearEquiv q hr φ + linearEquiv q hr ψ := by
  rw [map_add, map_smul]

end TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom
