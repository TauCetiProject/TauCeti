/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.Analysis.Matrix.BlockFractionalLinear

/-!
# Continuity and holomorphy of the action on the Siegel upper half space

A real block matrix `M = [[A, B], [C, D]]` acts on complex `g × g` matrices by
`M · Ω = (A Ω + B) (C Ω + D)⁻¹` (`TauCeti.siegelAction`), with automorphy factor `C Ω + D`
(`TauCeti.siegelFactor`). This file proves the regularity of these maps that the slash operators
of Siegel modular forms rest on.

* **Holomorphy.** For the entrywise sup norm on matrices (`Matrix.Norms.Elementwise`), the
  automorphy factor `Ω ↦ C Ω + D` is analytic everywhere (`TauCeti.analyticAt_siegelFactor`), and
  the action `Ω ↦ M · Ω` is analytic at every `Ω` where `C Ω + D` is invertible
  (`TauCeti.analyticAt_siegelAction`). For a symplectic similitude `M` with nonzero multiplier this
  covers the whole Siegel space (`TauCeti.analyticOnNhd_siegelAction`).
* **Continuity.** The action map `(M, Ω) ↦ M · Ω` is jointly continuous wherever the automorphy
  factor is invertible (`ContinuousAt.siegelAction`). Hence the actions of `GSp⁺_{2g}(ℝ)`, of
  `Sp_{2g}(ℝ)` and of `Sp_{2g}(ℤ)` on the Siegel upper half space are continuous, as
  `ContinuousSMul` instances.

These are the genus-`g` analogues of the holomorphy and continuity of the Möbius action on the
upper half plane (Mathlib's `UpperHalfPlane.instContinuousSMulGL2R` for the continuity).

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §1.
-/

public section

open Matrix

open scoped Matrix.Norms.Elementwise

namespace TauCeti

variable {g : ℕ}

/-! ### Holomorphy -/

/-- The automorphy factor `Ω ↦ C Ω + D` of a real block matrix is analytic at every complex
`g × g` matrix. -/
theorem analyticAt_siegelFactor (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) : AnalyticAt ℂ (siegelFactor M) Ω := by
  simp_rw [funext (siegelFactor_eq_blockDenom M)]
  exact AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
    AnalyticAt.matrix_blockDenom (G := fun _ ↦ M.map ((↑) : ℝ → ℂ)) (fun _ _ ↦ analyticAt_const)
      (fun k l ↦ (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ k l)).analyticAt Ω) i j

/-- The action `Ω ↦ (A Ω + B) (C Ω + D)⁻¹` of a real block matrix is analytic at every complex
`g × g` matrix at which the automorphy factor `C Ω + D` is invertible. -/
theorem analyticAt_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (siegelFactor M Ω).det) :
    AnalyticAt ℂ (siegelAction M) Ω := by
  rw [siegelFactor_eq_blockDenom] at h
  simp_rw [funext (siegelAction_eq_blockFractionalLinear M)]
  exact AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
    AnalyticAt.matrix_blockFractionalLinear (G := fun _ ↦ M.map ((↑) : ℝ → ℂ))
      (fun _ _ ↦ analyticAt_const)
      (fun k l ↦ (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ k l)).analyticAt Ω)
      h.ne_zero i j

/-- **Holomorphy of the action.** A symplectic similitude `M`, with `Mᵀ J M = μ J` and `μ ≠ 0`,
acts analytically on a neighbourhood of every point of the Siegel upper half space. -/
theorem analyticOnNhd_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {μ : ℝ}
    (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : μ ≠ 0) :
    AnalyticOnNhd ℂ (siegelAction M) (SiegelUpperHalfSpace g) := fun _ hΩ ↦
  analyticAt_siegelAction (isUnit_det_siegelFactor hM hμ hΩ)

end TauCeti

/-! ### Continuity -/

open TauCeti in
/-- **Joint continuity of the action.** If a real block matrix `M y` and a complex matrix `Ω y`
depend continuously on a parameter `y`, then `M y · Ω y` is continuous at every parameter where
the automorphy factor `C Ω + D` is invertible. -/
theorem ContinuousAt.siegelAction {X : Type*} [TopologicalSpace X] {g : ℕ}
    {M : X → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Ω : X → Matrix (Fin g) (Fin g) ℂ} {x : X}
    (hM : ContinuousAt M x) (hΩ : ContinuousAt Ω x) (h : IsUnit (siegelFactor (M x) (Ω x)).det) :
    ContinuousAt (fun y ↦ siegelAction (M y) (Ω y)) x := by
  rw [siegelFactor_eq_blockDenom] at h
  simp_rw [siegelAction_eq_blockFractionalLinear]
  have hM' : ContinuousAt (fun y ↦ (M y).map ((↑) : ℝ → ℂ)) x :=
    (continuous_id.matrix_map Complex.continuous_ofReal).continuousAt.comp hM
  exact hM'.matrix_blockFractionalLinear hΩ h.ne_zero

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-- The action of `GSp⁺_{2g}(ℝ)` on the Siegel upper half space is jointly continuous. -/
instance : ContinuousSMul (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g) where
  continuous_smul := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p ↦ ?_)
    simp only [Function.comp_def, coe_smul]
    exact ContinuousAt.siegelAction
      (Units.continuous_val.comp continuous_subtypeVal).continuousAt.fst'
      (continuous_subtypeVal.comp continuous_snd).continuousAt
      (SiegelUpperHalfSpace.isUnit_det_siegelFactor p.1 p.2)

/-- The action of `Sp_{2g}(ℝ)` on the Siegel upper half space is jointly continuous. -/
instance : ContinuousSMul (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) where
  continuous_smul := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p ↦ ?_)
    simp only [Function.comp_def, coe_GLSymplectic_smul]
    exact ContinuousAt.siegelAction
      (Units.continuous_val.comp continuous_subtypeVal).continuousAt.fst'
      (continuous_subtypeVal.comp continuous_snd).continuousAt
      (SiegelUpperHalfSpace.isUnit_det_siegelFactor
        (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) p.1) p.2)

/-- The action of `Sp_{2g}(ℤ)` on the Siegel upper half space is jointly continuous. -/
instance : ContinuousSMul (symplecticGroup (Fin g) ℤ) (SiegelUpperHalfSpace g) where
  continuous_smul := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p ↦ ?_)
    simp only [Function.comp_def, val_smul]
    have hM : ((p.1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map ((↑) : ℤ → ℝ))ᵀ *
        J (Fin g) ℝ * (p.1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map ((↑) : ℤ → ℝ) =
          (1 : ℝ) • J (Fin g) ℝ := by
      rw [one_smul]
      exact SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem p.1.property (Int.castRingHom ℝ))
    exact ContinuousAt.siegelAction
      ((continuous_subtypeVal.comp continuous_fst).matrix_map
        continuous_of_discreteTopology).continuousAt
      (continuous_subtypeVal.comp continuous_snd).continuousAt
      (isUnit_det_siegelFactor hM one_ne_zero p.2.property)

end TauCeti.SiegelUpperHalfSpace
