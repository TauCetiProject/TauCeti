/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
public import TauCeti.Analysis.Sobolev.BesselPotential.PlaneShear

/-!
# Shears of the plane on the Besov space `B¹_{2,2}`

Pullback along a diffeomorphism `Φ` of `ℝⁿ` such that `Φ` and `Φ⁻¹` have bounded derivatives of
every positive order is a bounded operator on every Besov space `B^s_{p,q}`
(`TauCeti.BesovSpace.compCLE`). The bounds on the derivatives cannot be replaced by a bound on the
Jacobian determinant alone. For `g : ℝ → ℝ` of temperate growth with `|g'(x)| → ∞` as `x → ∞`, the
shear `(x, y) ↦ (x, y + g x)` of the plane preserves Lebesgue measure, but precomposition with it
admits no bound for the `B¹_{2,2}` norm on Schwartz functions
(`TauCeti.not_exists_norm_toBesovSpaceCLM_one_compPlaneShearCLM_le`), for instance for the cubic
shear `(x, y) ↦ (x, y + x³)`
(`TauCeti.not_exists_norm_toBesovSpaceCLM_one_compPlaneShearCLM_cube_le`).

This is the corresponding statement for the Sobolev space `H¹`
(`TauCeti.not_exists_norm_toBesselPotentialSpaceCLM_one_compPlaneShearCLM_le`), transported along
the identification `B^s_{2,2} = H^{s,2}` with equivalent norms
(`TauCeti.BesovSpace.besselPotentialSpaceEquiv`), which holds for every bump function defining the
Littlewood–Paley blocks.

## Main results

* `TauCeti.not_exists_norm_toBesovSpaceCLM_one_compPlaneShearCLM_le`: on Schwartz functions,
  precomposition with the shear admits no `B¹_{2,2}` norm bound when `|g'| → ∞` at `+∞`.
* `TauCeti.not_exists_norm_toBesovSpaceCLM_one_compPlaneShearCLM_cube_le`: the case of the cubic
  shear.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §6.4
  (pullback of Besov spaces along diffeomorphisms with bounded derivatives).
-/

public section

noncomputable section

open Filter
open scoped SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {g : ℝ → ℝ}

/-- A linear map of Schwartz functions bounded for the `B^s_{2,2}` norm is bounded for the
`H^{s,2}` norm. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_le (s : ℝ)
    (T : 𝓢(EuclideanSpace ℝ (Fin 2), F) → 𝓢(EuclideanSpace ℝ (Fin 2), F))
    (hT : ∃ C, ∀ u, ‖SchwartzMap.toBesovSpaceCLM F φ s 2 2 (T u)‖ ≤
      C * ‖SchwartzMap.toBesovSpaceCLM F φ s 2 2 u‖) :
    ∃ C, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (T u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  obtain ⟨C, hC⟩ := hT
  set e := BesovSpace.besselPotentialSpaceEquiv F φ s
  set B := SchwartzMap.toBesovSpaceCLM F φ s 2 2
  set H := SchwartzMap.toBesselPotentialSpaceCLM (E := EuclideanSpace ℝ (Fin 2)) (F := F) s 2
  refine ⟨‖e.toContinuousLinearMap‖ * max C 0 * ‖e.symm.toContinuousLinearMap‖, fun u ↦ ?_⟩
  calc ‖H (T u)‖ = ‖e (B (T u))‖ := by rw [SchwartzMap.besselPotentialSpaceEquiv_toBesovSpaceCLM]
    _ ≤ ‖e.toContinuousLinearMap‖ * ‖B (T u)‖ := e.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.toContinuousLinearMap‖ * (max C 0 * ‖B u‖) := by
        gcongr
        exact (hC u).trans (by gcongr; exact le_max_left C 0)
    _ = ‖e.toContinuousLinearMap‖ * (max C 0 * ‖e.symm (H u)‖) := by
        rw [SchwartzMap.besselPotentialSpaceEquiv_symm_toBesselPotentialSpaceCLM]
    _ ≤ ‖e.toContinuousLinearMap‖ * (max C 0 * (‖e.symm.toContinuousLinearMap‖ * ‖H u‖)) := by
        gcongr
        exact e.symm.toContinuousLinearMap.le_opNorm _
    _ = _ := by ring

variable [Nontrivial F]

/-- **The shear admits no `B¹_{2,2}` norm bound** when `|g'(x)| → ∞` as `x → ∞`: no constant `C`
satisfies `‖u ∘ Φ‖_{B¹_{2,2}} ≤ C ‖u‖_{B¹_{2,2}}` for all Schwartz functions `u`, where
`Φ (x, y) = (x, y + g x)`, although `Φ` preserves Lebesgue measure. -/
theorem not_exists_norm_toBesovSpaceCLM_one_compPlaneShearCLM_le (hg : g.HasTemperateGrowth)
    (hg' : Tendsto (fun x ↦ |deriv g x|) atTop atTop) :
    ¬ ∃ C, ∀ u : 𝓢(EuclideanSpace ℝ (Fin 2), F),
      ‖SchwartzMap.toBesovSpaceCLM F φ 1 2 2 (compPlaneShearCLM ℂ g hg u)‖ ≤
        C * ‖SchwartzMap.toBesovSpaceCLM F φ 1 2 2 u‖ := fun h ↦
  not_exists_norm_toBesselPotentialSpaceCLM_one_compPlaneShearCLM_le hg hg'
    (exists_norm_toBesselPotentialSpaceCLM_le φ 1 _ h)

/-- **The cubic shear `(x, y) ↦ (x, y + x³)` admits no `B¹_{2,2}` norm bound** on Schwartz
functions, although it preserves Lebesgue measure: its derivative `3x²` is unbounded. -/
theorem not_exists_norm_toBesovSpaceCLM_one_compPlaneShearCLM_cube_le :
    ¬ ∃ C, ∀ u : 𝓢(EuclideanSpace ℝ (Fin 2), F),
      ‖SchwartzMap.toBesovSpaceCLM F φ 1 2 2
          (compPlaneShearCLM ℂ (· ^ 3) (by fun_prop) u)‖ ≤
        C * ‖SchwartzMap.toBesovSpaceCLM F φ 1 2 2 u‖ := fun h ↦
  not_exists_norm_toBesselPotentialSpaceCLM_one_compPlaneShearCLM_cube_le
    (exists_norm_toBesselPotentialSpaceCLM_le φ 1 _ h)

end TauCeti
