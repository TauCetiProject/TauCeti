/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Eigenspace.Dominant
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Decomposition

/-!
# Spectral bound for a dominant restriction

`Module.End.gelfandRadius_inv_restrict_dominantSubspace_le` bounds the Gelfand radius of
the inverse restriction using the lower bound on eigenvalue moduli in the dominant subspace.
-/

open scoped ENNReal

public section

namespace Module.End

/-- At a positive threshold `α`, the inverse of the restriction to a finite-dimensional
dominant subspace has Gelfand radius at most `α⁻¹`. -/
theorem gelfandRadius_inv_restrict_dominantSubspace_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Module.End ℂ E) {α : ℝ} [FiniteDimensional ℂ (T.dominantSubspace α)]
    (hα : 0 < α) (A : (End ℂ (T.dominantSubspace α))ˣ)
    (hA : (A : End ℂ (T.dominantSubspace α)) =
      T.restrict fun _ hx ↦ mapsTo_dominantSubspace_of_comm (Commute.refl T) α hx) :
    gelfandRadius (toContinuousLinearMap (T.dominantSubspace α)
      (↑A⁻¹ : End ℂ (T.dominantSubspace α))) ≤ α⁻¹ := by
  let U := T.dominantSubspace α
  let e := toContinuousLinearMap (𝕜 := ℂ) U
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ α⁻¹)).mp
  have hs : ENNReal.ofReal (gelfandRadius (e (↑A⁻¹ : End ℂ U))) =
      spectralRadius ℂ (e (↑A⁻¹ : End ℂ U)) :=
    (spectrum.spectralRadius_eq_gelfandRadius _).symm
  rw [hs, spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  have hm : μ ∈ spectrum ℂ (↑A⁻¹ : End ℂ U) := by
    rwa [AlgEquiv.spectrum_eq] at hμ
  have he : HasEigenvalue (T.restrict fun _ hx ↦ mapsTo_dominantSubspace_of_comm
      (Commute.refl T) α hx) μ⁻¹ := by
    rw [← hA, hasEigenvalue_iff_mem_spectrum]
    exact spectrum.inv₀_mem hm
  have hmem : ∀ {hU : ∀ x ∈ T.dominantSubspace α, T x ∈ T.dominantSubspace α},
      HasEigenvalue (T.restrict hU) μ⁻¹ → T.HasEigenvalue μ⁻¹ ∧ α ≤ ‖μ⁻¹‖ := by
    rw [dominantSubspace_eq_iSup]
    exact HasEigenvalue.of_restrict_biSup_maxGenEigenspace (f := T) (s := {z | α ≤ ‖z‖})
  have hb : α ≤ ‖μ⁻¹‖ := (hmem he).2
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [norm_inv, inv_inv] using (inv_anti₀ hα hb)

end Module.End
