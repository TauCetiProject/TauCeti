/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The torsion function of the unit ball as a weak solution

On `ℝ^{n+1}`, the torsion function `u(x) = (1 - ‖x‖²) / (2 (n + 1))` of the unit ball
(`TauCeti.PDE.ballTorsionFunction`) solves `-Δu = 1`. This file records the `H¹` facts about it
that its weak formulation needs. All declarations are in the `TauCeti.PDE` namespace.

* On every bounded open set it is represented by an element of `H¹` whose weak gradient is its
  classical gradient `-x / (n + 1)` (`exists_w1p_value_ae_eq_ballTorsionFunction`).
* The precise representative of the gradient of such an element is `-x / (n + 1)`
  (`eqOn_preciseRepresentative_gradient_ballTorsionFunction`).
* On every open set such an element solves `-Δu = 1` weakly with a scalar datum:
  `∫_Ω ∇u · ∇φ = ∫_Ω φ` for every test function `φ`
  (`energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 6.1.2 (the weak formulation).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- On a bounded open set, the torsion function of the unit ball is represented by an element of
`H¹(Ω)` whose weak gradient is its classical gradient `-x / (n + 1)`. -/
theorem exists_w1p_value_ae_eq_ballTorsionFunction {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ u : W1p volume Ω 2, W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction (Fin (n + 1)) ∧
      W1p.gradient u =ᵐ[volume.restrict Ω] fun x => -((n : ℝ) + 1)⁻¹ • x := by
  simpa [gradient_ballTorsionFunction_eq] using
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) isOpen_univ
      contDiff_ballTorsionFunction.contDiffOn hΩ.isCompact_closure subset_closure (subset_univ _)

/-- The precise representative of the gradient of the torsion function is its classical gradient
`-x / (n + 1)` on the open set. -/
theorem eqOn_preciseRepresentative_gradient_ballTorsionFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction (Fin (n + 1))) :
    EqOn (preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => -((n : ℝ) + 1)⁻¹ • x) Ω := by
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    ((Lp.memLp (W1p.gradient u)).locallyIntegrableOn (by norm_num)) ?_
    (continuous_const_smul _).continuousOn
  simpa [gradient_ballTorsionFunction_eq] using
    W1p.gradient_ae_eq_of_contDiffOn u contDiff_ballTorsionFunction.contDiffOn hu

/-- **The torsion function solves `-Δu = 1` weakly, with a scalar datum.** On every open set `Ω`,
an element of `H¹(Ω)` equal to the torsion function satisfies `∫_Ω ∇u · ∇φ = ∫_Ω φ` for every test
function `φ`. -/
theorem energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction (Fin (n + 1)))
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, φ x := by
  rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul hu,
    contDiff_ballTorsionFunction.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => φ.zero_on_compl hx]
  simp [← integral_neg]

end PDE

end TauCeti
