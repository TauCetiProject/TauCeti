/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.FormDomain
import TauCeti.Analysis.SpecialFunctions.Gaussian.DerivNorm

/-!
# A check for the form of the free Hamiltonian

For the Gaussian `u = exp (-π x²)` on the line and the mass `m = 1/2`, for which `H₀ = -d²/dx²`, the
form takes the value `‖H₀ ^ (1/2) u‖² = ‖u'‖² = π / √2`. The integral `∫ ξ² ‖𝓕 u ξ‖² dξ` without the
factor `4π²` would be `1 / (4π √2)`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped LineDeriv SchwartzMap

namespace TauCeti.Examples.FreeHamiltonian

/-- The Gaussian `exp (-π x²)` as a Schwartz function on the line. -/
def gaussian : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := Real.pi) (by simpa using Real.pi_pos)

/-- The Gaussian lies in the domain of the square root of the free Hamiltonian. -/
theorem gaussian_mem_domain : gaussian.toLp 2 volume ∈
    ((freeHamiltonian ℂ (1 / 2)).sqrtPosPart (isSelfAdjoint_freeHamiltonian (E := ℝ) _)).domain :=
  IsSelfAdjoint.domain_le_sqrtPosPart_domain _
    (LinearPMap.mem_domain_of_mem_graph (toLp_mem_graph_freeHamiltonian gaussian))

/-- For the Gaussian `u = exp (-π x²)` and `m = 1/2`, `‖H₀ ^ (1/2) u‖² = ‖u'‖² = π / √2`. -/
theorem norm_sq_sqrtPosPart_gaussian :
    ‖(freeHamiltonian ℂ (1 / 2)).sqrtPosPart (isSelfAdjoint_freeHamiltonian (E := ℝ) _)
      ⟨gaussian.toLp 2 volume, gaussian_mem_domain⟩‖ ^ 2 = Real.pi / √2 := by
  have hd : ∀ i : Fin 1, ∂_{OrthonormalBasis.singleton (Fin 1) ℝ i}
      ((gaussian.toLp 2 volume : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
        ((∂_{(1 : ℝ)} gaussian : 𝓢(ℝ, ℂ)).toLp 2 volume : Lp ℂ 2 (volume : Measure ℝ)) := by
    intro i
    rw [OrthonormalBasis.singleton_apply, Lp.toTemperedDistribution_toLp_eq,
      Lp.toTemperedDistribution_toLp_eq, lineDerivOp_toTemperedDistributionCLM_eq]
  rw [norm_sq_sqrtPosPart_freeHamiltonian_eq_sum one_half_pos.le
      (OrthonormalBasis.singleton (Fin 1) ℝ) ⟨gaussian.toLp 2 volume, gaussian_mem_domain⟩
      (d := fun _ ↦ (∂_{(1 : ℝ)} gaussian : 𝓢(ℝ, ℂ)).toLp 2 volume) hd,
    gaussian, norm_toLp_lineDerivOp_one_gaussian_sq]
  simp
  field_simp
  simp

end TauCeti.Examples.FreeHamiltonian
