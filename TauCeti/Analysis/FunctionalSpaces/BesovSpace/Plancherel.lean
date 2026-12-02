/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction
import TauCeti.Analysis.Sobolev.BesselPotential.Besov

/-!
# The norm of `B^0_{2,2}` on `L²`, with optimal constants

Let `φ` be a bump function on a finite-dimensional real inner product space `E`, with
inhomogeneous Littlewood–Paley blocks `Δⱼ` and pieces `ψ₀ = φ, ψ₁, ψ₂, …`, and let `H` be a complex
Hilbert space. An `L²` function `f` lies in `B^0_{2,2}`
(`MeasureTheory.Lp.memBesov_zero_two_two`), and its Besov norm is the `ℓ²` norm of
the `L²` norms of its blocks. On `L²` the blocks are the Fourier multipliers with the symbols `ψⱼ`,
so Plancherel's theorem gives

`‖f‖²_{B^0_{2,2}} = ∑ⱼ ‖Δⱼ f‖₂² = ∫ (∑ⱼ ψⱼ ξ ²) ‖𝓕 f ξ‖² dξ`

(`TauCeti.BesovSpace.norm_sq_eq_integral_of_toDistr_eq`). When `φ.rOut ≤ 2 φ.rIn`, as for a bump
equal to `1` on the unit ball and supported in the ball of radius `2`, the sum of squares
`∑ⱼ ψⱼ ξ ²` lies between `1/2` and `1` and takes both values, so

`‖f‖₂² / 2 ≤ ‖f‖²_{B^0_{2,2}} ≤ ‖f‖₂²`,

and neither constant can be improved
(`TauCeti.BesovSpace.isGreatest_mul_norm_sq_le_norm_sq_of_toDistr_eq`,
`TauCeti.BesovSpace.isLeast_norm_sq_le_mul_norm_sq_of_toDistr_eq`). So the norms of `B^0_{2,2}`
and of `L²` are equivalent with the optimal constants `1/√2` and `1`, the constants of the `L²`
Littlewood–Paley square function (`TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction`).
They are not equal: the pieces `ψⱼ` sum to `1`, but their squares do not.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open MeasureTheory TemperedDistribution
open scoped FourierTransform ENNReal SchwartzMap

namespace TauCeti.BesovSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {φ : ContDiffBump (0 : E)}

/-- On `L²` the blocks are the `L²` Fourier multipliers `Pⱼ` with the symbols `ψⱼ`, so the squared
norm of an element of `B^0_{2,2}` with `L²` distribution `f` is `∑ⱼ ‖Pⱼ f‖₂²`. -/
private theorem hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq {u : BesovSpace H φ 0 2 2}
    {f : Lp H 2 (volume : Measure E)} (hu : u.toDistr = f) :
    HasSum (fun j ↦ ‖Lp.fourierMultiplierCLM H
      ((φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).toLp _) f‖ ^ 2) (‖u‖ ^ 2) := by
  have hblock : ∀ j, u.block j = Lp.fourierMultiplierCLM H
      ((φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).toLp _) f := fun j ↦
    Lp.toTemperedDistribution_injective <| by
      simp only [coe_block, hu, littlewoodPaleyBlock_apply]
      exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq f
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) _
  simpa only [zero_mul, Real.rpow_zero, one_mul, hblock] using hasSum_norm_sq u

/-- **Inclusion of `L²` in `B^0_{2,2}`.** Every `f ∈ L²` lies in `B^0_{2,2}`, since
`L² = H^{0,2} = B^0_{2,2}`. -/
theorem _root_.MeasureTheory.Lp.memBesov_zero_two_two (f : Lp H 2 (volume : Measure E))
    (φ : ContDiffBump (0 : E)) : (f : 𝓢'(E, H)).MemBesov φ 0 2 2 :=
  (memBesov_two_two_iff_memSobolev φ).2 (memSobolev_zero_iff.2 ⟨f, rfl⟩)

/-- Every `L²` function is the distribution of an element of `B^0_{2,2}`. -/
private theorem exists_toDistr_eq (φ : ContDiffBump (0 : E)) (f : Lp H 2 (volume : Measure E)) :
    ∃ u : BesovSpace H φ 0 2 2, u.toDistr = f :=
  ⟨(Lp.memBesov_zero_two_two f φ).toBesovSpace, MemBesov.toDistr_toBesovSpace _⟩

/-- A relation between `‖f‖₂` and the squared Besov norm holds for every element of `B^0_{2,2}`
with `L²` distribution `f` exactly when it holds between `‖f‖₂` and `∑ⱼ ‖Pⱼ f‖₂²` for every
`f ∈ L²`. -/
private theorem forall_toDistr_eq_iff (R : ℝ → ℝ → Prop) :
    (∀ (u : BesovSpace H φ 0 2 2) (f : Lp H 2 (volume : Measure E)),
      u.toDistr = f → R ‖f‖ (‖u‖ ^ 2)) ↔
    ∀ f : Lp H 2 (volume : Measure E), R ‖f‖ (∑' j, ‖Lp.fourierMultiplierCLM H
      ((φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).toLp _) f‖ ^ 2) := by
  refine ⟨fun h f ↦ ?_, fun h u f hu ↦ ?_⟩
  · obtain ⟨u, hu⟩ := exists_toDistr_eq φ f
    simpa only [(hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq hu).tsum_eq] using h u f hu
  · simpa only [(hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq hu).tsum_eq] using h f

/-- **Plancherel's identity for `B^0_{2,2}`.** If an element `u` of `B^0_{2,2}` is the `L²`
function `f`, then `‖u‖² = ∫ (∑ⱼ ψⱼ ξ ²) ‖𝓕 f ξ‖² dξ`, where `ψⱼ` are the pieces of the
inhomogeneous Littlewood–Paley partition of `φ`. -/
theorem norm_sq_eq_integral_of_toDistr_eq {u : BesovSpace H φ 0 2 2}
    {f : Lp H 2 (volume : Measure E)} (hu : u.toDistr = f) :
    ‖u‖ ^ 2 = ∫ ξ, (∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) *
      ‖(𝓕 f : Lp H 2 (volume : Measure E)) ξ‖ ^ 2 :=
  (hasSum_norm_fourierMultiplierCLM_sq_of_toDistr_eq hu).unique
    (φ.hasSum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq
      (fun j ↦ (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp) f)

/-- **The optimal lower constant of `L² ⊆ B^0_{2,2}` is `1/√2`.** If `φ.rOut ≤ 2 φ.rIn`, then
`‖f‖₂² / 2 ≤ ‖u‖²` whenever an element `u` of `B^0_{2,2}` is the `L²` function `f`, and no larger
constant works. -/
theorem isGreatest_mul_norm_sq_le_norm_sq_of_toDistr_eq [Nontrivial E] [Nontrivial H]
    (hφ : φ.rOut ≤ 2 * φ.rIn) :
    IsGreatest {c : ℝ | ∀ (u : BesovSpace H φ 0 2 2) (f : Lp H 2 (volume : Measure E)),
      u.toDistr = f → c * ‖f‖ ^ 2 ≤ ‖u‖ ^ 2} 2⁻¹ := by
  convert φ.isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq
    (F := H) hφ (fun j ↦ (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp)
    using 2
  ext c
  exact forall_toDistr_eq_iff fun a b ↦ c * a ^ 2 ≤ b

/-- **The optimal upper constant of `L² ⊆ B^0_{2,2}` is `1`.** If `φ.rOut ≤ 2 φ.rIn`, then
`‖u‖² ≤ ‖f‖₂²` whenever an element `u` of `B^0_{2,2}` is the `L²` function `f`, and no smaller
constant works. -/
theorem isLeast_norm_sq_le_mul_norm_sq_of_toDistr_eq [Nontrivial H] (hφ : φ.rOut ≤ 2 * φ.rIn) :
    IsLeast {C : ℝ | ∀ (u : BesovSpace H φ 0 2 2) (f : Lp H 2 (volume : Measure E)),
      u.toDistr = f → ‖u‖ ^ 2 ≤ C * ‖f‖ ^ 2} 1 := by
  convert φ.isLeast_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq_le_mul_norm_sq
    (F := H) hφ (fun j ↦ (φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume).coeFn_toLp)
    using 2
  ext C
  exact forall_toDistr_eq_iff fun a b ↦ b ≤ C * a ^ 2

end TauCeti.BesovSpace
