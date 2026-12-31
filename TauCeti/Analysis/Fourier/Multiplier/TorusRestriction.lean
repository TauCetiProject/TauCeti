/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Torus.Projection
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import all TauCeti.Analysis.Fourier.Multiplier.TrigonometricSum
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Fourier.Torus.Averaging.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.MeasureTheory.Covering.Affine

/-!
# Restricting Euclidean Fourier multipliers to the torus

Let `m : ℝᵈ → 𝓛(X, Y)` satisfy a Fourier multiplier bound with constant `C` on Bochner `Lᵖ`,
`1 ≤ p < ∞`. At lattice points `k ∈ ℤᵈ` that are Lebesgue points of the tested orbits
`ξ ↦ m ξ x`, the values `m k` act on trigonometric polynomials on the torus `𝕋ᵈ` with the same
constant:

`‖∑ₖ eₖ ⊗ m k xₖ‖_{Lᵖ(𝕋ᵈ; Y)} ≤ C ‖∑ₖ eₖ ⊗ xₖ‖_{Lᵖ(𝕋ᵈ; X)}`

(`TauCeti.FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le`). The symbol
need not be continuous, each lattice point need only be a Lebesgue point for the vector tested
there, and no reflexivity, separability or UMD property of the fibres is assumed. This is the
restriction half of the transference between Euclidean and periodic multipliers.

The same bound holds on any invertible affine image of the integer lattice, written in
period coordinates. In particular choosing the frequency map to be the inverse transpose
of a period basis gives restriction to the dual lattice, without a covolume factor.
The Lebesgue-point hypotheses are imposed in the original Euclidean coordinates; they
are transported through the linear map rather than replaced by continuity assumptions.

The windowed packet estimates are shared with the transference to trigonometric sums with
arbitrary frequencies in `TauCeti.Analysis.Fourier.Multiplier.TrigonometricSum`.

## Implementation notes

The multiplier is tested on the windowed polynomials `x ↦ φ x • P (R • x)`, where `φ` is a
compactly supported smooth window and `R → ∞`. Dilating the symbol by `R⁻¹` turns the output into
a sum of packets `𝐞 ⟪R • k, x⟫ • 𝓕⁻ (η ↦ m (k + R⁻¹ • η) (ψ η • xₖ)) x`, `ψ = 𝓕 φ`, which differ
from `𝐞 ⟪R • k, x⟫ • φ x • m k xₖ` uniformly by the weighted oscillation of the symbol about `k`.
Multiplying by a cutoff that is one on the support of `φ` localizes this error to a set of fixed
measure, and periodic averaging identifies the limits of both sides.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public section

open MeasureTheory Filter Metric
open _root_.UnitAddTorus
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {C : ℝ≥0} {d : Type*} [Fintype d] {m : EuclideanSpace ℝ d → X →L[ℂ] Y}

/-- The Fourier mode `eₖ` evaluated at the projection of `R • x` is the plane wave
`𝐞 ⟪k, R • x⟫`. -/
private theorem mFourier_smul_coe (R : ℝ) (x : EuclideanSpace ℝ d) (k : d → ℤ) :
    mFourier k (fun i ↦ ((R • x) i : UnitAddCircle)) = (𝐞 ⟪latticePoint k, R • x⟫ : ℂ) := by
  rw [← UnitAddTorus.proj_eq_coe, UnitAddTorus.mFourier_proj, real_inner_comm]

/-- **Restriction of Euclidean multipliers to the torus.** Let `m` satisfy a Fourier multiplier
bound with constant `C` on Bochner `Lᵖ(ℝᵈ)`, `1 ≤ p < ∞`. If each lattice point `k ∈ s` is a
Lebesgue point of the orbit `ξ ↦ m ξ (c k)`, with value `m k (c k)`, then the lattice values of
the symbol satisfy the same bound on the trigonometric polynomial `∑ₖ eₖ ⊗ c k` of `Lᵖ(𝕋ᵈ; X)`. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le
    (h : FourierMultiplierBound p m C) (hp : 1 ≤ p) (hp' : p ≠ ∞) (s : Finset (d → ℤ))
    (c : (d → ℤ) → X)
    (hc : ∀ k ∈ s, Tendsto (fun r ↦ ⨍ ξ in ball (latticePoint k) r,
      ‖m ξ (c k) - m (latticePoint k) (c k)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (latticePoint k) (c k)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨ψ, χ, hχ, hχ1, hχψ, hφ⟩ := exists_window_cutoff (V := EuclideanSpace ℝ d) hp0
  have hφp : MemLp (𝓕⁻ (ψ : EuclideanSpace ℝ d → ℂ)) p volume := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ ψ).memLp p hp0 volume
  -- The two trigonometric polynomials, as continuous functions on the torus.
  let P : C(UnitAddTorus d, X) := ⟨fun t ↦ ∑ k ∈ s, mFourier k t • c k, by fun_prop⟩
  let Q : C(UnitAddTorus d, Y) :=
    ⟨fun t ↦ ∑ k ∈ s, mFourier k t • m (latticePoint k) (c k), by fun_prop⟩
  -- Let the scale tend to infinity: periodic averaging identifies both sides, and the
  -- oscillation of the symbol about the lattice points disappears.
  have hδ := tendsto_finsetSum s fun k hk ↦
    tendsto_integral_norm_mul_norm_symbol_sub h.isFourierSymbol ψ (hc k hk)
  rw [Finset.sum_const_zero] at hδ
  have hQ := UnitAddTorus.tendsto_lpNorm_window_smul_periodic hp0 hp' hφp Q
  have hP := UnitAddTorus.tendsto_lpNorm_window_smul_periodic hp0 hp' hφp P
  simp only [Q, P, ContinuousMap.coe_mk] at hQ hP
  have hlim := le_of_tendsto_of_tendsto hQ ((hP.const_mul (C : ℝ)).add
    (hδ.mul_const (lpNorm χ p volume))) ((eventually_gt_atTop 0).mono fun R hR ↦
      by simpa only [mFourier_smul_coe] using
        lpNorm_smul_sum_comp_smul_le h hp ψ hχ hχ1 hχψ s latticePoint c hR)
  simp only [zero_mul, add_zero] at hlim
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [← ofReal_lpNorm (by simpa only [Q, ContinuousMap.coe_mk] using Q.memLp volume ℂ),
    ← ofReal_lpNorm (by simpa only [P, ContinuousMap.coe_mk] using P.memLp volume ℂ),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (by linarith) hφ)

/-- **Restriction to an affine lattice in period coordinates.** Sampling at `A k + b`, where
`A` is any invertible linear frequency map, preserves a Euclidean multiplier bound on finite
torus polynomials. Each sampled point need only be a Lebesgue point on the vector tested there.
For a period basis with matrix `B`, take `A = B⁻ᵀ` and `b = 0` to obtain the dual-lattice bound
with Haar probability in period coordinates. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le
    (h : FourierMultiplierBound p m C) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d) (b : EuclideanSpace ℝ d)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X)
    (hc : ∀ k ∈ s, Tendsto (fun r ↦ ⨍ ξ in ball (A (latticePoint k) + b) r,
      ‖m ξ (c k) - m (A (latticePoint k) + b) (c k)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • m (A (latticePoint k) + b) (c k)) p volume ≤
      C * eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) p volume := by
  apply (h.comp_affine A b).eLpNorm_sum_mFourier_smul_symbol_latticePoint_le hp hp' s c
  intro k hk
  have hmk := h.isFourierSymbol.memLp_top_apply (c k)
  exact A.tendsto_setAverage_ball_norm_sub_comp_affine volume b
    (hmk.locallyIntegrable le_top _) (hc k hk)

end TauCeti
