/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ContinuousMap
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
import TauCeti.Analysis.Normed.Order.Lattice.Complexification.PrincipalIdeal

/-!
# Concavity of complex Banach lattices with finite cotype

For a complex Banach lattice of cotype `q`, the lattice `ℓ^r` sum of the moduli controls
the `ℓ^r` norm of the vectors for every finite `r > q`. The normalized representatives from
`TauCeti.LatticeComplexification.exists_continuousMap_norm_toLp_eq_one` allow us to apply
Pisier domination directly to a complex operator. Thus the phase cotype constant gives
the same multiplier as in the real estimate `TauCeti.LatticePower.norm_toLp_le_of_cot_le`.

At `r = 2q` this bounds the norm of a random sum in terms of its lattice moment, as needed
for the Khintchine–Maurey inequality and contraction of double random sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Corollary 7.2.13 and Theorem 7.2.15, pp. 86–88 (real case), and Theorem 7.5.20.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.LatticeComplexification

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [IsOrderedModule ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Fintype ι] (L : LatticeComplexification E Z)
  {x : ι → Z} {u : E} {ν : Measure ℂ} [IsProbabilityMeasure ν] {q r : ℝ} {C : ℝ≥0}

/-- **Complex lattice concavity from cotype.** If `ν` is supported in the closed unit disc
and `Z` has `ν`-cotype `q` with constant `C`, its `r`-concavity constant for `q < r < ∞` is
at most `q^(1/q) C lorentzEmbeddingConstant q r`. In particular one may take uniform phases. -/
theorem norm_toLp_le_of_cot_le (h : LatticePower (.ofReal r) (fun i ↦ L.modulus (x i)) u)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hC : TypeCotype.cot Z ν (.ofReal q) (.ofReal q) ≤ C) :
    ‖WithLp.toLp (.ofReal r) x‖ ≤ q ^ (1 / q) * C * lorentzEmbeddingConstant q r * ‖u‖ := by
  have hr := ENNReal.one_le_ofReal.mpr (hq.trans hqr.le)
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr⟩
  by_cases hu : u = 0
  · have hx : x = 0 := by
      funext i
      exact L.modulus_eq_zero_iff.mp (le_antisymm
        ((le_abs_self _).trans ((h.abs_le i).trans_eq hu)) (L.modulus_nonneg _))
    simp [hx, hu]
  obtain ⟨K, tK, cK, hK, -, T, f, -, hT, -, -, hf, hfnorm⟩ :=
    L.exists_continuousMap_norm_toLp_eq_one hr h hu
  simpa only [hf, hT, mul_one] using
    T.norm_toLp_le_of_cot_le hν hq hqr hC f (fun t ↦ (hfnorm t).le)

/-- At every exponent at least twice the cotype exponent, the complex lattice concavity
constant is at most three times the cotype constant. -/
theorem norm_toLp_le_three_mul_of_cot_le (h : LatticePower (.ofReal r) (fun i ↦ L.modulus (x i)) u)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hr : 2 * q ≤ r)
    (hC : TypeCotype.cot Z ν (.ofReal q) (.ofReal q) ≤ C) :
    ‖WithLp.toLp (.ofReal r) x‖ ≤ 3 * C * ‖u‖ := by
  refine (L.norm_toLp_le_of_cot_le h hν hq (by linarith) hC).trans ?_
  rw [mul_right_comm _ (C : ℝ)]
  gcongr
  exact rpow_mul_lorentzEmbeddingConstant_le_three hq hr

end TauCeti.LatticeComplexification
