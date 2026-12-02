/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.FormalDegree
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable

/-!
# The formal degree of the holomorphic discrete series

For `n ≥ 2`, the holomorphic discrete series `π_n` of `SL(2, ℝ)` on the weighted Bergman space
`A²_n` has formal degree `d_n = (n - 1) / (4 π)` for the Haar measure of `SL(2, ℝ)` normalized as in
`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R` (hyperbolic area on `ℍ` and mass one on the
stabilizer of `i`): for all `v, w ∈ A²_n`,

`∫ |⟪π_n(g) v, w⟫|² dg = ‖v‖² ‖w‖² / d_n`

(`TauCeti.hasFormalDegree_holomorphicDiscreteSeriesContRepresentation`,
`TauCeti.formalDegree_holomorphicDiscreteSeriesContRepresentation`).

The representation is strongly continuous, unitary and topologically irreducible, the Haar measure
of `SL(2, ℝ)` is invariant under left translation and inversion, and the coefficients against the
kernel vector `K_i` are square integrable
(`TauCeti.lintegral_enorm_inner_discreteSeriesKernelI_sq_eq_div`). Schur orthogonality for
square-integrable representations
(`ContRepresentation.IsTopologicallyIrreducible.exists_hasFormalDegree`) therefore gives a formal
degree, and the relation on `K_i` identifies it as `d_n`.

## Main results

* `TauCeti.hasFormalDegree_holomorphicDiscreteSeriesContRepresentation`: `π_n` has formal degree
  `(n - 1) / (4 π)` for `n ≥ 2`.
* `TauCeti.formalDegree_holomorphicDiscreteSeriesContRepresentation`: its formal degree is
  `(n - 1) / (4 π)`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)` and its formal degree).
-/

public section

open MeasureTheory Matrix.SpecialLinearGroup
open scoped ENNReal Real InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- **The formal degree of the holomorphic discrete series**: for `n ≥ 2`,
`∫ |⟪π_n(g) v, w⟫|² dg = ‖v‖² ‖w‖² / ((n - 1) / (4 π))` for all `v, w ∈ A²_n`. -/
theorem hasFormalDegree_holomorphicDiscreteSeriesContRepresentation (hn : 2 ≤ n) :
    (holomorphicDiscreteSeriesContRepresentation n).HasFormalDegree volume
      ((n - 1) / (4 * π)) := by
  set π' := holomorphicDiscreteSeriesContRepresentation n
  set K := discreteSeriesKernelI n
  have hK (u : discreteSeriesSpace n) : ∫⁻ g, ‖⟪π' g u, K⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (‖K‖ ^ 2 * ‖u‖ ^ 2 / ((n - 1) / (4 * π))) := by
    rw [← lintegral_enorm_inner_discreteSeriesKernelI_sq_eq_div hn u]
    refine lintegral_congr fun g ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm,
      holomorphicDiscreteSeriesContRepresentation_apply]
  have hirr := isTopologicallyIrreducible_holomorphicDiscreteSeriesContRepresentation hn
  obtain ⟨d, hd⟩ :=
    hirr.exists_hasFormalDegree isUnitary_holomorphicDiscreteSeriesContRepresentation
      (fun u ↦ by simpa [π'] using continuous_holomorphicDiscreteSeries_apply u)
      (discreteSeriesKernelI_ne_zero hn) fun u ↦ by
        rw [hK]
        exact ENNReal.ofReal_lt_top
  have hn1 : (0 : ℝ) < (n - 1) / (4 * π) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have hK0 : 0 < ‖K‖ ^ 2 * ‖K‖ ^ 2 := by
    have := norm_pos_iff.2 (discreteSeriesKernelI_ne_zero hn)
    positivity
  have heq := (hd.lintegral_enorm_inner_sq K K).symm.trans (hK K)
  rw [ENNReal.ofReal_eq_ofReal_iff (div_pos hK0 hd.pos).le (div_pos hK0 hn1).le,
    div_eq_div_iff hd.pos.ne' hn1.ne'] at heq
  have hdeq : d = (n - 1) / (4 * π) := mul_left_cancel₀ hK0.ne' heq.symm
  exact hdeq ▸ hd

/-- **The formal degree of the holomorphic discrete series** of weight `n ≥ 2` is
`(n - 1) / (4 π)`. -/
theorem formalDegree_holomorphicDiscreteSeriesContRepresentation (hn : 2 ≤ n) :
    (holomorphicDiscreteSeriesContRepresentation n).formalDegree volume = (n - 1) / (4 * π) :=
  have := (isTopologicallyIrreducible_holomorphicDiscreteSeriesContRepresentation hn).nontrivial
  (hasFormalDegree_holomorphicDiscreteSeriesContRepresentation hn).formalDegree_eq

end TauCeti
