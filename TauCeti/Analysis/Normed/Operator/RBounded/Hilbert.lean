/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Kwapien
import TauCeti.Analysis.Normed.Operator.RBounded.GaussianBall

/-!
# Hilbert spaces and R-bounds of the operator ball

Every uniformly bounded family of operators on a Hilbert space is R-bounded, with the same
constant. Conversely, if the closed unit ball of the bounded operators on a Banach space `X` is
R-bounded, then `X` is isomorphic to a Hilbert space.

For a centered coefficient law with finite nonzero second moment, the closed unit ball of the
operators on `X` has finite family bound at the second moments exactly when `X` has type two and
cotype two (`MeasureTheory.MemLp.familyBound_closedBall_self_two_lt_top_iff`). Kwapień's theorem
turns this into the characterization of Hilbert spaces, for signs or phases
(`TauCeti.RBounded.unit_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv`) and for
standard Gaussian coefficients
(`TauCeti.RBounded.gaussian_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv`).
In the Gaussian case the distortion `‖e‖ ‖e⁻¹‖` of the isomorphism `e` is at most the family bound
of the ball (`TauCeti.RBounded.exists_hilbert_equiv_of_gaussian_familyBound_closedBall`).

## References

* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972), 583–595.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6, pp. 234–237.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

universe u

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {ν : Measure 𝕜}

/-- **Hilbert spaces through R-bounded operator balls.** For sign or phase coefficients, the
closed unit ball of the bounded operators on a Banach space `X` is R-bounded if and only if `X` is
isomorphic to a Hilbert space. -/
theorem unit_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv [CompleteSpace X]
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) < ∞ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  rw [(hν.memLp_id 2).familyBound_closedBall_self_two_lt_top_iff hν.integral_id
    (by simp [hν.eLpNorm_id two_ne_zero]), lt_top_iff_ne_top, lt_top_iff_ne_top]
  exact TypeCotype.unit_type_two_and_cotype_two_iff_exists_hilbert_equiv hν

/-- **Hilbert spaces through Gaussian-bounded operator balls.** For standard Gaussian
coefficients, the closed unit ball of the bounded operators on a Banach space `X` has finite
family bound if and only if `X` is isomorphic to a Hilbert space. -/
theorem gaussian_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv
    [CompleteSpace X] (hν : IsStandardGaussianLaw ν) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) < ∞ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  have := hν.isProbabilityMeasure
  rw [(hν.memLp_id ENNReal.ofNat_ne_top).familyBound_closedBall_self_two_lt_top_iff hν.integral_id
    (by simp [hν.eLpNorm_id_two]), lt_top_iff_ne_top, lt_top_iff_ne_top]
  exact TypeCotype.gaussian_type_two_and_cotype_two_iff_exists_hilbert_equiv hν

/-- **Kwapień's isomorphism with the constant of the operator ball.** If the closed unit ball of
the bounded operators on a Banach space `X` has finite Gaussian family bound `C`, then `X` is
isomorphic to a Hilbert space with distortion `‖e‖ ‖e⁻¹‖` at most `C`. -/
theorem exists_hilbert_equiv_of_gaussian_familyBound_closedBall [CompleteSpace X]
    (hν : IsStandardGaussianLaw ν)
    (h : familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) ≠ ∞) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H) (e : X ≃L[𝕜] H),
      ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤
        familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) := by
  have := hν.isProbabilityMeasure
  obtain ⟨hτ, hc⟩ := ((hν.memLp_id ENNReal.ofNat_ne_top).familyBound_closedBall_self_two_lt_top_iff
    hν.integral_id (by simp [hν.eLpNorm_id_two])).1 h.lt_top
  rw [familyBound_closedBall hν]
  exact TypeCotype.exists_hilbert_equiv_of_gaussian_type_two_of_cotype_two hν hτ.ne hc.ne

end TauCeti.RBounded
