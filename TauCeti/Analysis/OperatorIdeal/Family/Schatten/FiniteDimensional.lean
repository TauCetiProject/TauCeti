/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Schatten gauges in finite dimension

Between finite-dimensional inner product spaces the approximation numbers of an operator are its
singular values, so the extended Schatten gauge `TauCeti.schattenGauge` of the scale of operator
ideals is the Schatten seminorm `TauCeti.UnitarilyInvariantSeminorm.schatten` of the singular
values (`TauCeti.schattenGauge_eq_ofReal_schatten`), for every exponent `1 ≤ p ≤ ∞`. In particular
it is finite; more generally every operator into a finite-dimensional space belongs to every
Schatten class (`TauCeti.mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional`). The
entries of a matrix are bounded by each of its Schatten seminorms (`Matrix.norm_apply_le_schatten`).

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

open Module
open scoped ENNReal

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every operator into a finite-dimensional space belongs to every Schatten class. -/
theorem mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional [FiniteDimensional 𝕜 F]
    (X : E →L[𝕜] F) : X ∈ (schattenOperatorGauge p E F).finiteSubmodule :=
  mem_finiteSubmodule_schattenOperatorGauge_of_rank_le p (k := finrank 𝕜 F) <| by
    rw [finrank_eq_rank]
    exact LinearMap.rank_le_range _

/-- **The extended Schatten gauge in finite dimension** is the Schatten seminorm, the `ℓᵖ` norm of
the singular values. -/
theorem schattenGauge_eq_ofReal_schatten [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (X : E →L[𝕜] F) :
    schattenGauge p X =
      ENNReal.ofReal (UnitarilyInvariantSeminorm.schatten 𝕜 E F p (X : E →ₗ[𝕜] F)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have hX : IsCompactOperator X :=
      (schattenGauge_top_lt_top_iff X).1 (by
        simpa using OperatorGauge.mem_finiteSubmodule.1
          (mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional ∞ X))
    rw [schattenGauge_top_of_isCompactOperator hX, UnitarilyInvariantSeminorm.schatten_top,
      UnitarilyInvariantSeminorm.opNorm_apply, ← ofReal_norm]
    congr 2
  have hp0 : p.toReal ≠ 0 := (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp).ne'
  have hzero (n : ℕ) (hn : n ∉ (X : E →ₗ[𝕜] F).singularValues.support) :
      (X.singularValue n : ℝ) ^ p.toReal = 0 := by
    rw [X.singularValue_eq_linearMap_singularValues, Finsupp.notMem_support_iff.1 hn,
      Real.zero_rpow hp0]
  rw [schattenGauge_eq_ofReal_tsum p hp (summable_of_ne_finset_zero hzero),
    UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp, tsum_eq_sum hzero, Finsupp.sum]
  simp only [X.singularValue_eq_linearMap_singularValues]

/-- The entries of a matrix are bounded by its Schatten norms. -/
theorem _root_.Matrix.norm_apply_le_schatten {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ 𝕜) (i : ι) (j : κ) :
    ‖A i j‖ ≤ UnitarilyInvariantSeminorm.schatten 𝕜 _ _ p (Matrix.toEuclideanLin A) := by
  refine le_trans ?_ (UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply p _)
  rw [UnitarilyInvariantSeminorm.opNorm_apply]
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm
    (EuclideanSpace.single j 1)
  refine le_trans ?_ (h.trans_eq (by simp))
  simpa using PiLp.norm_apply_le (Matrix.toEuclideanLin A (EuclideanSpace.single j 1)) i

end TauCeti
