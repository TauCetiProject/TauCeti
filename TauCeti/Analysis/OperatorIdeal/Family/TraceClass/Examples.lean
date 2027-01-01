/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Projection
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Diagonal
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace

/-!
# Diagonal operators and finite-rank projections in the trace class

Two basic examples of the trace-class and Hilbert–Schmidt ideals.

**Diagonal operators.** On `ℓ²(ℕ, 𝕜)`, the diagonal operator with decreasing nonnegative
coefficients `cₙ` is trace class exactly when `∑ cₙ < ∞`
(`lp.diagonalCLM_ofAntitone_mem_traceClass_iff`), and Hilbert–Schmidt exactly when
`∑ cₙ² < ∞` (`lp.diagonalCLM_mem_hilbertSchmidt_iff`).
For `cₙ = 1 / (n + 1)` the second series converges and the first does not, so this diagonal
operator is Hilbert–Schmidt but not trace class: the Hilbert–Schmidt ideal is not contained in
the trace-class ideal.

**Orthogonal projections.** The orthogonal projection onto a subspace of finite dimension `r` has
approximation numbers `1` below `r` and `0` from `r` on, so its trace norm is `r`. Its trace is `r`
as well, as for every bounded projection onto the subspace: such a projection is `ι ∘ p` for the
inclusion `ι` of the subspace and a map `p` with `p ∘ ι = 1`, and `tr (ι ∘ p) = tr (p ∘ ι)`.

## Main results

* `lp.diagonalCLM_one_div_add_one_mem_hilbertSchmidt` and
  `lp.diagonalCLM_one_div_add_one_notMem_traceClass`: the diagonal operator with coefficients
  `1 / (n + 1)` is Hilbert–Schmidt and not trace class.
* `Submodule.nuclearENorm_starProjection` and `ContinuousLinearMap.trace_starProjection`: the
  orthogonal projection onto a subspace of dimension `r` has trace norm `r` and trace `r`.
* `ContinuousLinearMap.trace_of_isProj`: a bounded projection onto a subspace `W`, not necessarily
  orthogonal, has trace `dim W`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Section VI.6.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99, AMS,
  2009, Section 6.3.
-/

public section

open InnerProductSpace TauCeti TauCeti.OperatorIdealFamily
open scoped InnerProductSpace ENNReal NNReal lp

universe u

namespace lp

variable {𝕜 : Type u} [RCLike 𝕜]

/-- **The diagonal operator `diag(1 / (n + 1))` is Hilbert–Schmidt**, since `∑ 1 / (n + 1)² < ∞`. -/
theorem diagonalCLM_one_div_add_one_mem_hilbertSchmidt :
    diagonalCLM (p := 2) (ofAntitone 𝕜 antitone_one_div_add_one) ∈
      ((hilbertSchmidt.{u, u, u} 𝕜).operatorGauge ℓ²(ℕ, 𝕜) ℓ²(ℕ, 𝕜)).finiteSubmodule := by
  rw [diagonalCLM_mem_hilbertSchmidt_iff]
  simp_rw [norm_ofAntitone_apply]
  push_cast
  simpa [inv_pow] using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)

/-- **The diagonal operator `diag(1 / (n + 1))` is not trace class**, since
`∑ 1 / (n + 1) = ∞`. -/
theorem diagonalCLM_one_div_add_one_notMem_traceClass :
    diagonalCLM (p := 2) (ofAntitone 𝕜 antitone_one_div_add_one) ∉
      ((traceClass.{u, u, u} 𝕜).operatorGauge ℓ²(ℕ, 𝕜) ℓ²(ℕ, 𝕜)).finiteSubmodule := by
  rw [diagonalCLM_ofAntitone_mem_traceClass_iff, ← NNReal.summable_coe]
  push_cast
  exact fun h ↦ Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 (by simpa using h))

end lp

namespace Submodule

variable {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U]

/-- **Trace norm of a finite-rank projection.** The orthogonal projection onto a subspace of
finite dimension `r` has nuclear gauge `r`. -/
@[simp]
theorem nuclearENorm_starProjection : U.starProjection.nuclearENorm = Module.finrank 𝕜 U := by
  have h (n : ℕ) : (U.starProjection.singularValue n : ℝ≥0∞) =
      if n ∈ Finset.range (Module.finrank 𝕜 U) then 1 else 0 := by
    simp only [singularValue_starProjection, ← Module.finrank_eq_rank, Nat.cast_lt,
      Finset.mem_range]
    split_ifs <;> simp
  simp_rw [ContinuousLinearMap.nuclearENorm_def, h]
  rw [tsum_eq_sum (s := Finset.range (Module.finrank 𝕜 U)) fun n hn ↦ by simp_all,
    Finset.sum_ite_of_true fun _ hn ↦ hn, Finset.sum_const, Finset.card_range, nsmul_one]

variable [CompleteSpace E]

/-- The orthogonal projection onto a finite-dimensional subspace is trace class. -/
theorem starProjection_mem_traceClass :
    U.starProjection ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule := by
  rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top, nuclearENorm_starProjection]
  exact ENNReal.natCast_ne_top _

end Submodule

namespace ContinuousLinearMap

variable {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **Trace of a bounded projection.** A bounded operator `P` that projects onto a subspace `W`, not
necessarily orthogonally, has trace `dim W`. If `W` has infinite dimension, then `P` is not trace
class and both sides are `0`. -/
theorem trace_of_isProj {W : Submodule 𝕜 E} {P : E →L[𝕜] E} (hP : LinearMap.IsProj W P) :
    P.trace = Module.finrank 𝕜 W := by
  by_cases hW : FiniteDimensional 𝕜 W
  · -- `P` is the inclusion `ι` of `W` after a map `p` with `p ∘ ι = 1`.
    set p : E →L[𝕜] W := P.codRestrict W hP.map_mem
    have hι : W.subtypeL ∈ ((traceClass 𝕜).operatorGauge W E).finiteSubmodule := by
      rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top]
      exact W.subtypeL.nuclearENorm_ne_top_of_rank_le (k := Module.finrank 𝕜 W)
        ((rank_range_le _).trans (Module.finrank_eq_rank 𝕜 W).symm.le)
    have h1 : W.subtypeL ∘L p = P := by ext; simp [p]
    have h2 : p ∘L W.subtypeL = .id 𝕜 W := by ext w; simp [p, hP.map_id _ w.property]
    rw [← h1, ← trace_comp_comm p hι, h2, trace_eq_linearMap_trace]
    simp
  · rw [Module.finrank_of_infinite_dimensional hW, Nat.cast_zero, trace_of_notMem]
    exact fun hT ↦ hW ((isCompactOperator_of_nuclearENorm_ne_top
      ((mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top P).1 hT)).finiteDimensional_of_isProj
        hP)

/-- **Trace of an orthogonal projection.** The orthogonal projection onto a subspace `U` has trace
`dim U`. If `U` has infinite dimension, then it is not trace class and both sides are `0`. -/
@[simp]
theorem trace_starProjection (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    U.starProjection.trace = Module.finrank 𝕜 U :=
  trace_of_isProj ⟨U.starProjection_apply_mem, fun _ ↦ Submodule.starProjection_eq_self_iff.2⟩

end ContinuousLinearMap
