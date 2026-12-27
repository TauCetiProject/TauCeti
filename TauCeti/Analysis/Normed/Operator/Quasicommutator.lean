/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.Analysis.Calculus.DSlope.Polynomial
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Quasicommutator

/-!
# Continuity and Schur form of the quasicommutator expansion

Between normed spaces, the quasicommutator expansion `T ↦ ∑ₙ cₙ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ` of a
polynomial (`Polynomial.quasicommutatorExpansion`) at a fixed `T` depends continuously on `(A, B)`
in operator norm, since it is a finite sum of products of powers. Combined with lower
semicontinuity of an operator gauge, this passes a bound on the expansion at approximating
operators to the limit.

Over a nontrivially normed field, the symbol of the finite spectral (Schur-multiplier) form of the
expansion is Mathlib's `dslope` of the evaluation map, whose diagonal value is the derivative `q'`.

## Main results

* `Polynomial.continuous_quasicommutatorExpansion`: `(A, B) ↦ q.quasicommutatorExpansion A B T`
  is continuous.
* `Polynomial.quasicommutatorExpansion_sum_smul_sum_smul_eq_dslope`: on combinations
  `∑ᵢ aᵢ Pᵢ`, `∑ⱼ bⱼ Qⱼ` of complete orthogonal families of idempotents, the expansion is
  `T ↦ ∑ᵢⱼ dslope q(aᵢ, bⱼ) Pᵢ T Qⱼ`.
-/

public section

namespace Polynomial

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The quasicommutator expansion of a polynomial at a fixed operator depends continuously on the
pair `(A, B)` in operator norm. -/
theorem continuous_quasicommutatorExpansion (q : 𝕜[X]) (T : E →L[𝕜] F) :
    Continuous fun AB : (F →L[𝕜] F) × (E →L[𝕜] E) ↦ q.quasicommutatorExpansion AB.1 AB.2 T := by
  simp only [quasicommutatorExpansion_apply, Polynomial.sum_def]
  fun_prop

section Schur

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

/-- **Schur form of the quasicommutator expansion with `dslope` symbol.** If `A = ∑ᵢ aᵢ Pᵢ` and
`B = ∑ⱼ bⱼ Qⱼ` for complete orthogonal families of idempotents `P` and `Q`, the expansion of `q`
is the Schur multiplier `T ↦ ∑ᵢⱼ dslope q(aᵢ, bⱼ) Pᵢ T Qⱼ`: the divided difference off the diagonal
and the derivative `q'(aᵢ)` on it. -/
theorem quasicommutatorExpansion_sum_smul_sum_smul_eq_dslope {ι κ : Type*} [Fintype ι]
    [Fintype κ] {P : ι → F →L[𝕜] F} {Q : κ → E →L[𝕜] E} (hP : CompleteOrthogonalIdempotents P)
    (hQ : CompleteOrthogonalIdempotents Q) (a : ι → 𝕜) (b : κ → 𝕜) (q : 𝕜[X])
    (T : E →L[𝕜] F) :
    q.quasicommutatorExpansion (∑ i, a i • P i) (∑ j, b j • Q j) T =
      ∑ i, ∑ j, dslope (fun x ↦ q.eval x) (a i) (b j) • P i ∘L T ∘L Q j := by
  simpa only [dslope_eval_eq_sum] using quasicommutatorExpansion_sum_smul_sum_smul hP hQ a b q T

end Schur

end Polynomial
