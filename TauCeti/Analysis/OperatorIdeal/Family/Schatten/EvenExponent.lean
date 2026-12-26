/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Power
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Holder
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
import TauCeti.Data.ENNReal.Holder

/-!
# Schatten norms at even exponents as traces

For `n ≠ 0` and a bounded operator `T : E → F` between Hilbert spaces,

  `‖T‖_{2n}²ⁿ = ‖(T† T)ⁿ‖₁ = Tr (T† T)ⁿ`,

since the approximation numbers of `(T† T)ⁿ` are `aₖ(T)²ⁿ`. The first equality holds in `[0, ∞]`
for every `T`; if `T` is not in `S_{2n}` then `(T† T)ⁿ` is not trace class.

For a finite linear combination `T = ∑ᵢ zᵢ Xᵢ` of operators in `S_{2n}`, multiplying out the power
gives the expansion

  `Tr (T† T)ⁿ = ∑_w (∏ₖ conj z_{iₖ} z_{jₖ}) Tr (X_{i₁}† X_{j₁} ⋯ X_{iₙ}† X_{jₙ})`

over the words `w = ((i₁, j₁), …, (iₙ, jₙ))`. By Hölder's inequality the trace of each word is
at most the product `∏ₖ ‖X_{iₖ}‖_{2n} ‖X_{jₖ}‖_{2n}`. Moment estimates for random sums in Schatten
classes at even exponents reduce to scalar ones in this way.

## Main results

* `ContinuousLinearMap.nuclearENorm_adjoint_comp_self_pow`: `‖(T† T)ⁿ‖₁ = ‖T‖_{2n}²ⁿ` in `[0, ∞]`.
* `ContinuousLinearMap.trace_adjoint_comp_self_pow`: `Tr (T† T)ⁿ = ‖T‖_{2n}²ⁿ`.
* `TauCeti.nuclearENorm_prod_ofFn_adjoint_comp_le`: Hölder's inequality for the words
  `X₁† Y₁ ⋯ Xₙ† Yₙ`.
* `TauCeti.trace_adjoint_comp_self_sum_smul_pow`: the word expansion of the trace.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, 7.1.11–7.1.12, pp. 62–63.
-/

public section

open ContinuousLinearMap TauCeti TauCeti.OperatorIdealFamily
open scoped ComplexConjugate ENNReal InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace ContinuousLinearMap

/-- At the exponent `p = 2n ≠ 0`, the trace norm of `(T† T)ⁿ` is `‖T‖_p²ⁿ`. Both sides may be
infinite. -/
theorem nuclearENorm_adjoint_comp_self_pow (hn : n ≠ 0) (hp : p = (2 * n : ℕ)) (T : E →L[𝕜] F) :
    ((T† ∘L T) ^ n).nuclearENorm = schattenGauge p T ^ (2 * n) := by
  have h := rpow_schattenGauge_of_ne_top p (hp ▸ ENNReal.natCast_ne_top _) T
  simp only [hp ▸ ENNReal.toReal_natCast (2 * n), ENNReal.rpow_natCast] at h
  have hA : IsStarNormal (T† ∘L T) := T.isPositive_adjoint_comp_self.isSelfAdjoint.isStarNormal
  rw [h, nuclearENorm_def]
  refine tsum_congr fun k ↦ ?_
  rw [hA.singularValue_pow hn, singularValue_adjoint_comp_self, ← pow_mul, ENNReal.coe_pow]

/-- **Schatten norms at even exponents are traces**: `Tr (T† T)ⁿ = ‖T‖_p²ⁿ` at the exponent
`p = 2n ≠ 0`. If `T` is not in the Schatten class `S_p`, both sides take the junk value `0`. -/
theorem trace_adjoint_comp_self_pow (hn : n ≠ 0) (hp : p = (2 * n : ℕ)) (T : E →L[𝕜] F) :
    ((T† ∘L T) ^ n).trace = (((schattenGauge p T).toReal ^ (2 * n) : ℝ) : 𝕜) := by
  have hpos : ((T† ∘L T) ^ n).IsPositive := T.isPositive_adjoint_comp_self.pow n
  rw [hpos.trace_eq_toReal_positiveTrace, hpos.positiveTrace_eq_nuclearENorm,
    nuclearENorm_adjoint_comp_self_pow hn hp, ENNReal.toReal_pow]

end ContinuousLinearMap

namespace TauCeti

/-- **Hölder's inequality for words.** At the exponent `p = 2n ≠ 0`, the trace norm of
`X₁† Y₁ ⋯ Xₙ† Yₙ` is at most `∏ₖ ‖Xₖ‖_p ‖Yₖ‖_p`. -/
theorem nuclearENorm_prod_ofFn_adjoint_comp_le (hn : n ≠ 0) (hp : p = (2 * n : ℕ))
    (X Y : Fin n → E →L[𝕜] F) :
    (List.ofFn fun k ↦ (X k)† ∘L Y k).prod.nuclearENorm ≤
      ∏ k, schattenGauge p (X k) * schattenGauge p (Y k) := by
  have : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn⟩
  have : p.HolderTriple p n := by
    have h : p / 2 = n := by
      rw [hp, Nat.cast_mul, Nat.cast_two, mul_comm]
      exact ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top
    exact h ▸ ENNReal.HolderTriple.div_two p
  rw [← schattenGauge_one]
  refine (schattenGauge_prod_ofFn_le hn (fun _ ↦ (n : ℝ≥0∞)) 1 ?_ _).trans
    (Finset.prod_le_prod fun k _ ↦ ?_)
  · simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)]
  · simpa only [schattenGauge_adjoint] using
      schattenGauge_comp_le_schattenGauge_mul_schattenGauge p p n ((X k)†) (Y k)

variable {ι : Type*} [Fintype ι]

/-- The expansion of `(T† T)ⁿ` into words for a finite linear combination `T = ∑ᵢ zᵢ Xᵢ`. -/
private theorem adjoint_comp_self_sum_smul_pow (z : ι → 𝕜) (X : ι → E →L[𝕜] F) (n : ℕ) :
    ((∑ i, z i • X i)† ∘L ∑ i, z i • X i) ^ n =
      ∑ w : Fin n → ι × ι, (∏ k, conj (z (w k).1) * z (w k).2) •
        (List.ofFn fun k ↦ (X (w k).1)† ∘L X (w k).2).prod := by
  have h : (∑ i, z i • X i)† ∘L ∑ i, z i • X i =
      ∑ q : ι × ι, (conj (z q.1) * z q.2) • ((X q.1)† ∘L X q.2) := by
    simp only [map_sum, map_smulₛₗ, finsetSum_comp, comp_finsetSum, smul_comp, comp_smul,
      smul_smul, Fintype.sum_prod_type_right, Finset.smul_sum, mul_comm (z _) (conj _)]
  rw [h, sum_pow_eq_sum_prod_ofFn]
  exact Finset.sum_congr rfl fun w _ ↦
    (MultilinearMap.mkPiAlgebraFin 𝕜 n (E →L[𝕜] E)).map_smul_univ _ _

/-- **Word expansion of the trace.** Let `p = 2n ≠ 0`, let `Xᵢ` be finitely many operators in the
Schatten class `S_p`, and let `T = ∑ᵢ zᵢ Xᵢ`. Then
`Tr (T† T)ⁿ = ∑_w (∏ₖ conj z_{iₖ} z_{jₖ}) Tr (X_{i₁}† X_{j₁} ⋯ X_{iₙ}† X_{jₙ})`, summed over the
words `w = ((i₁, j₁), …, (iₙ, jₙ))`. -/
theorem trace_adjoint_comp_self_sum_smul_pow (hn : n ≠ 0) (hp : p = (2 * n : ℕ)) (z : ι → 𝕜)
    {X : ι → E →L[𝕜] F} (hX : ∀ i, schattenGauge p (X i) ≠ ∞) :
    (((∑ i, z i • X i)† ∘L ∑ i, z i • X i) ^ n).trace =
      ∑ w : Fin n → ι × ι, (∏ k, conj (z (w k).1) * z (w k).2) *
        (List.ofFn fun k ↦ (X (w k).1)† ∘L X (w k).2).prod.trace := by
  -- The words are trace class, so the trace is linear on their span.
  let W (w : Fin n → ι × ι) : ((traceClass 𝕜).operatorGauge E E).Carrier :=
    ⟨(List.ofFn fun k ↦ (X (w k).1)† ∘L X (w k).2).prod, by
      rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top]
      exact ne_top_of_le_ne_top (ENNReal.prod_ne_top fun k _ ↦ ENNReal.mul_ne_top (hX _) (hX _))
        (nuclearENorm_prod_ofFn_adjoint_comp_le hn hp _ _)⟩
  have h := map_sum (traceClassTraceCLM 𝕜 E)
    (fun w ↦ (∏ k, conj (z (w k).1) * z (w k).2) • W w) Finset.univ
  rw [traceClassTraceCLM_apply, ← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum] at h
  simp only [map_smul, OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    traceClassTraceCLM_apply, smul_eq_mul] at h
  rw [adjoint_comp_self_sum_smul_pow]
  exact h

end TauCeti
