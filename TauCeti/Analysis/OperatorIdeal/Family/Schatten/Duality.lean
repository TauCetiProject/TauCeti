/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.CompletelyBounded
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Norming
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Block
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt

/-!
# Trace duality of maps on Schatten classes

Let `1 ≤ p, q ≤ ∞` be conjugate exponents, `1/p + 1/q = 1`. For a linear map
`T : S₂(E, F) → S₂(E', F')` between Hilbert–Schmidt classes the `S_p` norm
(`TauCeti.schattenMapNorm`) is computed by the bilinear trace pairing `⟨A, B⟩ = Tr (A B)`,

`‖T‖_p = sup { |Tr (T(A) B)| : ‖A‖_p ≤ 1, ‖B‖_q ≤ 1 }`,

with `A` and `B` ranging over Hilbert–Schmidt operators
(`TauCeti.schattenMapNorm_eq_iSup_trace_comp`), or, when `T` is bounded on `S₂`, over finite-rank
operators (`ContinuousLinearMap.schattenMapNorm_eq_iSup_trace_comp_finiteRange`).

**Duality.** Let `T' : S₂(F', E') → S₂(F, E)` be a transpose of `T` for the trace pairing,
`Tr (T(A) B) = Tr (A T'(B))` for all `A` and `B`. Then

* `‖T‖_p = ‖T'‖_q` (`TauCeti.schattenMapNorm_eq_of_trace_comp_eq`);
* `‖T‖_{cb,p} = ‖T'‖_{cb,q}` (`TauCeti.schattenMapCbNorm_eq_of_trace_comp_eq`), because the
  amplification `T'^{(ι)}` is a transpose of `T^{(ι)}`
  (`TauCeti.SchattenClass.trace_amplify_comp_eq`). This rests on the block form of the pairing,
  `Tr (A B) = ∑ᵢ ∑ⱼ Tr (A_{ij} B_{ji})` (`TauCeti.SchattenClass.trace_comp_eq_sum_trace_block`).

The pairing is `Tr (A B)`, not the inner product `Tr (A† B)` of `S₂`: the Hilbert space adjoint of
`T` is a different map.

## References

* V. Lafforgue, M. de la Salle, *Non commutative Lp spaces without the completely bounded
  approximation property*, Duke Math. J. 160 (2011); arXiv 1004.2327v3.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

/-! ### The trace pairing of conjugate Schatten classes -/

namespace SchattenClass

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The product of an operator in `S_p` and an operator in `S_q` is trace class, for conjugate
exponents `p` and `q`. -/
theorem comp_mem_traceClass (A : SchattenClass 𝕜 p E F) (B : SchattenClass 𝕜 q F' E) :
    A.toContinuousLinearMap ∘L B.toContinuousLinearMap ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge F' F).finiteSubmodule :=
  (OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top _).2 <|
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simpa using A.gauge_lt_top.ne) (by simpa using B.gauge_lt_top.ne))
      (nuclearENorm_comp_le_schattenGauge_mul_schattenGauge p q _ _)

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] in
/-- **The trace pairing of Hilbert–Schmidt operators commutes**: `Tr (A B) = Tr (B A)`. -/
theorem trace_comp_comm (A : SchattenClass 𝕜 2 E F) (B : SchattenClass 𝕜 2 F E) :
    (A.toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (B.toContinuousLinearMap ∘L A.toContinuousLinearMap).trace :=
  trace_comp_comm_of_mem_hilbertSchmidt
    (by simpa [schattenGauge_two] using A.gauge_lt_top)
    (by simpa [schattenGauge_two] using B.gauge_lt_top)

/-- **The trace pairing of block matrices.** For `A ∈ S_p(E^ι, F^ι)` and `B ∈ S_q(F^ι, E^ι)` with
conjugate exponents `p` and `q`, `Tr (A B) = ∑ᵢ ∑ⱼ Tr (A_{ij} B_{ji})`. -/
theorem trace_comp_eq_sum_trace_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F))
    (B : SchattenClass 𝕜 q (PiLp 2 fun _ : ι ↦ F) (PiLp 2 fun _ : ι ↦ E)) :
    (A.toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      ∑ i, ∑ j, ((block i j A).toContinuousLinearMap ∘L
        (block j i B).toContinuousLinearMap).trace := by
  rw [trace_eq_sum_trace_piLpEntry (comp_mem_traceClass A B)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piLpEntry_comp, trace_sum _ fun j _ ↦ ?_]
  · simp only [toContinuousLinearMap_block]
  · simpa only [toContinuousLinearMap_block] using
      comp_mem_traceClass (block i j A) (block j i B)

/-- **Amplifications of a transposed pair.** Let `p` and `q` be conjugate exponents. If
`Tr (T(A) B) = Tr (A T'(B))` for all `A ∈ S_p` and `B ∈ S_q`, the same holds for the amplifications
of `T` and `T'`. -/
theorem trace_amplify_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SchattenClass 𝕜 p E F →ₗ[𝕜] SchattenClass 𝕜 p E' F'}
    {T' : SchattenClass 𝕜 q F' E' →ₗ[𝕜] SchattenClass 𝕜 q F E}
    (h : ∀ A B, ((T A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L (T' B).toContinuousLinearMap).trace)
    (A : SchattenClass 𝕜 p (PiLp 2 fun _ : ι ↦ E) (PiLp 2 fun _ : ι ↦ F))
    (B : SchattenClass 𝕜 q (PiLp 2 fun _ : ι ↦ F') (PiLp 2 fun _ : ι ↦ E')) :
    ((amplify ι T A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L (amplify ι T' B).toContinuousLinearMap).trace := by
  simp only [trace_comp_eq_sum_trace_block, block_amplify, h]

end SchattenClass

open SchattenClass

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-! ### The norm of a map through the trace pairing -/

/-- **Norming a Hilbert–Schmidt operator.** For conjugate exponents `p` and `q` and `X ∈ S₂(E, F)`,
`‖X‖_p = sup { |Tr (X B)| : B ∈ S₂(F, E), ‖B‖_q ≤ 1 }`. -/
theorem SchattenClass.schattenGauge_eq_iSup_trace_comp (X : SchattenClass 𝕜 2 E F) :
    schattenGauge p X.toContinuousLinearMap =
      ⨆ (B : SchattenClass 𝕜 2 F E) (_ : schattenGauge q B.toContinuousLinearMap ≤ 1),
        ‖(X.toContinuousLinearMap ∘L B.toContinuousLinearMap).trace‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun B hB ↦
    (enorm_trace_comp_le_schattenGauge_mul_schattenGauge p q _ _).trans
      (mul_le_of_le_one_right' hB))
  rw [ContinuousLinearMap.schattenGauge_eq_iSup_trace_comp p q _ fun _ ↦
    isCompactOperator_of_schattenGauge_lt_top 2 (by simpa using X.gauge_lt_top)]
  refine iSup₂_le fun B hBr ↦ iSup_le fun hB ↦ ?_
  let B' : ContinuousLinearMap.finiteRange 𝕜 F E :=
    ⟨B, (mem_finiteRange_iff_exists_rank_le ..).2 hBr⟩
  refine le_iSup₂_of_le (finiteRankToSchatten 2 B') (by simpa [B'] using hB) ?_
  simp [B']

/-- **The pairing formula.** For conjugate exponents `p` and `q` and a linear map `T` on
Hilbert–Schmidt operators, `‖T‖_p = sup { |Tr (T(A) B)| : ‖A‖_p ≤ 1, ‖B‖_q ≤ 1 }`, over
Hilbert–Schmidt operators `A` and `B`. -/
theorem schattenMapNorm_eq_iSup_trace_comp
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p T =
      ⨆ (A : SchattenClass 𝕜 2 E F) (_ : schattenGauge p A.toContinuousLinearMap ≤ 1)
        (B : SchattenClass 𝕜 2 F' E') (_ : schattenGauge q B.toContinuousLinearMap ≤ 1),
        ‖((T A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace‖ₑ := by
  simp_rw [schattenMapNorm_def, SchattenClass.schattenGauge_eq_iSup_trace_comp p q (T _)]

/-- **The pairing formula on finite-rank operators.** For conjugate exponents `p` and `q` and a
map `T` which is bounded on `S₂`,
`‖T‖_p = sup { |Tr (T(A) B)| : A, B of finite rank, ‖A‖_p ≤ 1, ‖B‖_q ≤ 1 }`. -/
theorem _root_.ContinuousLinearMap.schattenMapNorm_eq_iSup_trace_comp_finiteRange
    (T : SchattenClass 𝕜 2 E F →L[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') =
      ⨆ (A : ContinuousLinearMap.finiteRange 𝕜 E F) (_ : schattenGauge p A.val ≤ 1)
        (B : ContinuousLinearMap.finiteRange 𝕜 F' E') (_ : schattenGauge q B.val ≤ 1),
        ‖((T (finiteRankToSchatten 2 A)).toContinuousLinearMap ∘L B.val).trace‖ₑ := by
  rw [T.schattenMapNorm_eq_iSup_finiteRange]
  refine iSup_congr fun A ↦ iSup_congr fun _ ↦ ?_
  rw [ContinuousLinearMap.schattenGauge_eq_iSup_trace_comp p q _ fun _ ↦
    isCompactOperator_of_schattenGauge_lt_top 2 (by simpa using (T _).gauge_lt_top), iSup_subtype]
  simp only [mem_finiteRange_iff_exists_rank_le]

/-! ### Duality -/

variable {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'}
  {T' : SchattenClass 𝕜 2 F' E' →ₗ[𝕜] SchattenClass 𝕜 2 F E}

/-- **Trace duality.** Let `p` and `q` be conjugate exponents. If `Tr (T(A) B) = Tr (A T'(B))` for
all Hilbert–Schmidt operators `A` and `B`, then `‖T‖_p = ‖T'‖_q`. -/
theorem schattenMapNorm_eq_of_trace_comp_eq
    (h : ∀ A B, ((T A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L (T' B).toContinuousLinearMap).trace) :
    schattenMapNorm p T = schattenMapNorm q T' := by
  have : q.HolderConjugate p := .symm
  rw [schattenMapNorm_eq_iSup_trace_comp p q, schattenMapNorm_eq_iSup_trace_comp q p]
  refine (iSup₂_comm _).trans (iSup_congr fun B ↦ iSup_congr fun _ ↦
    iSup_congr fun A ↦ iSup_congr fun _ ↦ ?_)
  rw [h, SchattenClass.trace_comp_comm]

/-- **Trace duality for completely bounded norms.** Let `p` and `q` be conjugate exponents. If
`Tr (T(A) B) = Tr (A T'(B))` for all Hilbert–Schmidt operators `A` and `B`, then
`‖T‖_{cb,p} = ‖T'‖_{cb,q}`. -/
theorem schattenMapCbNorm_eq_of_trace_comp_eq
    (h : ∀ A B, ((T A).toContinuousLinearMap ∘L B.toContinuousLinearMap).trace =
      (A.toContinuousLinearMap ∘L (T' B).toContinuousLinearMap).trace) :
    schattenMapCbNorm p T = schattenMapCbNorm q T' :=
  eq_of_forall_ge_iff fun c ↦ by
    simp only [schattenMapCbNorm_le_iff,
      schattenMapNorm_eq_of_trace_comp_eq p q (trace_amplify_comp_eq h)]

end TauCeti
