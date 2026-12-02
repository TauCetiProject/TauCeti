/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Compression
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# Norming the trace norm and the operator norm by finite-rank operators

For a bounded operator `X : F →L[𝕜] E` between Hilbert spaces, the trace pairing
`B ↦ Tr (X B)` with finite-rank operators `B : E →L[𝕜] F` recovers the extended trace norm and the
operator norm:

* `‖X‖₁ = sup { |Tr (X B)| : B of finite rank, ‖B‖ ≤ 1 }` in `[0, ∞]`
  (`TauCeti.nuclearENorm_eq_iSup_trace_comp`), where both sides are `∞` when `X` is not
  trace class;
* `‖X‖ = sup { |Tr (X B)| : B of finite rank, ‖B‖₁ ≤ 1 }`
  (`TauCeti.enorm_eq_iSup_trace_comp`).

The upper bounds are `|Tr Y| ≤ ‖Y‖₁` with the ideal bounds `‖X B‖₁ ≤ ‖X‖₁ ‖B‖` and
`‖X B‖₁ ≤ ‖X‖ ‖B‖₁` (`TauCeti.enorm_trace_comp_le_nuclearENorm_mul`,
`TauCeti.enorm_trace_comp_le_mul_nuclearENorm`). For the operator norm the rank-one operators
`x ⊗ v*` with `‖x‖ < 1` and `v = X x / ‖X x‖` give `Tr (X (x ⊗ v*)) = ‖X x‖`, so rank-one `B`
already suffice. For the trace norm, a compact `T` has a Schmidt decomposition
`T = Σᵢ σᵢ fᵢ ⊗ eᵢ*`, and the partial isometries `Σ_{i ∈ s} eᵢ ⊗ fᵢ*` over finite sets `s` have
norm at most `1` (`Orthonormal.norm_sum_rankOne_le_one`) and pair with `T` to `Σ_{i ∈ s} σᵢ`,
whose supremum bounds `‖T‖₁` (`TauCeti.nuclearENorm_le_iSup_trace_comp_of_isCompactOperator`).
A general `X` is reduced to its compressions `X P` by the projections `P` onto
finite-dimensional subspaces, by the lower semicontinuity bound `‖X‖₁ ≤ liminf ‖X P‖₁`
(`TauCeti.schattenGauge_le_liminf_schattenGauge_of_tendsto`), using `Tr ((X P) B) = Tr (X (P B))`.

## Main results

* `TauCeti.enorm_trace_comp_le_nuclearENorm_mul`,
  `TauCeti.enorm_trace_comp_le_mul_nuclearENorm`: `|Tr (X B)| ≤ ‖X‖₁ ‖B‖, ‖X‖ ‖B‖₁`.
* `TauCeti.nuclearENorm_le_iSup_trace_comp_of_isCompactOperator`: for compact `T`, `‖T‖₁` is at
  most the supremum of `|Tr (T B)|` over finite-rank contractions `B`.
* `TauCeti.nuclearENorm_eq_iSup_trace_comp`: norming of `‖X‖₁`.
* `TauCeti.enorm_eq_iSup_trace_comp`: norming of `‖X‖`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 3.
-/

public section

noncomputable section

open Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Trace bound, trace norm on the left.** `|Tr (X B)| ≤ ‖X‖₁ ‖B‖`. -/
theorem enorm_trace_comp_le_nuclearENorm_mul (X : F →L[𝕜] E) (B : E →L[𝕜] F) :
    ‖(X ∘L B).trace‖ₑ ≤ X.nuclearENorm * ‖B‖ₑ :=
  (enorm_trace_le _).trans (by simpa using schattenGauge_comp_le_right 1 X B)

/-- **Trace bound, trace norm on the right.** `|Tr (X B)| ≤ ‖X‖ ‖B‖₁`. -/
theorem enorm_trace_comp_le_mul_nuclearENorm (X : F →L[𝕜] E) (B : E →L[𝕜] F) :
    ‖(X ∘L B).trace‖ₑ ≤ ‖X‖ₑ * B.nuclearENorm :=
  (enorm_trace_le _).trans (by simpa using schattenGauge_comp_le_left 1 X B)

omit [CompleteSpace F] in
/-- A finite-rank `B` satisfying `p` contributes `|Tr (X B)|` to the supremum of `|Tr (X B)|`
over finite-rank `B` satisfying `p`. -/
private theorem enorm_trace_comp_le_iSup (X : F →L[𝕜] E) {p : (E →L[𝕜] F) → Prop}
    {B : E →L[𝕜] F} (hrank : ∃ k : ℕ, B.rank ≤ k) (hB : p B) :
    ‖(X ∘L B).trace‖ₑ ≤ ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : p B),
      ‖(X ∘L B).trace‖ₑ :=
  le_iSup_of_le B (le_iSup_of_le hrank (le_iSup_of_le hB le_rfl))

/-- **Norming the operator norm.** For a bounded `X`,
`‖X‖ = sup { |Tr (X B)| : B of finite rank, ‖B‖₁ ≤ 1 }`. -/
theorem enorm_eq_iSup_trace_comp (X : F →L[𝕜] E) :
    ‖X‖ₑ = ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : B.nuclearENorm ≤ 1),
      ‖(X ∘L B).trace‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun B _ ↦ iSup_le fun hB ↦
    (enorm_trace_comp_le_mul_nuclearENorm X B).trans (mul_le_of_le_one_right' hB))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  by_cases hr : ‖X‖ - ε < 0
  · calc ‖X‖ₑ = ENNReal.ofReal ‖X‖ := (ofReal_norm X).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ε := ENNReal.ofReal_coe_nnreal
      _ ≤ _ := le_add_self
  obtain ⟨x, hx, hrx⟩ := exists_lt_apply_of_lt_opNorm X (show ‖X‖ - ε < ‖X‖ by linarith)
  have hXx : 0 < ‖X x‖ := (not_lt.1 hr).trans_lt hrx
  set v : E := (‖X x‖⁻¹ : 𝕜) • X x
  have htrace : (X ∘L rankOne 𝕜 x v).trace = (‖X x‖ : 𝕜) := by
    rw [comp_rankOne, ContinuousLinearMap.trace_rankOne, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    simp only [map_inv₀, RCLike.conj_ofReal]
    field_simp
  have hB : (rankOne 𝕜 x v).nuclearENorm ≤ 1 := by
    have hv : ‖v‖ₑ = 1 := by
      rw [← ofReal_norm, norm_smul_inv_norm (norm_pos_iff.1 hXx), ENNReal.ofReal_one]
    rw [nuclearENorm_rankOne, hv, mul_one]
    simpa [← ofReal_norm] using hx.le
  have hXv : ‖(X ∘L rankOne 𝕜 x v).trace‖ₑ = ENNReal.ofReal ‖X x‖ := by
    simp [htrace, ← ofReal_norm]
  calc ‖X‖ₑ = ENNReal.ofReal ‖X‖ := (ofReal_norm X).symm
    _ ≤ ENNReal.ofReal (‖X x‖ + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ‖(X ∘L rankOne 𝕜 x v).trace‖ₑ + ε := by
        rw [ENNReal.ofReal_add hXx.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal, hXv]
    _ ≤ _ := by
        gcongr
        exact enorm_trace_comp_le_iSup X ⟨1, by exact_mod_cast rank_rankOne_le x v⟩ hB

/-- **Trace-norm bound for compact operators.** For a compact `T`, `‖T‖₁` is at most the
supremum of `|Tr (T B)|` over finite-rank `B` with `‖B‖ ≤ 1`. -/
theorem nuclearENorm_le_iSup_trace_comp_of_isCompactOperator {T : F →L[𝕜] E}
    (hT : IsCompactOperator T) :
    T.nuclearENorm ≤ ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
      ‖(T ∘L B).trace‖ₑ := by
  obtain ⟨ι, e, f, σ, -, he, hf, hσ0, -, hTσ, -⟩ := hT.exists_orthonormal_hasSum_rankOne
  have hle : T.nuclearENorm ≤ ∑' i, ENNReal.ofReal (σ i) := by
    refine (nuclearENorm_le_tsum_of_hasSum hTσ).trans (_root_.tsum_le_tsum fun i ↦ ?_)
    rw [nuclearENorm_smul, nuclearENorm_rankOne]
    simp [← ofReal_norm, he.1 i, hf.1 i, abs_of_pos (hσ0 i)]
  refine hle.trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set Y : E →L[𝕜] F := ∑ i ∈ s, rankOne 𝕜 (e i) (f i)
  -- `Y = Σ_{i ∈ s} eᵢ ⊗ fᵢ*` pairs with `T = Σᵢ σᵢ fᵢ ⊗ eᵢ*` to `Σ_{i ∈ s} σᵢ`.
  have htrace : (T ∘L Y).trace = ((∑ i ∈ s, σ i : ℝ) : 𝕜) := by
    have hTY : T ∘L Y = ∑ i : s, rankOne 𝕜 ((σ i : 𝕜) • f i) (f i) := by
      rw [Finset.sum_coe_sort s (fun i ↦ rankOne 𝕜 ((σ i : 𝕜) • f i) (f i))]
      ext x
      simp only [Y, comp_apply, sum_apply, rankOne_apply, map_sum, map_smul,
        he.apply_eq_of_hasSum_smul_rankOne hTσ]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [hTY, trace_eq_tsum_of_hasSum_rankOne (Summable.of_finite) (hasSum_fintype _),
      tsum_fintype, Finset.sum_coe_sort s (fun i ↦ ⟪f i, (σ i : 𝕜) • f i⟫_𝕜)]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1]
  refine le_of_eq_of_le ?_ (enorm_trace_comp_le_iSup T ⟨s.card, rank_sum_rankOne_le s e f⟩
    (he.norm_sum_rankOne_le_one hf s))
  have hσ : ∀ i ∈ s, 0 ≤ σ i := fun i _ ↦ (hσ0 i).le
  rw [htrace]
  simp [-map_sum, Real.eNorm_of_nonneg (Finset.sum_nonneg hσ), ENNReal.ofReal_sum_of_nonneg hσ]

/-- The trace norm of a compression `X P` to a finite-dimensional subspace is at most the
supremum of `|Tr (X B)|` over finite-rank contractions `B`. -/
private theorem nuclearENorm_comp_starProjection_le (X : F →L[𝕜] E) (U : Submodule 𝕜 F)
    [FiniteDimensional 𝕜 U] :
    (X ∘L U.starProjection).nuclearENorm ≤
      ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1), ‖(X ∘L B).trace‖ₑ := by
  set P := U.starProjection
  have hc : IsCompactOperator (X ∘L P) :=
    isCompactOperator_of_rank_le (rank_comp_starProjection_le _ (Module.finrank_eq_rank 𝕜 _).ge)
  refine (nuclearENorm_le_iSup_trace_comp_of_isCompactOperator hc).trans ?_
  refine iSup_le fun B ↦ iSup_le fun ⟨k, hk⟩ ↦ iSup_le fun hB ↦ ?_
  -- `Tr ((X P) B) = Tr (X (P B))`, and `P B` is a finite-rank contraction.
  have hrank : (P ∘L B).rank ≤ k := by
    rw [toLinearMap_comp]
    exact (LinearMap.rank_comp_le_right _ _).trans hk
  have hnorm : ‖P ∘L B‖ ≤ 1 := (opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul (Submodule.starProjection_norm_le U) hB (norm_nonneg _) zero_le_one
  rw [comp_assoc]
  exact enorm_trace_comp_le_iSup X ⟨k, hrank⟩ hnorm

/-- **Norming the trace norm.** For a bounded `X`,
`‖X‖₁ = sup { |Tr (X B)| : B of finite rank, ‖B‖ ≤ 1 }` in `[0, ∞]`; in particular `X` is trace
class exactly when these pairings are bounded. -/
theorem nuclearENorm_eq_iSup_trace_comp (X : F →L[𝕜] E) :
    X.nuclearENorm = ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
      ‖(X ∘L B).trace‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun B _ ↦ iSup_le fun hB ↦
    (enorm_trace_comp_le_nuclearENorm_mul X B).trans
      (mul_le_of_le_one_right' (by simpa [← ofReal_norm] using hB)))
  -- Compressions to the spans of finite sets of vectors.
  rw [← schattenGauge_one]
  refine (schattenGauge_le_liminf_schattenGauge_of_tendsto 1 ENNReal.one_ne_top
    (T := fun s : Finset F ↦ X ∘L (Submodule.span 𝕜 (s : Set F)).starProjection)
    fun x ↦ (X.continuous.tendsto x).comp (tendsto_starProjection_span_finset_atTop x)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦ ?_))
  rw [schattenGauge_one]
  exact nuclearENorm_comp_starProjection_le X _

end TauCeti
