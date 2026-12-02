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

For a bounded operator `X` on a Hilbert space `E`, the trace pairing `B ↦ Tr (X B)` with
finite-rank operators recovers the extended trace norm and the operator norm:

* `‖X‖₁ = sup { |Tr (X B)| : B of finite rank, ‖B‖ ≤ 1 }` in `[0, ∞]`
  (`TauCeti.schattenGauge_one_eq_iSup_trace_comp`), where both sides are `∞` when `X` is not
  trace class;
* `‖X‖ = sup { |Tr (X B)| : B of finite rank, ‖B‖₁ ≤ 1 }`
  (`TauCeti.enorm_eq_iSup_trace_comp`).

The upper bounds are `|Tr Y| ≤ ‖Y‖₁` with the ideal bounds `‖X B‖₁ ≤ ‖X‖₁ ‖B‖` and
`‖X B‖₁ ≤ ‖X‖ ‖B‖₁` (`TauCeti.enorm_trace_comp_le_schattenGauge_one_mul`,
`TauCeti.enorm_trace_comp_le_mul_schattenGauge_one`). For the operator norm the rank-one operators
`x ⊗ v*` with `‖x‖ < 1` and `v = X x / ‖X x‖` give `Tr (X (x ⊗ v*)) = ‖X x‖`, so rank-one `B`
already suffice. For the trace norm, a compact `T` has a Schmidt decomposition
`T = Σᵢ σᵢ fᵢ ⊗ eᵢ*`, and the partial isometries `Σ_{i ∈ s} eᵢ ⊗ fᵢ*` over finite sets `s` have
norm at most `1` (`Orthonormal.norm_sum_rankOne_le_one`) and pair with `T` to `Σ_{i ∈ s} σᵢ`,
whose supremum bounds `‖T‖₁` (`TauCeti.nuclearENorm_le_iSup_trace_comp_of_isCompactOperator`).
A general `X` is reduced to its compressions `P X P` to finite-dimensional subspaces by the
compression bound `‖X‖₁ ≤ liminf ‖P X P‖₁`
(`TauCeti.schattenGauge_le_liminf_schattenGauge_comp_comp`), using
`Tr (P X P B) = Tr (X (P B P))`.

## Main results

* `TauCeti.enorm_trace_comp_le_schattenGauge_one_mul`,
  `TauCeti.enorm_trace_comp_le_mul_schattenGauge_one`: `|Tr (X B)| ≤ ‖X‖₁ ‖B‖, ‖X‖ ‖B‖₁`.
* `TauCeti.nuclearENorm_le_iSup_trace_comp_of_isCompactOperator`: for compact `T`, `‖T‖₁` is at
  most the supremum of `|Tr (T B)|` over finite-rank contractions `B`.
* `TauCeti.schattenGauge_one_eq_iSup_trace_comp`: norming of `‖X‖₁`.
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

/-- An element of norm at most `1` has extended norm at most `1`. -/
private theorem eNorm_le_one_of_norm_le_one {G : Type*} [SeminormedAddCommGroup G] {x : G}
    (h : ‖x‖ ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h

/-- **Trace bound, trace norm on the left.** `|Tr (X B)| ≤ ‖X‖₁ ‖B‖`. -/
theorem enorm_trace_comp_le_schattenGauge_one_mul (X : F →L[𝕜] E) (B : E →L[𝕜] F) :
    ‖(X ∘L B).trace‖ₑ ≤ schattenGauge 1 X * ‖B‖ₑ :=
  (enorm_trace_le _).trans (by rw [← schattenGauge_one]; exact schattenGauge_comp_le_right 1 X B)

/-- **Trace bound, trace norm on the right.** `|Tr (X B)| ≤ ‖X‖ ‖B‖₁`. -/
theorem enorm_trace_comp_le_mul_schattenGauge_one (X : F →L[𝕜] E) (B : E →L[𝕜] F) :
    ‖(X ∘L B).trace‖ₑ ≤ ‖X‖ₑ * schattenGauge 1 B :=
  (enorm_trace_le _).trans (by rw [← schattenGauge_one]; exact schattenGauge_comp_le_left 1 X B)

/-- **Norming the operator norm.** For a bounded `X`,
`‖X‖ = sup { |Tr (X B)| : B of finite rank, ‖B‖₁ ≤ 1 }`. -/
theorem enorm_eq_iSup_trace_comp (X : E →L[𝕜] E) :
    ‖X‖ₑ = ⨆ (B : E →L[𝕜] E) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : schattenGauge 1 B ≤ 1),
      ‖(X ∘L B).trace‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun B _ ↦ iSup_le fun hB ↦
    (enorm_trace_comp_le_mul_schattenGauge_one X B).trans (mul_le_of_le_one_right' hB))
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
  have hB : schattenGauge 1 (rankOne 𝕜 x v) ≤ 1 := by
    have hv : ‖v‖ₑ = 1 := by
      rw [← ofReal_norm, norm_smul_inv_norm (norm_pos_iff.1 hXx), ENNReal.ofReal_one]
    rw [schattenGauge_one, nuclearENorm_rankOne, hv, mul_one]
    exact eNorm_le_one_of_norm_le_one hx.le
  calc ‖X‖ₑ = ENNReal.ofReal ‖X‖ := (ofReal_norm X).symm
    _ ≤ ENNReal.ofReal (‖X x‖ + ε) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ‖(X ∘L rankOne 𝕜 x v).trace‖ₑ + ε := by
        rw [ENNReal.ofReal_add hXx.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal, htrace,
          ← ofReal_norm,
          RCLike.norm_ofReal, abs_of_pos hXx]
    _ ≤ _ := by
        gcongr
        refine le_iSup_of_le (rankOne 𝕜 x v) (le_iSup_of_le ⟨1, ?_⟩ (le_iSup_of_le hB le_rfl))
        exact_mod_cast rank_rankOne_le x v

/-- **Trace-norm bound for compact operators.** For a compact `T`, `‖T‖₁` is at most the
supremum of `|Tr (T B)|` over finite-rank `B` with `‖B‖ ≤ 1`. -/
theorem nuclearENorm_le_iSup_trace_comp_of_isCompactOperator {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) :
    T.nuclearENorm ≤ ⨆ (B : E →L[𝕜] E) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
      ‖(T ∘L B).trace‖ₑ := by
  classical
  obtain ⟨ι, e, f, σ, -, he, hf, hσ0, -, hTσ, -⟩ := hT.exists_orthonormal_hasSum_rankOne
  -- `T eₖ = σₖ fₖ`.
  have hTe (k : ι) : T (e k) = (σ k : 𝕜) • f k := by
    refine (hTσ.mapL (ContinuousLinearMap.apply 𝕜 E (e k))).unique ?_
    convert hasSum_ite_eq k ((σ k : 𝕜) • f k) using 1
    funext i
    simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply,
      orthonormal_iff_ite.1 he]
    split_ifs with h <;> simp [h]
  have hle : T.nuclearENorm ≤ ∑' i, ENNReal.ofReal (σ i) := by
    refine (nuclearENorm_le_tsum_of_hasSum hTσ).trans (_root_.tsum_le_tsum fun i ↦ ?_)
    rw [nuclearENorm_smul, nuclearENorm_rankOne, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      he.1 i, hf.1 i, RCLike.norm_ofReal, abs_of_pos (hσ0 i)]
    simp
  refine hle.trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set Y : E →L[𝕜] E := ∑ i ∈ s, rankOne 𝕜 (e i) (f i)
  -- `Y = Σ_{i ∈ s} eᵢ ⊗ fᵢ*` pairs with `T = Σᵢ σᵢ fᵢ ⊗ eᵢ*` to `Σ_{i ∈ s} σᵢ`.
  -- `Y` has rank at most `|s|`.
  have hrank : Y.rank ≤ s.card := by
    rw [ContinuousLinearMap.toLinearMap_sum]
    refine (LinearMap.rank_finsetSum_le _ _).trans ?_
    calc ∑ i ∈ s, ((rankOne 𝕜 (e i) (f i) : E →L[𝕜] E) : E →ₗ[𝕜] E).rank
        ≤ ∑ _i ∈ s, (1 : Cardinal) := Finset.sum_le_sum fun i _ ↦ rank_rankOne_le _ _
      _ = s.card := by simp
  have hnorm : ‖Y‖ ≤ 1 := he.norm_sum_rankOne_le_one hf s
  -- `Tr (T Y) = Σ_{i ∈ s} σᵢ`.
  have htrace : (T ∘L Y).trace = ((∑ i ∈ s, σ i : ℝ) : 𝕜) := by
    have hTY : T ∘L Y = ∑ i : s, rankOne 𝕜 ((σ i : 𝕜) • f i) (f i) := by
      rw [Finset.sum_coe_sort s (fun i ↦ rankOne 𝕜 ((σ i : 𝕜) • f i) (f i))]
      ext x
      simp only [Y, comp_apply, sum_apply, rankOne_apply, map_sum, map_smul,
        hTe]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [hTY, trace_eq_tsum_of_hasSum_rankOne (Summable.of_finite) (hasSum_fintype _),
      tsum_fintype, Finset.sum_coe_sort s (fun i ↦ ⟪f i, (σ i : 𝕜) • f i⟫_𝕜)]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1]
  refine le_iSup_of_le Y (le_iSup_of_le ⟨s.card, hrank⟩ (le_iSup_of_le hnorm ?_))
  rw [htrace, ← ofReal_norm, RCLike.norm_ofReal,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hσ0 i).le),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hσ0 i).le]

/-- The trace norm of a compression `P X P` to a finite-dimensional subspace is at most the
supremum of `|Tr (X B)|` over finite-rank contractions `B`. -/
private theorem nuclearENorm_compression_le (X : E →L[𝕜] E) (U : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] :
    (U.starProjection ∘L (X ∘L U.starProjection)).nuclearENorm ≤
      ⨆ (B : E →L[𝕜] E) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1), ‖(X ∘L B).trace‖ₑ := by
  set P := U.starProjection
  have hP : ‖P‖ ≤ 1 := Submodule.starProjection_norm_le _
  have hrank : (P ∘L (X ∘L P)).rank ≤ Module.finrank 𝕜 U := by
    rw [← comp_assoc]
    exact rank_comp_starProjection_le _ (Module.finrank_eq_rank 𝕜 _).ge
  have hc : IsCompactOperator (P ∘L (X ∘L P)) := isCompactOperator_of_rank_le hrank
  refine (nuclearENorm_le_iSup_trace_comp_of_isCompactOperator hc).trans ?_
  refine iSup_le fun B ↦ iSup_le fun hB' ↦ iSup_le fun hB ↦ ?_
  obtain ⟨k, hk⟩ := hB'
  -- `Tr (P X P B) = Tr (X (P B P))`, and `P B P` is a finite-rank contraction.
  have hT : (X ∘L (P ∘L B)).rank ≤ k := by
    rw [toLinearMap_comp, toLinearMap_comp]
    exact (LinearMap.rank_comp_le_right _ _).trans ((LinearMap.rank_comp_le_right _ _).trans hk)
  have hTC : X ∘L (P ∘L B) ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule :=
    (OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top _).2
      (nuclearENorm_ne_top_of_rank_le _ hT)
  have htrace : ((P ∘L (X ∘L P)) ∘L B).trace = (X ∘L (P ∘L B ∘L P)).trace := by
    calc ((P ∘L (X ∘L P)) ∘L B).trace = (P ∘L (X ∘L (P ∘L B))).trace := by
          simp only [comp_assoc]
      _ = ((X ∘L (P ∘L B)) ∘L P).trace := trace_comp_comm P hTC
      _ = _ := by simp only [comp_assoc]
  have hrank' : (P ∘L B ∘L P).rank ≤ k := by
    rw [toLinearMap_comp, toLinearMap_comp]
    exact (LinearMap.rank_comp_le_right _ _).trans ((LinearMap.rank_comp_le_left _ _).trans hk)
  have hnorm : ‖P ∘L B ∘L P‖ ≤ 1 := by
    calc ‖P ∘L B ∘L P‖ ≤ ‖P‖ * (‖B‖ * ‖P‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  rw [htrace]
  exact le_iSup_of_le (P ∘L B ∘L P) (le_iSup_of_le ⟨k, hrank'⟩ (le_iSup_of_le hnorm le_rfl))

/-- **Norming the trace norm.** For a bounded `X`,
`‖X‖₁ = sup { |Tr (X B)| : B of finite rank, ‖B‖ ≤ 1 }` in `[0, ∞]`; in particular `X` is trace
class exactly when these pairings are bounded. -/
theorem schattenGauge_one_eq_iSup_trace_comp (X : E →L[𝕜] E) :
    schattenGauge 1 X = ⨆ (B : E →L[𝕜] E) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
      ‖(X ∘L B).trace‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun B _ ↦ iSup_le fun hB ↦
    (enorm_trace_comp_le_schattenGauge_one_mul X B).trans
      (mul_le_of_le_one_right' (eNorm_le_one_of_norm_le_one hB)))
  -- Compressions to the spans of finite sets of vectors.
  refine (schattenGauge_le_liminf_schattenGauge_comp_comp 1 ENNReal.one_ne_top (C := 1)
    (Eventually.of_forall fun s : Finset E ↦ Submodule.starProjection_norm_le
      (Submodule.span 𝕜 (s : Set E)))
    tendsto_starProjection_span_finset_atTop tendsto_starProjection_span_finset_atTop X).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦ ?_))
  rw [schattenGauge_one]
  exact nuclearENorm_compression_le X _

end TauCeti
