/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Compression
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.RankOneSum

/-!
# Norming the Schatten gauges by finite-rank operators

For a bounded operator `X : F →L[𝕜] E` between Hilbert spaces, the trace pairing
`B ↦ Tr (X B)` with finite-rank operators `B : E →L[𝕜] F` recovers the extended Schatten gauges and
the operator norm. For conjugate exponents `1/p + 1/q = 1`:

* `‖X‖_p = sup { |Tr (X B)| : B of finite rank, ‖B‖_q ≤ 1 }` in `[0, ∞]`, for every bounded `X` when
  `p < ∞` and for compact `X` when `p = ∞`
  (`ContinuousLinearMap.schattenGauge_eq_iSup_trace_comp`). For `p < ∞` both sides are `∞` when `X`
  is not in the Schatten class `S_p`;
* in particular `‖X‖₁ = sup { |Tr (X B)| : B of finite rank, ‖B‖ ≤ 1 }`
  (`ContinuousLinearMap.nuclearENorm_eq_iSup_trace_comp`);
* `‖X‖ = sup { |Tr (X B)| : B of finite rank, ‖B‖₁ ≤ 1 }` for every bounded `X`
  (`ContinuousLinearMap.enorm_eq_iSup_trace_comp`).

The upper bound is Hölder's inequality `|Tr (X B)| ≤ ‖X‖_p ‖B‖_q`. At the endpoints it is
`|Tr Y| ≤ ‖Y‖₁` with the ideal bounds `‖X B‖₁ ≤ ‖X‖₁ ‖B‖` and `‖X B‖₁ ≤ ‖X‖ ‖B‖₁`. For finite `p`
and `q`, write a finite-rank `B` as `Σᵢ σᵢ fᵢ ⊗ eᵢ*` with orthonormal `(eᵢ)` and `(fᵢ)`; then
`Tr (X B) = Σᵢ σᵢ ⟪eᵢ, X fᵢ⟫`, where `(σᵢ)` has `ℓ^q` norm `‖B‖_q` and the matrix entries
`⟪eᵢ, X fᵢ⟫` have `ℓᵖ` norm at most `‖X‖_p`
(`Orthonormal.sum_enorm_inner_rpow_le_schattenGauge`). The norming then removes the restriction to
finite rank and gives `‖X Y‖₁ ≤ ‖X‖_p ‖Y‖_q` for all bounded `X` and `Y`
(`ContinuousLinearMap.nuclearENorm_comp_le_schattenGauge_mul_schattenGauge`).

For the lower bound at `p < ∞`, a compact `T` has a Schmidt decomposition `T = Σᵢ σᵢ fᵢ ⊗ eᵢ*`, and
over a finite set `s` the operator `Σ_{i ∈ s} σᵢ^(p - 1) eᵢ ⊗ fᵢ*` pairs with `T` to
`Σ_{i ∈ s} σᵢ^p` and has `q`-gauge `(Σ_{i ∈ s} σᵢ^p)^(1/q)`. A general `X` is reduced to its
compressions `X P` by the projections `P` onto finite-dimensional subspaces, by the lower
semicontinuity bound `‖X‖_p ≤ liminf ‖X P‖_p`
(`TauCeti.schattenGauge_le_liminf_schattenGauge_of_tendsto`), using `Tr ((X P) B) = Tr (X (P B))`.
For the operator norm the rank-one operators `x ⊗ v*` with `‖x‖ < 1` and `v = X x / ‖X x‖` give
`Tr (X (x ⊗ v*)) = ‖X x‖`, so rank-one `B` already suffice.

## Main results

* `ContinuousLinearMap.schattenGauge_eq_iSup_trace_comp`: norming of `‖X‖_p`.
* `ContinuousLinearMap.schattenGauge_le_iff_enorm_trace_comp_le`: `‖X‖_p ≤ C` if and only if
  `|Tr (X B)| ≤ C ‖B‖_q` for every finite-rank `B`.
* `ContinuousLinearMap.nuclearENorm_comp_le_schattenGauge_mul_schattenGauge`,
  `ContinuousLinearMap.enorm_trace_comp_le_schattenGauge_mul_schattenGauge`: Hölder's inequality
  `‖X Y‖₁ ≤ ‖X‖_p ‖Y‖_q` and `|Tr (X Y)| ≤ ‖X‖_p ‖Y‖_q`.
* `ContinuousLinearMap.enorm_trace_comp_le_nuclearENorm_mul`,
  `ContinuousLinearMap.enorm_trace_comp_le_mul_nuclearENorm`:
  `|Tr (X B)| ≤ ‖X‖₁ ‖B‖, ‖X‖ ‖B‖₁`.
* `ContinuousLinearMap.nuclearENorm_eq_iSup_trace_comp`: norming of `‖X‖₁`.
* `ContinuousLinearMap.enorm_eq_iSup_trace_comp`: norming of `‖X‖`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 3.
-/

public section

noncomputable section

open Filter InnerProductSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ContinuousLinearMap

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
    rw [ContinuousLinearMap.trace_comp_rankOne, inner_smul_left, inner_self_eq_norm_sq_to_K]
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

/-! ### Hölder's inequality and norming for conjugate exponents -/

section Conjugate

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Hölder's inequality `|Tr (X B)| ≤ ‖X‖_p ‖B‖_q` for a finite-rank `B`. -/
private theorem enorm_trace_comp_le_schattenGauge_mul_of_rank_le (X : F →L[𝕜] E) {B : E →L[𝕜] F}
    {k : ℕ} (hB : B.rank ≤ k) :
    ‖(X ∘L B).trace‖ₑ ≤ schattenGauge p X * schattenGauge q B := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    rw [schattenGauge_one]
    exact (enorm_trace_comp_le_mul_nuclearENorm X B).trans
      (by gcongr; exact enorm_le_schattenGauge ..)
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    rw [schattenGauge_one]
    exact (enorm_trace_comp_le_nuclearENorm_mul X B).trans
      (by gcongr; exact enorm_le_schattenGauge ..)
  -- Both exponents are finite: apply Hölder's inequality to the singular values of `B` and the
  -- matrix entries of `X` along its singular vectors.
  obtain ⟨n, e, f, σ, he, hf, -, rfl⟩ := exists_orthonormal_eq_sum_smul_rankOne <|
    (mem_finiteRange_iff_hasFiniteRange 𝕜 E F).1
      ((mem_finiteRange_iff_exists_rank_le 𝕜 E F).2 ⟨k, hB⟩)
  have htrace : (X ∘L ∑ i, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)).trace =
      ∑ i, ⟪e i, X (f i)⟫_𝕜 * σ i := by
    simpa [inner_smul_right, mul_comm] using
      trace_comp_sum_rankOne Finset.univ (fun i ↦ (σ i : 𝕜) • f i) e X
  rw [htrace]
  calc ‖∑ i, ⟪e i, X (f i)⟫_𝕜 * σ i‖ₑ ≤ ∑ i, ‖⟪e i, X (f i)⟫_𝕜‖ₑ * ‖(σ i : 𝕜)‖ₑ :=
        (eNorm_sum_le _ _).trans_eq (by simp only [eNorm_mul])
    _ ≤ (∑ i, ‖⟪e i, X (f i)⟫_𝕜‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
          (∑ i, ‖(σ i : 𝕜)‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.inner_le_Lp_mul_Lq _ _ _ (ENNReal.HolderConjugate.toReal_of_ne_top hp hq)
    _ ≤ _ := by
        rw [he.schattenGauge_sum_smul_rankOne q hq hf]
        gcongr
        exact hf.sum_enorm_inner_rpow_le_schattenGauge p hp he _ X

/-- The supremum of `|Tr (X B)|` over finite-rank `B` with `‖B‖_q ≤ 1` bounds `|Tr (X B)|` for
every finite-rank `B`, by homogeneity. -/
private theorem enorm_trace_comp_le_iSup_mul_schattenGauge (X : F →L[𝕜] E) {B : E →L[𝕜] F} {k : ℕ}
    (hB : B.rank ≤ k) :
    ‖(X ∘L B).trace‖ₑ ≤ (⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k)
      (_ : schattenGauge q B ≤ 1), ‖(X ∘L B).trace‖ₑ) * schattenGauge q B := by
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  set b := schattenGauge q B
  have hb0 : b ≠ 0 := (schattenGauge_eq_zero_iff q).not.2 hB0
  have hb : b ≠ ∞ := (schattenGauge_lt_top_of_rank_le q hB).ne
  have hc : ‖((b.toReal⁻¹ : ℝ) : 𝕜)‖ₑ = b⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hb0 hb), ENNReal.ofReal_toReal hb]
  have h := enorm_trace_comp_le_iSup X (p := fun B ↦ schattenGauge q B ≤ 1)
    (B := ((b.toReal⁻¹ : ℝ) : 𝕜) • B) ⟨k, by
      rw [← id_comp B, ← smul_comp, toLinearMap_comp]
      exact (LinearMap.rank_comp_le_right _ _).trans hB⟩
    (by rw [schattenGauge_smul, hc, ENNReal.inv_mul_cancel hb0 hb])
  rw [comp_smul, trace_smul, eNorm_mul, hc] at h
  rwa [← ENNReal.div_le_iff hb0 hb, ENNReal.div_eq_inv_mul]

/-- **The norming operator.** Let `T eᵢ = σᵢ fᵢ` with `(eᵢ)` and `(fᵢ)` orthonormal and `σᵢ > 0`.
For `p < ∞` and a finite set `s`, the operator `Y = Σ_{i ∈ s} σᵢ^(p - 1) eᵢ ⊗ fᵢ*` has
`|Tr (T Y)| = Σ_{i ∈ s} σᵢ^p` and `‖Y‖_q ≤ (Σ_{i ∈ s} σᵢ^p)^(1/q)`. -/
private theorem exists_enorm_trace_comp_eq_sum_rpow (hp : p ≠ ∞) {T : F →L[𝕜] E} {ι : Type*}
    {e : ι → F} {f : ι → E} {σ : ι → ℝ} (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f)
    (hσ : ∀ i, 0 < σ i) (hT : ∀ i, T (e i) = (σ i : 𝕜) • f i) (s : Finset ι) :
    ∃ Y : E →L[𝕜] F, Y.rank ≤ s.card ∧
      ‖(T ∘L Y).trace‖ₑ = ∑ i ∈ s, ‖(σ i : 𝕜)‖ₑ ^ p.toReal ∧
      schattenGauge q Y ≤ (∑ i ∈ s, ‖(σ i : 𝕜)‖ₑ ^ p.toReal) ^ (1 / q.toReal) := by
  have hrpow (i : ι) (r : ℝ) : 0 ≤ σ i ^ r := Real.rpow_nonneg (hσ i).le r
  have hσe (i : ι) : ‖(σ i : 𝕜)‖ₑ ^ p.toReal = ENNReal.ofReal (σ i ^ p.toReal) := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_pos (hσ i),
      ENNReal.ofReal_rpow_of_nonneg (hσ i).le ENNReal.toReal_nonneg]
  simp only [hσe]
  set c : ι → 𝕜 := fun i ↦ ((σ i ^ (p.toReal - 1) : ℝ) : 𝕜) with hc
  have hY : ∑ i ∈ s, c i • rankOne 𝕜 (e i) (f i) = ∑ i ∈ s, rankOne 𝕜 (c i • e i) (f i) := by simp
  have hYrank : (∑ i ∈ s, c i • rankOne 𝕜 (e i) (f i)).rank ≤ s.card :=
    hY ▸ rank_sum_rankOne_le s _ f
  refine ⟨∑ i ∈ s, c i • rankOne 𝕜 (e i) (f i), hYrank, ?_, ?_⟩
  · have h : (T ∘L ∑ i ∈ s, c i • rankOne 𝕜 (e i) (f i)).trace =
        ((∑ i ∈ s, σ i ^ p.toReal : ℝ) : 𝕜) := by
      rw [hY, trace_comp_sum_rankOne, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hT, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1, hc]
      simp only [RCLike.ofReal_one, one_pow, mul_one, ← RCLike.ofReal_mul]
      rw [← Real.rpow_add_one (hσ i).ne', sub_add_cancel]
    rw [h, ← ofReal_norm, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hrpow i _),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hrpow i _]
  · rcases eq_or_ne q ∞ with rfl | hq
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
      rw [schattenGauge_top_of_rank_le hYrank, ← ofReal_norm, ENNReal.toReal_top, div_zero,
        ENNReal.rpow_zero, ENNReal.ofReal_le_one]
      simpa [hc] using he.norm_sum_rankOne_le_one hf s
    · have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
      rw [hf.schattenGauge_sum_smul_rankOne q hq he]
      refine le_of_eq (congrArg (· ^ _) (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [hc, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (hrpow i _),
        ENNReal.ofReal_rpow_of_nonneg (hrpow i _) hpq.symm.nonneg, ← Real.rpow_mul (hσ i).le,
        hpq.sub_one_mul_conj]

/-- The norming bound for the truncations `Σ_{i ∈ s} σᵢ fᵢ ⊗ eᵢ*` of a singular value decomposition
of `T`, for `p < ∞`. -/
private theorem schattenGauge_sum_smul_rankOne_le_iSup (hp : p ≠ ∞) {T : F →L[𝕜] E} {ι : Type*}
    {e : ι → F} {f : ι → E} {σ : ι → ℝ} (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f)
    (hσ : ∀ i, 0 < σ i) (hT : ∀ i, T (e i) = (σ i : 𝕜) • f i) (s : Finset ι) :
    schattenGauge p (∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) ≤
      ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : schattenGauge q B ≤ 1),
        ‖(T ∘L B).trace‖ₑ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hpq : 1 / p.toReal + 1 / q.toReal = 1 := by
    have h := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero p q))
      (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero q p))] at h
    simpa using h
  obtain ⟨Y, hYrank, htrace, hYq⟩ :=
    exists_enorm_trace_comp_eq_sum_rpow p q hp he hf hσ hT s
  rw [he.schattenGauge_sum_smul_rankOne p hp hf]
  set S : ℝ≥0∞ := ∑ i ∈ s, ‖(σ i : 𝕜)‖ₑ ^ p.toReal
  have hSt : S ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ ↦
    ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top
  rcases eq_or_ne S 0 with hS0 | hS0
  · simp [hS0, hp0]
  -- `S ≤ sup · S^(1/q)`, and `S = S^(1/p) S^(1/q)`.
  have h := (htrace.symm.trans_le (enorm_trace_comp_le_iSup_mul_schattenGauge q T hYrank)).trans
    (mul_le_mul_right hYq _)
  have hS : S = S ^ (1 / p.toReal) * S ^ (1 / q.toReal) := by
    rw [← ENNReal.rpow_add _ _ hS0 hSt, hpq, ENNReal.rpow_one]
  exact (ENNReal.mul_le_mul_iff_left (by simp [hS0, hSt])
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hSt)).1 (hS.symm.trans_le h)

/-- For `p < ∞`, the gauge `‖T‖_p` of a compact `T` is at most the supremum of `|Tr (T B)|` over
finite-rank `B` with `‖B‖_q ≤ 1`. -/
private theorem schattenGauge_le_iSup_trace_comp_of_isCompactOperator (hp : p ≠ ∞)
    {T : F →L[𝕜] E} (hT : IsCompactOperator T) :
    schattenGauge p T ≤ ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k)
      (_ : schattenGauge q B ≤ 1), ‖(T ∘L B).trace‖ₑ := by
  obtain ⟨ι, e, f, σ, -, he, hf, hσ0, -, hTσ, -⟩ := hT.exists_orthonormal_hasSum_rankOne
  refine (schattenGauge_le_liminf_schattenGauge_of_tendsto p hp
    (T := fun s : Finset ι ↦ ∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i))
    fun x ↦ ((apply 𝕜 E x).continuous.tendsto T).comp hTσ).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦ ?_))
  exact schattenGauge_sum_smul_rankOne_le_iSup p q hp he hf hσ0
    (he.apply_eq_of_hasSum_smul_rankOne hTσ) s

/-- **Norming the Schatten gauges by finite-rank operators.** For conjugate exponents `p` and `q`
and a bounded `X`, `‖X‖_p = sup { |Tr (X B)| : B of finite rank, ‖B‖_q ≤ 1 }` in `[0, ∞]`. For
`p < ∞` there is no condition on `X`, so `X` lies in the Schatten class `S_p` exactly when these
pairings are bounded. At `p = ∞` the formula requires `X` to be compact: the right-hand side is the
operator norm of `X`, by `ContinuousLinearMap.enorm_eq_iSup_trace_comp`, while the gauge of a
non-compact operator is `∞`. -/
theorem schattenGauge_eq_iSup_trace_comp (X : F →L[𝕜] E) (hX : p = ∞ → IsCompactOperator X) :
    schattenGauge p X = ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : schattenGauge q B ≤ 1),
      ‖(X ∘L B).trace‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun B ⟨_, hB⟩ ↦ iSup_le fun hB1 ↦
    (enorm_trace_comp_le_schattenGauge_mul_of_rank_le p q X hB).trans (mul_le_of_le_one_right' hB1))
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    simp only [schattenGauge_top_of_isCompactOperator (hX rfl), schattenGauge_one]
    exact (enorm_eq_iSup_trace_comp X).le
  -- Compressions to the spans of finite sets of vectors.
  refine (schattenGauge_le_liminf_schattenGauge_of_tendsto p hp
    (T := fun s : Finset F ↦ X ∘L (Submodule.span 𝕜 (s : Set F)).starProjection)
    fun x ↦ (X.continuous.tendsto x).comp (tendsto_starProjection_span_finset_atTop x)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun s ↦ ?_))
  set P := (Submodule.span 𝕜 (s : Set F)).starProjection
  have hc : IsCompactOperator (X ∘L P) :=
    isCompactOperator_of_rank_le (rank_comp_starProjection_le _ (Module.finrank_eq_rank 𝕜 _).ge)
  refine (schattenGauge_le_iSup_trace_comp_of_isCompactOperator p q hp hc).trans ?_
  refine iSup₂_le fun B ⟨k, hk⟩ ↦ iSup_le fun hB ↦ ?_
  -- `Tr ((X P) B) = Tr (X (P B))`, and `‖P B‖_q ≤ ‖B‖_q`.
  have hrank : (P ∘L B).rank ≤ k := by
    rw [toLinearMap_comp]
    exact (LinearMap.rank_comp_le_right _ _).trans hk
  have hP : ‖P‖ₑ ≤ 1 := by simpa [← ofReal_norm] using Submodule.starProjection_norm_le _
  rw [comp_assoc]
  exact enorm_trace_comp_le_iSup X (p := fun B ↦ schattenGauge q B ≤ 1) ⟨k, hrank⟩
    ((schattenGauge_comp_le_left q P B).trans (mul_le_one hP hB))

/-- **Schatten bounds from the trace pairing.** For conjugate exponents `p` and `q`, `‖X‖_p ≤ C`
if and only if `|Tr (X B)| ≤ C ‖B‖_q` for every finite-rank `B`. At `p = ∞` this requires `X` to be
compact, as in `ContinuousLinearMap.schattenGauge_eq_iSup_trace_comp`. -/
theorem schattenGauge_le_iff_enorm_trace_comp_le {X : F →L[𝕜] E}
    (hX : p = ∞ → IsCompactOperator X) {C : ℝ≥0∞} :
    schattenGauge p X ≤ C ↔ ∀ B : E →L[𝕜] F, (∃ k : ℕ, B.rank ≤ k) →
      ‖(X ∘L B).trace‖ₑ ≤ C * schattenGauge q B := by
  refine ⟨fun h B ⟨_, hB⟩ ↦
    (enorm_trace_comp_le_schattenGauge_mul_of_rank_le p q X hB).trans (by gcongr), fun h ↦ ?_⟩
  rw [schattenGauge_eq_iSup_trace_comp p q X hX]
  exact iSup₂_le fun B hB ↦ iSup_le fun hB1 ↦ (h B hB).trans (mul_le_of_le_one_right' hB1)

end Conjugate

/-- **Norming the trace norm.** For a bounded `X`,
`‖X‖₁ = sup { |Tr (X B)| : B of finite rank, ‖B‖ ≤ 1 }` in `[0, ∞]`; in particular `X` is trace
class exactly when these pairings are bounded. -/
theorem nuclearENorm_eq_iSup_trace_comp (X : F →L[𝕜] E) :
    X.nuclearENorm = ⨆ (B : E →L[𝕜] F) (_ : ∃ k : ℕ, B.rank ≤ k) (_ : ‖B‖ ≤ 1),
      ‖(X ∘L B).trace‖ₑ := by
  refine (schattenGauge_one X).symm.trans <|
    (schattenGauge_eq_iSup_trace_comp 1 ∞ X fun h ↦ (ENNReal.one_ne_top h).elim).trans ?_
  refine iSup_congr fun B ↦ iSup_congr fun ⟨k, hB⟩ ↦ ?_
  rw [schattenGauge_top_of_rank_le hB, ← ofReal_norm, ENNReal.ofReal_le_one]

section Conjugate

variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **Hölder's inequality for Schatten classes.** For conjugate exponents `p` and `q`,
`‖X Y‖₁ ≤ ‖X‖_p ‖Y‖_q` in `[0, ∞]`. In particular the product of an operator in `S_p` and an
operator in `S_q` is trace class. -/
theorem nuclearENorm_comp_le_schattenGauge_mul_schattenGauge {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [CompleteSpace G] (X : F →L[𝕜] G) (Y : E →L[𝕜] F) :
    (X ∘L Y).nuclearENorm ≤ schattenGauge p X * schattenGauge q Y := by
  rw [nuclearENorm_eq_iSup_trace_comp (X ∘L Y)]
  refine iSup₂_le fun (B : G →L[𝕜] E) ⟨k, hk⟩ ↦ iSup_le fun hB ↦ ?_
  have hrank : (Y ∘L B).rank ≤ k := by
    rw [toLinearMap_comp, ← Cardinal.lift_le_natCast_iff]
    exact (LinearMap.lift_rank_comp_le_right (B : G →ₗ[𝕜] E) (Y : E →ₗ[𝕜] F)).trans
      (Cardinal.lift_le_natCast_iff.2 hk)
  rw [comp_assoc]
  refine (enorm_trace_comp_le_schattenGauge_mul_of_rank_le p q X hrank).trans ?_
  gcongr
  exact (schattenGauge_comp_le_right q Y B).trans
    (mul_le_of_le_one_right' (by simpa [← ofReal_norm] using hB))

/-- **Hölder's inequality for the trace pairing.** For conjugate exponents `p` and `q`,
`|Tr (X Y)| ≤ ‖X‖_p ‖Y‖_q` in `[0, ∞]`. -/
theorem enorm_trace_comp_le_schattenGauge_mul_schattenGauge (X : F →L[𝕜] E) (Y : E →L[𝕜] F) :
    ‖(X ∘L Y).trace‖ₑ ≤ schattenGauge p X * schattenGauge q Y :=
  (enorm_trace_le _).trans (nuclearENorm_comp_le_schattenGauge_mul_schattenGauge p q X Y)

end Conjugate

end ContinuousLinearMap
