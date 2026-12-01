/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Density of finite-rank operators in the Schatten classes

For `1 ≤ p ≤ ∞` and an operator `X` of finite extended Schatten gauge `‖X‖_p`, compressions
`Q_i X P_i` converge to `X` in `‖·‖_p` whenever the `Q_i` and the adjoints `P_i†` are uniformly
bounded and converge strongly to the identity
(`TauCeti.tendsto_schattenGauge_sub_comp_comp`). In particular finite-rank orthogonal
projections increasing strongly to the identities give finite-rank approximations
(`TauCeti.tendsto_schattenGauge_sub_starProjection_comp_comp`), and the finite-rank operators
are dense in every Schatten class (`TauCeti.exists_rank_le_schattenGauge_sub_lt`,
`TauCeti.SchattenClass.dense_setOf_rank_le`).

The proof follows the route of the roadmap. An operator `X` with `‖X‖_p < ∞` is compact, so for
uniformly bounded `A_i` converging strongly to `0` the products `A_i X` converge to `0` in
operator norm (`ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator`). For `p < ∞` the
approximation numbers satisfy `aₙ(A_i X) ≤ min(‖A_i‖ aₙ(X), ‖A_i X‖)`, so the sums
`Σ aₙ(A_i X)^p` are dominated by the summable `Σ (C aₙ(X))^p` with terms tending to `0`, and
tend to `0` by dominated convergence (`TauCeti.tendsto_schattenGauge_comp_of_tendsto`); at
`p = ∞` the gauge of the compact operator `A_i X` is its operator norm. Writing
`X − Q X P = (1 − Q) X + Q X (1 − P)` and `X (1 − P) = ((1 − P†) X†)†` concludes.

## Main results

* `TauCeti.tendsto_schattenGauge_comp_of_tendsto`: uniformly bounded `A_i` with
  `‖A_i X‖ → 0` give `‖A_i X‖_p → 0`.
* `TauCeti.tendsto_schattenGauge_comp_of_tendsto_apply`,
  `TauCeti.tendsto_schattenGauge_comp_right_of_tendsto_apply`: the same for strongly null
  `A_i` on the left, and for `B_i` with strongly null adjoints on the right.
* `TauCeti.tendsto_schattenGauge_sub_comp_comp`,
  `TauCeti.tendsto_schattenGauge_sub_starProjection_comp_comp`: `‖X − Q_i X P_i‖_p → 0`.
* `TauCeti.exists_rank_le_schattenGauge_sub_lt`, `TauCeti.SchattenClass.dense_setOf_rank_le`:
  finite-rank operators are dense in `S_p`.
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  {ι : Type*} {l : Filter ι}

/-- An operator of finite extended Schatten gauge is compact. -/
theorem isCompactOperator_of_schattenGauge_lt_top {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) : IsCompactOperator X :=
  (schattenGauge_top_lt_top_iff X).1 ((schattenGauge_le_of_le p le_top X).trans_lt hX)

/-- **Norm convergence upgrades to gauge convergence.** If `‖X‖_p < ∞` and the operators `A_i`
are uniformly bounded with `‖A_i X‖ → 0`, then `‖A_i X‖_p → 0`. -/
theorem tendsto_schattenGauge_comp_of_tendsto {X : E →L[𝕜] F} (hX : schattenGauge p X < ∞)
    {A : ι → F →L[𝕜] F'} {C : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C)
    (hlim : Tendsto (fun i ↦ A i ∘L X) l (𝓝 0)) :
    Tendsto (fun i ↦ schattenGauge p (A i ∘L X)) l (𝓝 0) := by
  have hXc := isCompactOperator_of_schattenGauge_lt_top p hX
  by_cases hp' : p = ∞
  · subst hp'
    have h := ENNReal.tendsto_ofReal (tendsto_norm_zero.comp hlim)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun i ↦ ?_
    rw [schattenGauge_top_of_isCompactOperator (hXc.clm_comp (A i)), Function.comp_apply,
      ofReal_norm]
  have hp1 : 1 ≤ p.toReal := (ENNReal.dichotomy p).resolve_left hp'
  set r := p.toReal
  have hr0 : 0 < r := zero_lt_one.trans_le hp1
  have hsum : Summable fun n ↦ X.singularValue n ^ r := by
    simpa only [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply] using
      (mem_finiteSubmodule_schattenOperatorGauge_iff p hp' X).1
        (OperatorGauge.mem_finiteSubmodule.2 (by rwa [schattenOperatorGauge_apply]))
  -- the real-valued terms `aₙ(A_i X)^r` and their dominating sequence `(C aₙ(X))^r`
  set f : ι → ℕ → ℝ := fun i n ↦ ((A i ∘L X).singularValue n : ℝ) ^ r with hf
  set b : ℕ → ℝ := fun n ↦ (C : ℝ) ^ r * (X.singularValue n : ℝ) ^ r with hb
  have hbsum : Summable b := by
    simpa [hb] using (NNReal.summable_coe.2 hsum).mul_left ((C : ℝ) ^ r)
  have hfb (i : ι) (n : ℕ) : ‖f i n‖ ≤ b n := by
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [hb]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hr0.le
    exact_mod_cast ((A i).singularValue_comp_le_left X n).trans
      (mul_le_mul_of_nonneg_right (hA i) (by positivity))
  have hf0 (n : ℕ) : Tendsto (f · n) l (𝓝 0) := by
    have hn : Tendsto (fun i ↦ ((A i ∘L X).singularValue n : ℝ)) l (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ ?_) (tendsto_norm_zero.comp hlim)
      exact_mod_cast (A i ∘L X).singularValue_le_nnnorm n
    simpa [hf, Real.zero_rpow hr0.ne'] using hn.rpow_const (Or.inr hr0.le)
  have htsum : Tendsto (fun i ↦ ∑' n, f i n) l (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hbsum hf0 (Eventually.of_forall hfb)
  have heq (i : ι) : schattenGauge p (A i ∘L X) =
      ENNReal.ofReal (∑' n, f i n) ^ (1 / r) := by
    rw [schattenGauge_eq_tsum_of_ne_top p hp',
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        (hbsum.of_norm_bounded (hfb i))]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [hf, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le, ENNReal.ofReal_coe_nnreal]
  simp_rw [heq]
  have hofReal := ENNReal.tendsto_ofReal htsum
  rw [ENNReal.ofReal_zero] at hofReal
  have hcont := ((ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0).comp hofReal
  rwa [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.2 hr0)] at hcont

/-- If `‖X‖_p < ∞` and the operators `A_i` are uniformly bounded and converge strongly to `0`,
then `‖A_i X‖_p → 0`. -/
theorem tendsto_schattenGauge_comp_of_tendsto_apply {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) {A : ι → F →L[𝕜] F'} {C : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C)
    (hlim : ∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) :
    Tendsto (fun i ↦ schattenGauge p (A i ∘L X)) l (𝓝 0) :=
  tendsto_schattenGauge_comp_of_tendsto p hX hA <|
    tendsto_comp_zero_of_isCompactOperator (C := C) (fun i ↦ hA i) hlim X
      (isCompactOperator_of_schattenGauge_lt_top p hX)

/-- If `‖X‖_p < ∞` and the operators `B_i` are uniformly bounded with adjoints converging
strongly to `0`, then `‖X B_i‖_p → 0`. -/
theorem tendsto_schattenGauge_comp_right_of_tendsto_apply {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) {B : ι → E' →L[𝕜] E} {C : ℝ≥0} (hB : ∀ i, ‖B i‖₊ ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ adjoint (B i) x) l (𝓝 0)) :
    Tendsto (fun i ↦ schattenGauge p (X ∘L B i)) l (𝓝 0) := by
  have hB' (i : ι) : ‖(B i)†‖₊ ≤ C := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact_mod_cast hB i
  have := tendsto_schattenGauge_comp_of_tendsto_apply p
    ((schattenGauge_adjoint p X).trans_lt hX) hB' hlim
  refine this.congr fun i ↦ ?_
  rw [← adjoint_comp, schattenGauge_adjoint]

omit [CompleteSpace E] in
variable (𝕜 E) in
private theorem nnNorm_id_le' : ‖ContinuousLinearMap.id 𝕜 E‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  exact norm_id_le

/-- **Approximation by compressions.** Let `‖X‖_p < ∞`, and let `P_i`, `Q_i` be uniformly
bounded operators such that `Q_i → 1` and `P_i† → 1` strongly. Then `‖X − Q_i X P_i‖_p → 0`. -/
theorem tendsto_schattenGauge_sub_comp_comp {X : E →L[𝕜] F} (hX : schattenGauge p X < ∞)
    {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F} {C D : ℝ≥0} (hP : ∀ i, ‖P i‖₊ ≤ C)
    (hQ : ∀ i, ‖Q i‖₊ ≤ D) (hPlim : ∀ x, Tendsto (fun i ↦ adjoint (P i) x) l (𝓝 x))
    (hQlim : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) :
    Tendsto (fun i ↦ schattenGauge p (X - Q i ∘L X ∘L P i)) l (𝓝 0) := by
  -- the left remainder `(1 − Q_i) X`
  have hQ' (i : ι) : ‖ContinuousLinearMap.id 𝕜 F - Q i‖₊ ≤ 1 + D :=
    (nnNorm_sub_le _ _).trans (add_le_add (nnNorm_id_le' 𝕜 F) (hQ i))
  have h₁ := tendsto_schattenGauge_comp_of_tendsto_apply p hX hQ' fun y ↦ by
    simpa using (tendsto_const_nhds (x := y)).sub (hQlim y)
  -- the right remainder `X (1 − P_i)`
  have hP' (i : ι) : ‖ContinuousLinearMap.id 𝕜 E - P i‖₊ ≤ 1 + C :=
    (nnNorm_sub_le _ _).trans (add_le_add (nnNorm_id_le' 𝕜 E) (hP i))
  have h₂ := tendsto_schattenGauge_comp_right_of_tendsto_apply p hX hP' fun x ↦ by
    simpa [map_sub, adjoint_id] using (tendsto_const_nhds (x := x)).sub (hPlim x)
  have h₃ : Tendsto (fun i ↦ schattenGauge p ((ContinuousLinearMap.id 𝕜 F - Q i) ∘L X) +
      (D : ℝ≥0∞) * schattenGauge p (X ∘L (ContinuousLinearMap.id 𝕜 E - P i))) l (𝓝 0) := by
    simpa using h₁.add (ENNReal.Tendsto.const_mul h₂ (Or.inr ENNReal.coe_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ ↦ bot_le)
    fun i ↦ ?_
  have hsplit : X - Q i ∘L X ∘L P i = (ContinuousLinearMap.id 𝕜 F - Q i) ∘L X +
      Q i ∘L (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) ∘L ContinuousLinearMap.id 𝕜 E := by
    ext x
    simp only [sub_apply, coe_comp, Function.comp_apply, coe_id', id_eq, add_apply, map_sub]
    abel
  rw [hsplit]
  refine (schattenGauge_add_le p _ _).trans (add_le_add le_rfl ?_)
  refine (schattenGauge_comp_comp_le p _ _ _).trans ?_
  calc ‖Q i‖ₑ * schattenGauge p (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) *
        ‖ContinuousLinearMap.id 𝕜 E‖ₑ
      ≤ (D : ℝ≥0∞) * schattenGauge p (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) * 1 := by
        gcongr
        · rw [eNorm_eq_nnNorm]
          exact_mod_cast hQ i
        · rw [eNorm_eq_nnNorm]
          exact_mod_cast nnNorm_id_le' 𝕜 E
    _ = _ := mul_one _

/-- **Approximation by compressions to subspaces.** If `‖X‖_p < ∞` and the orthogonal
projections onto the closed subspaces `U_i` of `E` and `V_i` of `F` converge strongly to the
identities, then `‖X − P_{V_i} X P_{U_i}‖_p → 0`. For finite-dimensional `U_i` and `V_i` the
compressions have finite rank. -/
theorem tendsto_schattenGauge_sub_starProjection_comp_comp {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) {U : ι → Submodule 𝕜 E} {V : ι → Submodule 𝕜 F}
    [∀ i, (U i).HasOrthogonalProjection] [∀ i, (V i).HasOrthogonalProjection]
    (hU : ∀ x, Tendsto (fun i ↦ (U i).starProjection x) l (𝓝 x))
    (hV : ∀ y, Tendsto (fun i ↦ (V i).starProjection y) l (𝓝 y)) :
    Tendsto (fun i ↦ schattenGauge p (X - (V i).starProjection ∘L X ∘L (U i).starProjection))
      l (𝓝 0) := by
  refine tendsto_schattenGauge_sub_comp_comp p hX (C := 1) (D := 1)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun x ↦ ?_) hV
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Submodule.starProjection_norm_le _
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Submodule.starProjection_norm_le _
  · simpa [(isSelfAdjoint_starProjection _).adjoint_eq] using hU x

omit [CompleteSpace E] [CompleteSpace F] in
/-- The compression of an operator to a finite-dimensional subspace of the target has rank at
most the dimension of that subspace. -/
theorem rank_starProjection_comp_le (V : Submodule 𝕜 F) [FiniteDimensional 𝕜 V]
    (Y : E →L[𝕜] F) : (V.starProjection ∘L Y).rank ≤ Module.finrank 𝕜 V := by
  have h : V.starProjection ∘L Y = V.subtypeL ∘L (V.orthogonalProjectionOnto ∘L Y) := by
    rfl
  rw [h]
  refine rank_comp_le_of_rank_le _ ?_
  rw [Module.finrank_eq_rank]
  exact LinearMap.rank_le_range _

/-- **Finite-rank operators are dense in `S_p`.** Every operator of finite extended Schatten
gauge is approximated in `‖·‖_p` by finite-rank operators. -/
theorem exists_rank_le_schattenGauge_sub_lt {X : E →L[𝕜] F} (hX : schattenGauge p X < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : E →L[𝕜] F) (k : ℕ), Y.rank ≤ k ∧ schattenGauge p (X - Y) < ε := by
  classical
  let U : Finset E × Finset F → Submodule 𝕜 E := fun s ↦ Submodule.span 𝕜 (s.1 : Set E)
  let V : Finset E × Finset F → Submodule 𝕜 F := fun s ↦ Submodule.span 𝕜 (s.2 : Set F)
  have hU (x : E) : Tendsto (fun s ↦ (U s).starProjection x) atTop (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({x}, ∅)] with s hs
    refine (Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ?_)).symm
    exact Finset.singleton_subset_iff.1 hs.1
  have hV (y : F) : Tendsto (fun s ↦ (V s).starProjection y) atTop (𝓝 y) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (∅, {y})] with s hs
    refine (Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ?_)).symm
    exact Finset.singleton_subset_iff.1 hs.2
  obtain ⟨s, hs⟩ := ((tendsto_schattenGauge_sub_starProjection_comp_comp p hX hU hV).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨(V s).starProjection ∘L X ∘L (U s).starProjection, Module.finrank 𝕜 (V s), ?_, hs⟩
  exact rank_starProjection_comp_le (V s) _

/-- **Finite-rank operators are dense in every Schatten class** `S_p(E, F)`, `1 ≤ p ≤ ∞`. -/
theorem SchattenClass.dense_setOf_rank_le :
    Dense {Y : SchattenClass 𝕜 p E F | ∃ k : ℕ, Y.toContinuousLinearMap.rank ≤ k} := by
  refine Metric.dense_iff.2 fun X ε hε ↦ ?_
  obtain ⟨Y, k, hYk, hY⟩ := exists_rank_le_schattenGauge_sub_lt p (by simpa using X.gauge_lt_top)
    (ENNReal.ofReal_pos.2 hε)
  have hYfin : schattenOperatorGauge p E F Y < ∞ := by
    simpa only [schattenOperatorGauge_apply] using schattenGauge_lt_top_of_rank_le p hYk
  refine ⟨⟨Y, OperatorGauge.mem_finiteSubmodule.2 hYfin⟩, ?_, k, hYk⟩
  rw [Metric.mem_ball, dist_eq_norm, OperatorGauge.Carrier.norm_def,
    ← ENNReal.ofReal_lt_ofReal_iff hε,
    ENNReal.ofReal_toReal (OperatorGauge.Carrier.gauge_lt_top _).ne,
    OperatorGauge.Carrier.toContinuousLinearMap_sub, ← OperatorGauge.map_neg, neg_sub,
    schattenOperatorGauge_apply]
  exact hY

end TauCeti
