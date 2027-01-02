/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.InnerProductSpace.Projection.EuclideanSpace
import TauCeti.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Density of finite-rank operators in the Schatten classes

For `1 ≤ p ≤ ∞` and an operator `X` of finite extended Schatten gauge `‖X‖_p`, the products
`A_i X B_i` converge to `A₀ X B₀` in `‖·‖_p` whenever the `A_i` and the `B_i` are uniformly
bounded, `A_i → A₀` strongly and `B_i† → B₀†` strongly
(`TauCeti.tendsto_schattenGauge_comp_comp_sub_comp_comp`). For `A₀` and `B₀` the identities,
compressions `Q_i X P_i` converge to `X` (`TauCeti.tendsto_schattenGauge_sub_comp_comp`). In
particular finite-rank orthogonal
projections increasing strongly to the identities give finite-rank approximations
(`TauCeti.tendsto_schattenGauge_sub_starProjection_comp_comp`), and the finite-rank operators
are dense in every Schatten class (`TauCeti.exists_rank_le_schattenGauge_sub_lt`,
`TauCeti.SchattenClass.dense_setOf_rank_le`).

The proof goes through compactness of operators of finite gauge. An operator `X` with
`‖X‖_p < ∞` is compact (`TauCeti.isCompactOperator_of_schattenGauge_lt_top`), so for uniformly
bounded `A_i` converging strongly to `0` the products `A_i X` converge to `0` in operator norm
(`ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator`). For `p < ∞` the
approximation numbers satisfy `aₙ(A_i X) ≤ min(‖A_i‖ aₙ(X), ‖A_i X‖)`, so the sums
`Σ aₙ(A_i X)^p` are dominated by the summable `Σ (C aₙ(X))^p` with terms tending to `0`, and
tend to `0` by dominated convergence (`TauCeti.tendsto_schattenGauge_comp_of_tendsto`); at
`p = ∞` the gauge of the compact operator `A_i X` is its operator norm. Writing
`A X B − A₀ X B₀ = (A − A₀) X B + A₀ X (B − B₀)` and `X (B − B₀) = ((B − B₀)† X†)†` concludes.

## Main results

* `TauCeti.tendsto_schattenGauge_comp_of_tendsto`: uniformly bounded `A_i` with
  `‖A_i X‖ → 0` give `‖A_i X‖_p → 0`.
* `TauCeti.tendsto_schattenGauge_comp_of_tendsto_apply`,
  `TauCeti.tendsto_schattenGauge_comp_right_of_tendsto_adjoint_apply`: the same for strongly null
  `A_i` on the left, and for `B_i` with strongly null adjoints on the right.
* `TauCeti.tendsto_schattenGauge_comp_comp_sub_comp_comp`: `‖A_i X B_i − A₀ X B₀‖_p → 0`.
* `TauCeti.tendsto_schattenGauge_sub_comp_comp`,
  `TauCeti.tendsto_schattenGauge_sub_starProjection_comp_comp`: `‖X − Q_i X P_i‖_p → 0`.
* `TauCeti.exists_rank_le_schattenGauge_sub_lt`, `TauCeti.SchattenClass.dense_setOf_rank_le`:
  finite-rank operators are dense in `S_p`.
* `TauCeti.SchattenClass.dense_setOf_exists_schattenClassMap`: tuples supported in a common
  finite-dimensional corner are dense in the product topology.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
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
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le ((ENNReal.dichotomy p).resolve_left hp')
  have hsum := summable_singularValue_rpow_of_schattenGauge_lt_top p hp' hX
  -- dominated convergence for `(Σ aₙ(A_i X)^p)^(1/p)`, dominated by `aₙ(A_i X) ≤ C aₙ(X)`
  have hba (i : ι) (n : ℕ) : ((A i ∘L X).singularValue n : ℝ) ≤ C * X.singularValue n := by
    exact_mod_cast ((A i).singularValue_comp_le_left X n).trans
      (mul_le_mul_of_nonneg_right (hA i) (by positivity))
  have ha : Summable fun n ↦ ((C : ℝ) * X.singularValue n) ^ p.toReal := by
    simpa [Real.mul_rpow] using (NNReal.summable_coe.2 hsum).mul_left ((C : ℝ) ^ p.toReal)
  have h := ENNReal.tendsto_ofReal <| tendsto_tsum_rpow_rpow_of_dominated hr0
    (fun _ _ ↦ by positivity) hba (fun n ↦ squeeze_zero (fun _ ↦ by positivity)
      (fun i ↦ by exact_mod_cast (A i ∘L X).singularValue_le_nnnorm n)
      (tendsto_norm_zero.comp hlim)) ha
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun i ↦ ?_
  rw [schattenGauge_eq_ofReal_tsum p hp' (ha.of_nonneg_of_le (fun n ↦ by positivity)
    fun n ↦ Real.rpow_le_rpow (by positivity) (hba i n) hr0.le)]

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
theorem tendsto_schattenGauge_comp_right_of_tendsto_adjoint_apply {X : E →L[𝕜] F}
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

/-- **Two-sided strong convergence gives gauge convergence.** Let `‖X‖_p < ∞`, and let `A_i`,
`B_i` be uniformly bounded operators with `A_i → A₀` and `B_i† → B₀†` strongly. Then
`‖A_i X B_i − A₀ X B₀‖_p → 0`. -/
theorem tendsto_schattenGauge_comp_comp_sub_comp_comp {X : E →L[𝕜] F}
    (hX : schattenGauge p X < ∞) {A : ι → F →L[𝕜] F'} {B : ι → E' →L[𝕜] E}
    {A₀ : F →L[𝕜] F'} {B₀ : E' →L[𝕜] E} {C D : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C)
    (hB : ∀ i, ‖B i‖₊ ≤ D) (hAlim : ∀ y, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y)))
    (hBlim : ∀ x, Tendsto (fun i ↦ adjoint (B i) x) l (𝓝 (adjoint B₀ x))) :
    Tendsto (fun i ↦ schattenGauge p (A i ∘L X ∘L B i - A₀ ∘L X ∘L B₀)) l (𝓝 0) := by
  -- the left remainder `(A_i − A₀) X`, with `‖A_i − A₀‖ ≤ ‖A_i‖ + ‖A₀‖`
  have h₁ := tendsto_schattenGauge_comp_of_tendsto_apply p hX (A := fun i ↦ A i - A₀)
    (fun i ↦ (nnNorm_sub_le _ _).trans (add_le_add_left (hA i) _)) fun y ↦ by
      simpa using (hAlim y).sub_const (A₀ y)
  -- the right remainder `X (B_i − B₀)`, with `‖B_i − B₀‖ ≤ ‖B_i‖ + ‖B₀‖`
  have h₂ := tendsto_schattenGauge_comp_right_of_tendsto_adjoint_apply p hX
    (B := fun i ↦ B i - B₀) (fun i ↦ (nnNorm_sub_le _ _).trans (add_le_add_left (hB i) _))
    fun x ↦ by simpa [map_sub] using (hBlim x).sub_const (adjoint B₀ x)
  have h₃ : Tendsto (fun i ↦ schattenGauge p ((A i - A₀) ∘L X) * D +
      ‖A₀‖ₑ * schattenGauge p (X ∘L (B i - B₀))) l (𝓝 0) := by
    simpa using (ENNReal.Tendsto.mul_const h₁ (Or.inr ENNReal.coe_ne_top)).add
      (ENNReal.Tendsto.const_mul h₂ (Or.inr eNorm_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ ↦ bot_le)
    fun i ↦ ?_
  have hsplit : A i ∘L X ∘L B i - A₀ ∘L X ∘L B₀ =
      ((A i - A₀) ∘L X) ∘L B i + A₀ ∘L (X ∘L (B i - B₀)) := by
    simp only [sub_comp, comp_sub, comp_assoc]
    abel
  rw [hsplit]
  refine (schattenGauge_add_le p _ _).trans (add_le_add ?_ (schattenGauge_comp_le_left p _ _))
  refine (schattenGauge_comp_le_right p _ _).trans (mul_le_mul_right ?_ _)
  rw [eNorm_eq_nnNorm]
  exact_mod_cast hB i

/-- **Approximation by compressions.** Let `‖X‖_p < ∞`, and let `P_i`, `Q_i` be uniformly
bounded operators such that `Q_i → 1` and `P_i† → 1` strongly. Then `‖X − Q_i X P_i‖_p → 0`. -/
theorem tendsto_schattenGauge_sub_comp_comp {X : E →L[𝕜] F} (hX : schattenGauge p X < ∞)
    {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F} {C D : ℝ≥0} (hP : ∀ i, ‖P i‖₊ ≤ C)
    (hQ : ∀ i, ‖Q i‖₊ ≤ D) (hPlim : ∀ x, Tendsto (fun i ↦ adjoint (P i) x) l (𝓝 x))
    (hQlim : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) :
    Tendsto (fun i ↦ schattenGauge p (X - Q i ∘L X ∘L P i)) l (𝓝 0) := by
  have h := tendsto_schattenGauge_comp_comp_sub_comp_comp p hX (A₀ := ContinuousLinearMap.id 𝕜 F)
    (B₀ := ContinuousLinearMap.id 𝕜 E) hQ hP hQlim (by simpa [adjoint_id] using hPlim)
  refine h.congr fun i ↦ ?_
  rw [id_comp, comp_id, ← neg_sub, ← schattenOperatorGauge_apply, OperatorGauge.map_neg,
    schattenOperatorGauge_apply]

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

/-- **Finite-rank operators are dense in `S_p`.** Every operator of finite extended Schatten
gauge is approximated in `‖·‖_p` by finite-rank operators, none of whose Schatten gauges exceeds
that of the operator. -/
theorem exists_rank_le_schattenGauge_sub_lt {X : E →L[𝕜] F} (hX : schattenGauge p X < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : E →L[𝕜] F) (k : ℕ), Y.rank ≤ k ∧ schattenGauge p (X - Y) < ε ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], schattenGauge q Y ≤ schattenGauge q X := by
  classical
  let U : Finset E × Finset F → Submodule 𝕜 E := fun s ↦ Submodule.span 𝕜 (s.1 : Set E)
  let V : Finset E × Finset F → Submodule 𝕜 F := fun s ↦ Submodule.span 𝕜 (s.2 : Set F)
  have hfst : Tendsto (Prod.fst : Finset E × Finset F → Finset E) atTop atTop :=
    tendsto_atTop_atTop_of_monotone monotone_fst fun s ↦ ⟨(s, ∅), le_rfl⟩
  have hsnd : Tendsto (Prod.snd : Finset E × Finset F → Finset F) atTop atTop :=
    tendsto_atTop_atTop_of_monotone monotone_snd fun s ↦ ⟨(∅, s), le_rfl⟩
  have hU (x : E) : Tendsto (fun s ↦ (U s).starProjection x) atTop (𝓝 x) :=
    (tendsto_starProjection_span_finset_atTop x).comp hfst
  have hV (y : F) : Tendsto (fun s ↦ (V s).starProjection y) atTop (𝓝 y) :=
    (tendsto_starProjection_span_finset_atTop y).comp hsnd
  obtain ⟨s, hs⟩ := ((tendsto_schattenGauge_sub_starProjection_comp_comp p hX hU hV).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨(V s).starProjection ∘L X ∘L (U s).starProjection, Module.finrank 𝕜 (U s), ?_, hs,
    fun q _ ↦ schattenGauge_comp_comp_le_of_norm_le_one q (Submodule.starProjection_norm_le _)
      (Submodule.starProjection_norm_le _) X⟩
  rw [← comp_assoc]
  exact rank_comp_starProjection_le _ (Module.finrank_eq_rank 𝕜 (U s)).ge

/-- **Finite-rank operators are dense in every Schatten class** `S_p(E, F)`, `1 ≤ p ≤ ∞`. -/
theorem SchattenClass.dense_setOf_rank_le :
    Dense {Y : SchattenClass 𝕜 p E F | ∃ k : ℕ, Y.toContinuousLinearMap.rank ≤ k} := by
  refine Metric.dense_iff.2 fun X ε hε ↦ ?_
  obtain ⟨Y, k, hYk, hY, -⟩ := exists_rank_le_schattenGauge_sub_lt p (by simpa using X.gauge_lt_top)
    (ENNReal.ofReal_pos.2 hε)
  have hYfin : schattenOperatorGauge p E F Y < ∞ := by
    simpa only [schattenOperatorGauge_apply] using schattenGauge_lt_top_of_rank_le p hYk
  refine ⟨⟨Y, OperatorGauge.mem_finiteSubmodule.2 hYfin⟩, ?_, k, hYk⟩
  rw [Metric.mem_ball', dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm,
    SchattenClass.enorm_eq_schattenGauge]
  simpa using hY

/-- Finite-rank operators have dense image in the Schatten norm for `1 ≤ p ≤ ∞`. -/
theorem denseRange_finiteRankToSchatten :
    DenseRange (finiteRankToSchatten (𝕜 := 𝕜) (E := E) (F := F) p) := by
  apply (SchattenClass.dense_setOf_rank_le p).mono
  intro A hA
  refine ⟨⟨A.toContinuousLinearMap, (mem_finiteRange_iff_exists_rank_le ..).mpr hA⟩, ?_⟩
  exact OperatorGauge.Carrier.ext (toContinuousLinearMap_finiteRankToSchatten p _)

/-- For `1 ≤ p ≤ q ≤ ∞`, the image of `S_p(E, F)` is dense in `S_q(E, F)` since it
contains all finite-rank operators. -/
theorem SchattenClass.denseRange_inclusion {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) : DenseRange (inclusion (𝕜 := 𝕜) (E := E) (F := F) hpq) := by
  apply (denseRange_finiteRankToSchatten q).mono
  rintro _ ⟨A, rfl⟩
  exact ⟨finiteRankToSchatten p A, inclusion_finiteRankToSchatten hpq A⟩

/-- **Finite tuples in `S_p` are limits of tuples of matrices.** The finite tuples in `S_p(E, F)`
whose members all have the form `V Yᵢ W†`, for operators `Yᵢ` between Euclidean spaces and
isometries `V` and `W` that do not depend on `i`, are dense. -/
theorem SchattenClass.dense_setOf_exists_schattenClassMap :
    Dense {X : ι → SchattenClass 𝕜 p E F | ∃ (m n : ℕ) (V : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] F)
      (W : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] E)
      (Y : ι → SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin m)) (EuclideanSpace 𝕜 (Fin n))),
        X = fun i ↦ V.schattenClassMap W (Y i)} := by
  classical
  intro X
  -- Compress to the spans of finite sets of vectors.
  let U : Finset E × Finset F → Submodule 𝕜 E := fun s ↦ Submodule.span 𝕜 (s.1 : Set E)
  let U' : Finset E × Finset F → Submodule 𝕜 F := fun s ↦ Submodule.span 𝕜 (s.2 : Set F)
  choose m W hW using fun s ↦ (U s).exists_linearIsometry_comp_adjoint_eq_starProjection
  choose n V hV using fun s ↦ (U' s).exists_linearIsometry_comp_adjoint_eq_starProjection
  let Y (s : Finset E × Finset F) (i : ι) :=
    SchattenClass.compCompₗ ((V s).toContinuousLinearMap†) (W s).toContinuousLinearMap (X i)
  refine mem_closure_of_tendsto (b := atTop ×ˢ atTop)
    (f := fun s i ↦ (V s).schattenClassMap (W s) (Y s i))
    (tendsto_pi_nhds.2 fun i ↦ ?_) (.of_forall fun s ↦ ⟨m s, n s, V s, W s, Y s, rfl⟩)
  have h := tendsto_schattenGauge_sub_starProjection_comp_comp p
    (l := atTop ×ˢ atTop) (U := U) (V := U')
    (X := (X i).toContinuousLinearMap) (by simpa using (X i).gauge_lt_top)
    (fun x ↦ (tendsto_starProjection_span_finset_atTop (𝕜 := 𝕜) x).comp tendsto_fst)
    (fun y ↦ (tendsto_starProjection_span_finset_atTop (𝕜 := 𝕜) y).comp tendsto_snd)
  refine (SchattenClass.tendsto_iff_tendsto_schattenGauge_sub p).2 (h.congr fun s ↦ ?_)
  have hcorner : ((V s).schattenClassMap (W s) (Y s i)).toContinuousLinearMap =
      (U' s).starProjection ∘L (X i).toContinuousLinearMap ∘L (U s).starProjection := by
    simp only [LinearIsometry.toContinuousLinearMap_schattenClassMap, Y,
      SchattenClass.toContinuousLinearMap_compCompₗ, ← hW, ← hV, comp_assoc]
  rw [hcorner, ← neg_sub, ← schattenOperatorGauge_apply, OperatorGauge.map_neg,
    schattenOperatorGauge_apply]

end TauCeti
