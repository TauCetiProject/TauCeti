/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# Density of finite-rank operators in weighted operator ideals

Let `ω : ℕ → ℝ≥0` be an antitone weight with `ω 0 = 1` and `∑ⱼ ω j = ∞`. The ideal of the weighted
symmetric gauge `TauCeti.SymmetricGauge.weightedGauge` consists of the bounded maps `X` with
`‖X‖_ω = ∑ⱼ ω j aⱼ(X) < ∞`. This file shows that its members are compact and that the finite-rank
operators are dense in it. The Lorentz ideals `L^(p,1)` are the case `ω j = (j + 1) ^ (1 / p - 1)`.

The divergence of `∑ⱼ ω j` cannot be dropped. For the weight `(1, 0, 0, …)` the gauge is the
operator norm, the ideal contains every bounded operator, and finite-rank operators are not dense
in it on an infinite-dimensional space.

* **Compactness.** The approximation numbers `aⱼ(X)` decrease to some `c ≥ 0`, and
  `c ∑ⱼ ω j ≤ ‖X‖_ω < ∞` forces `c = 0`. A map into a Banach space whose approximation numbers
  tend to zero is compact.
* **Norm convergence upgrades to gauge convergence.** If the `A_i` are uniformly bounded by `C`
  and `‖A_i X‖ → 0`, then `aⱼ(A_i X) ≤ min(C aⱼ(X), ‖A_i X‖)`. The series `∑ⱼ ω j aⱼ(A_i X)` is
  therefore dominated by the summable `∑ⱼ C ω j aⱼ(X)` with terms tending to `0`, and tends to
  `0` by dominated convergence.
* **Compressions.** For compact `X`, uniformly bounded strongly null `A_i` give `‖A_i X‖ → 0`.
  Writing `X − Q X P = (1 − Q) X + Q X (1 − P)` and `X (1 − P) = ((1 − P†) X†)†` shows that
  compressions `Q_i X P_i` with `Q_i → 1` and `P_i† → 1` strongly converge to `X` in `‖·‖_ω`.
  Compressing by the orthogonal projections onto spans of finite sets gives finite-rank
  approximations.

## Main results

* `TauCeti.SymmetricGauge.tendsto_singularValue_of_opGauge_weightedGauge_lt_top`,
  `TauCeti.SymmetricGauge.isCompactOperator_of_opGauge_weightedGauge_lt_top`: members of the
  ideal have approximation numbers tending to zero and are compact.
* `TauCeti.SymmetricGauge.tendsto_opGauge_weightedGauge_comp_of_tendsto`: uniformly bounded `A_i`
  with `‖A_i X‖ → 0` give `‖A_i X‖_ω → 0`.
* `TauCeti.SymmetricGauge.tendsto_opGauge_weightedGauge_sub_comp_comp`,
  `TauCeti.SymmetricGauge.tendsto_opGauge_weightedGauge_sub_starProjection_comp_comp`:
  `‖X − Q_i X P_i‖_ω → 0`.
* `TauCeti.SymmetricGauge.exists_rank_le_opGauge_weightedGauge_sub_lt`,
  `TauCeti.SymmetricGauge.dense_setOf_rank_le_weightedGauge`: finite-rank operators are dense in
  the ideal.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, AMS (1969), Chapter III.
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

open Filter ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal Topology

universe u v w

namespace TauCeti.SymmetricGauge

variable {ω : ℕ → ℝ≥0} {ι : Type*} {l : Filter ι}

section General

variable {𝕜 E F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- If `∑ⱼ ω j = ∞`, the approximation numbers of a member of the weighted ideal tend to zero:
`∑ⱼ ω j aⱼ(T) < ∞` implies `aⱼ(T) → 0`. -/
theorem tendsto_singularValue_of_opGauge_weightedGauge_lt_top (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {T : E →L[𝕜] F} (hT : (weightedGauge ω hω hω0).opGauge T < ∞) :
    Tendsto T.singularValue atTop (𝓝 0) := by
  -- The antitone sequence `aⱼ(T)` tends to its infimum `c`, and `c ∑ⱼ ω j ≤ ∑ⱼ ω j aⱼ(T) < ∞`.
  have hc := tendsto_atTop_ciInf T.antitone_singularValue (OrderBot.bddBelow _)
  suffices h : ⨅ j, T.singularValue j = 0 by rwa [h] at hc
  by_contra hc0
  have htop : ∑' j, (ω j : ℝ≥0∞) = ∞ :=
    not_not.1 (mt ENNReal.tsum_coe_ne_top_iff_summable.1 hωs)
  have hle : ∑' j, (ω j : ℝ≥0∞) * ((⨅ j, T.singularValue j : ℝ≥0) : ℝ≥0∞) ≤
      (weightedGauge ω hω hω0).opGauge T := by
    rw [opGauge_weightedGauge]
    exact tsum_le_tsum fun j ↦ by gcongr; exact ciInf_le (OrderBot.bddBelow _) j
  rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (by exact_mod_cast hc0)] at hle
  exact lt_irrefl _ (hle.trans_lt hT)

/-- **Norm convergence upgrades to gauge convergence.** If `‖X‖_ω < ∞` and the operators `A_i`
are uniformly bounded with `‖A_i X‖ → 0`, then `‖A_i X‖_ω → 0`. -/
theorem tendsto_opGauge_weightedGauge_comp_of_tendsto (hω : Antitone ω) (hω0 : ω 0 = 1)
    {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞) {A : ι → F →L[𝕜] F'}
    {C : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C) (hlim : Tendsto (fun i ↦ A i ∘L X) l (𝓝 0)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge (A i ∘L X)) l (𝓝 0) := by
  rw [opGauge_weightedGauge] at hX
  simp_rw [← ENNReal.coe_mul] at hX
  have hsum : Summable fun j ↦ C * (ω j * X.singularValue j) :=
    (ENNReal.tsum_coe_ne_top_iff_summable.1 hX.ne).mul_left C
  -- `ω j aⱼ(A_i X) ≤ C ω j aⱼ(X)`, a summable bound independent of `i`
  have hba (i : ι) (j : ℕ) : ω j * (A i ∘L X).singularValue j ≤ C * (ω j * X.singularValue j) :=
    calc ω j * (A i ∘L X).singularValue j ≤ ω j * (‖A i‖₊ * X.singularValue j) := by
          gcongr; exact (A i).singularValue_comp_le_left X j
      _ ≤ C * (ω j * X.singularValue j) := by
          rw [mul_left_comm]; gcongr; exact hA i
  -- dominated convergence for the real series, termwise `ω j aⱼ(A_i X) ≤ ω j ‖A_i X‖ → 0`
  have hreal : Tendsto (fun i ↦ ∑' j, ((ω j * (A i ∘L X).singularValue j : ℝ≥0) : ℝ)) l
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (NNReal.summable_coe.2 hsum) (fun j ↦ ?_)
      (.of_forall fun i j ↦ ?_)
    · have h := ((tendsto_norm_zero.comp hlim).const_mul (ω j : ℝ))
      rw [mul_zero] at h
      refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ ?_) h
      push_cast
      gcongr
      exact_mod_cast (A i ∘L X).singularValue_le_nnnorm j
    · rw [Real.norm_of_nonneg (by positivity)]
      exact_mod_cast hba i j
  rw [tsum_zero] at hreal
  have hnn : Tendsto (fun i ↦ ∑' j, ω j * (A i ∘L X).singularValue j) l (𝓝 0) :=
    NNReal.tendsto_coe.1 (by simpa only [NNReal.coe_tsum, NNReal.coe_zero] using hreal)
  refine (ENNReal.tendsto_coe.2 hnn).congr fun i ↦ ?_
  rw [opGauge_weightedGauge, ENNReal.coe_tsum (NNReal.summable_of_le (hba i) hsum)]
  simp only [ENNReal.coe_mul]

variable [LocallyCompactSpace 𝕜] {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
  [CompleteSpace F₀]

/-- **Members of a non-summable weighted ideal are compact.** If `∑ⱼ ω j = ∞`, every bounded map
into a Banach space with `∑ⱼ ω j aⱼ(T) < ∞` is a compact operator. -/
theorem isCompactOperator_of_opGauge_weightedGauge_lt_top (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {T : E →L[𝕜] F₀} (hT : (weightedGauge ω hω hω0).opGauge T < ∞) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto_singularValue
    (tendsto_singularValue_of_opGauge_weightedGauge_lt_top hω hω0 hωs hT)

end General

section Normed

variable {𝕜 E F F' : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- If `∑ⱼ ω j = ∞`, `‖X‖_ω < ∞` and the operators `A_i` are uniformly bounded and converge
strongly to `0`, then `‖A_i X‖_ω → 0`. -/
theorem tendsto_opGauge_weightedGauge_comp_of_tendsto_apply (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞)
    {A : ι → F →L[𝕜] F'} {C : ℝ≥0} (hA : ∀ i, ‖A i‖₊ ≤ C)
    (hlim : ∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge (A i ∘L X)) l (𝓝 0) :=
  tendsto_opGauge_weightedGauge_comp_of_tendsto hω hω0 hX hA <|
    tendsto_comp_zero_of_isCompactOperator (C := C) (fun i ↦ hA i) hlim X
      (isCompactOperator_of_opGauge_weightedGauge_lt_top hω hω0 hωs hX)

end Normed

section InnerProductSpace

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w} {E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

/-- If `∑ⱼ ω j = ∞`, `‖X‖_ω < ∞` and the operators `B_i` are uniformly bounded with adjoints
converging strongly to `0`, then `‖X B_i‖_ω → 0`. -/
theorem tendsto_opGauge_weightedGauge_comp_right_of_tendsto_adjoint_apply (hω : Antitone ω)
    (hω0 : ω 0 = 1) (hωs : ¬Summable ω) {X : E →L[𝕜] F}
    (hX : (weightedGauge ω hω hω0).opGauge X < ∞) {B : ι → E' →L[𝕜] E} {C : ℝ≥0}
    (hB : ∀ i, ‖B i‖₊ ≤ C) (hlim : ∀ x, Tendsto (fun i ↦ adjoint (B i) x) l (𝓝 0)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge (X ∘L B i)) l (𝓝 0) := by
  have hB' (i : ι) : ‖(B i)†‖₊ ≤ C := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact_mod_cast hB i
  have := tendsto_opGauge_weightedGauge_comp_of_tendsto_apply hω hω0 hωs
    ((opGauge_adjoint _ X).trans_lt hX) hB' hlim
  refine this.congr fun i ↦ ?_
  rw [← adjoint_comp, opGauge_adjoint]

/-- **Approximation by compressions.** Let `∑ⱼ ω j = ∞` and `‖X‖_ω < ∞`, and let `P_i`, `Q_i` be
uniformly bounded operators such that `Q_i → 1` and `P_i† → 1` strongly. Then
`‖X − Q_i X P_i‖_ω → 0`. -/
theorem tendsto_opGauge_weightedGauge_sub_comp_comp (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞)
    {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F} {C D : ℝ≥0} (hP : ∀ i, ‖P i‖₊ ≤ C)
    (hQ : ∀ i, ‖Q i‖₊ ≤ D) (hPlim : ∀ x, Tendsto (fun i ↦ adjoint (P i) x) l (𝓝 x))
    (hQlim : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge (X - Q i ∘L X ∘L P i)) l (𝓝 0) := by
  set Φ := weightedGauge ω hω hω0
  -- the left remainder `(1 − Q_i) X`, with `‖1 − Q_i‖ ≤ ‖1‖ + ‖Q_i‖`
  have h₁ := tendsto_opGauge_weightedGauge_comp_of_tendsto_apply hω hω0 hωs hX
    (A := fun i ↦ ContinuousLinearMap.id 𝕜 F - Q i)
    (fun i ↦ (nnNorm_sub_le _ _).trans (add_le_add le_rfl (hQ i))) fun y ↦ by
      simpa using (tendsto_const_nhds (x := y)).sub (hQlim y)
  -- the right remainder `X (1 − P_i)`, with `‖1 − P_i‖ ≤ ‖1‖ + ‖P_i‖`
  have h₂ := tendsto_opGauge_weightedGauge_comp_right_of_tendsto_adjoint_apply hω hω0 hωs hX
    (B := fun i ↦ ContinuousLinearMap.id 𝕜 E - P i)
    (fun i ↦ (nnNorm_sub_le _ _).trans (add_le_add le_rfl (hP i))) fun x ↦ by
      simpa [map_sub, adjoint_id] using (tendsto_const_nhds (x := x)).sub (hPlim x)
  have h₃ : Tendsto (fun i ↦ Φ.opGauge ((ContinuousLinearMap.id 𝕜 F - Q i) ∘L X) +
      (D : ℝ≥0∞) * Φ.opGauge (X ∘L (ContinuousLinearMap.id 𝕜 E - P i))) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      h₁.add (ENNReal.Tendsto.const_mul h₂ (Or.inr ENNReal.coe_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ ↦ bot_le)
    fun i ↦ ?_
  have hsplit : X - Q i ∘L X ∘L P i = (ContinuousLinearMap.id 𝕜 F - Q i) ∘L X +
      Q i ∘L (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) ∘L ContinuousLinearMap.id 𝕜 E := by
    ext x
    simp only [sub_apply, coe_comp, Function.comp_apply, coe_id', id_eq, add_apply, map_sub]
    abel
  rw [hsplit]
  refine (Φ.opGauge_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Φ.opGauge_comp_comp_le _ _ _).trans ?_
  calc ‖Q i‖ₑ * Φ.opGauge (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) *
        ‖ContinuousLinearMap.id 𝕜 E‖ₑ
      ≤ ‖Q i‖ₑ * Φ.opGauge (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) * 1 := by
        gcongr
        exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_one.2 norm_id_le)
    _ ≤ D * Φ.opGauge (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) := by
        rw [mul_one, eNorm_eq_nnNorm]
        gcongr
        exact_mod_cast hQ i

/-- **Approximation by compressions to subspaces.** If `∑ⱼ ω j = ∞`, `‖X‖_ω < ∞` and the
orthogonal projections onto the closed subspaces `U_i` of `E` and `V_i` of `F` converge strongly
to the identities, then `‖X − P_{V_i} X P_{U_i}‖_ω → 0`. For finite-dimensional `U_i` and `V_i`
the compressions have finite rank. -/
theorem tendsto_opGauge_weightedGauge_sub_starProjection_comp_comp (hω : Antitone ω)
    (hω0 : ω 0 = 1) (hωs : ¬Summable ω) {X : E →L[𝕜] F}
    (hX : (weightedGauge ω hω hω0).opGauge X < ∞) {U : ι → Submodule 𝕜 E}
    {V : ι → Submodule 𝕜 F} [∀ i, (U i).HasOrthogonalProjection]
    [∀ i, (V i).HasOrthogonalProjection]
    (hU : ∀ x, Tendsto (fun i ↦ (U i).starProjection x) l (𝓝 x))
    (hV : ∀ y, Tendsto (fun i ↦ (V i).starProjection y) l (𝓝 y)) :
    Tendsto (fun i ↦ (weightedGauge ω hω hω0).opGauge
      (X - (V i).starProjection ∘L X ∘L (U i).starProjection)) l (𝓝 0) := by
  refine tendsto_opGauge_weightedGauge_sub_comp_comp hω hω0 hωs hX (C := 1) (D := 1)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun x ↦ ?_) hV
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Submodule.starProjection_norm_le _
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Submodule.starProjection_norm_le _
  · simpa [(isSelfAdjoint_starProjection _).adjoint_eq] using hU x

/-- **Finite-rank approximation in a weighted ideal.** If `∑ⱼ ω j = ∞`, every operator with
`‖X‖_ω < ∞` is approximated in `‖·‖_ω` by finite-rank operators. -/
theorem exists_rank_le_opGauge_weightedGauge_sub_lt (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) {X : E →L[𝕜] F} (hX : (weightedGauge ω hω hω0).opGauge X < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : E →L[𝕜] F) (k : ℕ), Y.rank ≤ k ∧ (weightedGauge ω hω hω0).opGauge (X - Y) < ε := by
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
  obtain ⟨s, hs⟩ := ((tendsto_opGauge_weightedGauge_sub_starProjection_comp_comp hω hω0 hωs hX
    hU hV).eventually (gt_mem_nhds hε)).exists
  refine ⟨(V s).starProjection ∘L X ∘L (U s).starProjection, Module.finrank 𝕜 (U s), ?_, hs⟩
  rw [← comp_assoc]
  exact rank_comp_starProjection_le _ (Module.finrank_eq_rank 𝕜 (U s)).ge

variable (E F) in
/-- **Finite-rank operators are dense in a weighted ideal.** If `∑ⱼ ω j = ∞`, the finite-rank
operators are dense in the normed carrier of the ideal of the weighted gauge of `ω`. -/
theorem dense_setOf_rank_le_weightedGauge (hω : Antitone ω) (hω0 : ω 0 = 1)
    (hωs : ¬Summable ω) :
    Dense {Y : (((weightedGauge ω hω hω0).operatorIdealFamily.{u, v, w} 𝕜).operatorGauge
      E F).Carrier | ∃ k : ℕ, Y.toContinuousLinearMap.rank ≤ k} := by
  refine Metric.dense_iff.2 fun X ε hε ↦ ?_
  obtain ⟨Y, k, hYk, hY⟩ := exists_rank_le_opGauge_weightedGauge_sub_lt hω hω0 hωs
    (by simpa only [OperatorIdealFamily.operatorGauge_apply, operatorIdealFamily_gauge] using
      X.gauge_lt_top) (ENNReal.ofReal_pos.2 hε)
  -- `Y = X − (X − Y)` lies in the ideal, since `X` does and `‖X − Y‖_ω < ε`
  have hXY : X.toContinuousLinearMap - Y ∈
      (((weightedGauge ω hω hω0).operatorIdealFamily.{u, v, w} 𝕜).operatorGauge
        E F).finiteSubmodule :=
    OperatorGauge.mem_finiteSubmodule.2 <| by
      rw [OperatorIdealFamily.operatorGauge_apply, operatorIdealFamily_gauge]
      exact hY.trans ENNReal.ofReal_lt_top
  refine ⟨⟨Y, by simpa using Submodule.sub_mem _ X.mem_finiteSubmodule hXY⟩, ?_, k, hYk⟩
  rw [Metric.mem_ball', dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε,
    OperatorGauge.Carrier.ofReal_norm_eq_gauge, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    OperatorIdealFamily.operatorGauge_apply, operatorIdealFamily_gauge]
  exact hY

end InnerProductSpace

end TauCeti.SymmetricGauge
