/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Carrier
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# Density of finite-rank operators in symmetrically normed ideals

Let `Φ` be a symmetric gauge and `X` a bounded operator between Hilbert spaces with finite
induced gauge `Φ(X) < ∞`. Suppose that `Φ(A_i X) → 0` for every uniformly bounded net `A_i`
converging strongly to `0`, and that the same holds for the adjoint `X†`. This file shows that
compressions `Q_i X P_i` with `Q_i → 1` and `P_i† → 1` strongly then converge to `X` in `Φ`, and
deduces that the finite-rank operators are dense in the ideal of `Φ` when every member has this
property.

The hypothesis is genuinely needed: the supremum gauge induces the operator norm, whose ideal
contains every bounded operator, and finite-rank operators are not dense in it on an
infinite-dimensional space. For a weighted gauge with non-summable weights it holds by dominated
convergence (`TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Weighted.Density`).

The argument writes `X − Q X P = (1 − Q) X + Q X (1 − P)` and `X (1 − P) = ((1 − P†) X†)†`, and
compresses by the orthogonal projections onto spans of finite sets to obtain finite-rank
approximations. It is the argument of `TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density`,
stated for an arbitrary symmetric gauge.

## Main results

* `TauCeti.SymmetricGauge.tendsto_opGauge_comp_right_of_tendsto_adjoint_apply`: `Φ(X B_i) → 0`
  for uniformly bounded `B_i` whose adjoints converge strongly to `0`.
* `TauCeti.SymmetricGauge.tendsto_opGauge_sub_comp_comp`,
  `TauCeti.SymmetricGauge.tendsto_opGauge_sub_starProjection_comp_comp`: `Φ(X − Q_i X P_i) → 0`.
* `TauCeti.SymmetricGauge.exists_rank_le_opGauge_sub_lt`,
  `TauCeti.SymmetricGauge.dense_setOf_rank_le_operatorIdealFamily`: finite-rank operators are
  dense in the ideal.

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

variable (Φ : SymmetricGauge) {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w} {E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  {ι : Type*} {l : Filter ι}

/-- Let `X` be an operator such that `Φ(A_i X†) → 0` for uniformly bounded `A_i` converging
strongly to `0`. If the operators `B_i` are uniformly bounded with adjoints converging strongly to
`0`, then `Φ(X B_i) → 0`. -/
theorem tendsto_opGauge_comp_right_of_tendsto_adjoint_apply {X : E →L[𝕜] F}
    (hX : ∀ {A : ι → E →L[𝕜] E'} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
      (∀ x, Tendsto (fun i ↦ A i x) l (𝓝 0)) →
        Tendsto (fun i ↦ Φ.opGauge (A i ∘L adjoint X)) l (𝓝 0))
    {B : ι → E' →L[𝕜] E} {C : ℝ≥0} (hB : ∀ i, ‖B i‖₊ ≤ C)
    (hlim : ∀ x, Tendsto (fun i ↦ adjoint (B i) x) l (𝓝 0)) :
    Tendsto (fun i ↦ Φ.opGauge (X ∘L B i)) l (𝓝 0) := by
  have hB' (i : ι) : ‖(B i)†‖₊ ≤ C := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, LinearIsometryEquiv.norm_map]
    exact_mod_cast hB i
  refine (hX hB' hlim).congr fun i ↦ ?_
  rw [← adjoint_comp, opGauge_adjoint]

/-- **Approximation by compressions.** Let `X` be an operator such that `Φ(A_i X) → 0` and
`Φ(A'_i X†) → 0` for uniformly bounded `A_i`, `A'_i` converging strongly to `0`. If `P_i`, `Q_i`
are uniformly bounded operators such that `Q_i → 1` and `P_i† → 1` strongly, then
`Φ(X − Q_i X P_i) → 0`. -/
theorem tendsto_opGauge_sub_comp_comp {X : E →L[𝕜] F}
    (hX : ∀ {A : ι → F →L[𝕜] F} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
      (∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) → Tendsto (fun i ↦ Φ.opGauge (A i ∘L X)) l (𝓝 0))
    (hX' : ∀ {A : ι → E →L[𝕜] E} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
      (∀ x, Tendsto (fun i ↦ A i x) l (𝓝 0)) →
        Tendsto (fun i ↦ Φ.opGauge (A i ∘L adjoint X)) l (𝓝 0))
    {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F} {C D : ℝ≥0} (hP : ∀ i, ‖P i‖₊ ≤ C)
    (hQ : ∀ i, ‖Q i‖₊ ≤ D) (hPlim : ∀ x, Tendsto (fun i ↦ adjoint (P i) x) l (𝓝 x))
    (hQlim : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) :
    Tendsto (fun i ↦ Φ.opGauge (X - Q i ∘L X ∘L P i)) l (𝓝 0) := by
  -- the left remainder `(1 − Q_i) X`, with `‖1 − Q_i‖ ≤ ‖1‖ + ‖Q_i‖`
  have h₁ := hX (A := fun i ↦ ContinuousLinearMap.id 𝕜 F - Q i)
    (fun i ↦ (nnNorm_sub_le _ _).trans (add_le_add le_rfl (hQ i))) fun y ↦ by
      simpa using (tendsto_const_nhds (x := y)).sub (hQlim y)
  -- the right remainder `X (1 − P_i)`, with `‖1 − P_i‖ ≤ ‖1‖ + ‖P_i‖`
  have h₂ := Φ.tendsto_opGauge_comp_right_of_tendsto_adjoint_apply hX'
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
      Q i ∘L (X ∘L (ContinuousLinearMap.id 𝕜 E - P i)) := by
    ext x
    simp only [sub_apply, coe_comp, Function.comp_apply, coe_id', id_eq, add_apply, map_sub]
    abel
  rw [hsplit]
  refine (Φ.opGauge_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Φ.opGauge_comp_le_left _ _).trans (mul_le_mul_left ?_ _)
  rw [eNorm_eq_nnNorm]
  exact_mod_cast hQ i

/-- **Approximation by compressions to subspaces.** Let `X` be an operator such that
`Φ(A_i X) → 0` and `Φ(A'_i X†) → 0` for uniformly bounded `A_i`, `A'_i` converging strongly to
`0`. If the orthogonal projections onto the closed subspaces `U_i` of `E` and `V_i` of `F` converge
strongly to the identities, then `Φ(X − P_{V_i} X P_{U_i}) → 0`. For finite-dimensional `U_i` and
`V_i` the compressions have finite rank. -/
theorem tendsto_opGauge_sub_starProjection_comp_comp {X : E →L[𝕜] F}
    (hX : ∀ {A : ι → F →L[𝕜] F} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
      (∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) → Tendsto (fun i ↦ Φ.opGauge (A i ∘L X)) l (𝓝 0))
    (hX' : ∀ {A : ι → E →L[𝕜] E} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
      (∀ x, Tendsto (fun i ↦ A i x) l (𝓝 0)) →
        Tendsto (fun i ↦ Φ.opGauge (A i ∘L adjoint X)) l (𝓝 0))
    {U : ι → Submodule 𝕜 E} {V : ι → Submodule 𝕜 F} [∀ i, (U i).HasOrthogonalProjection]
    [∀ i, (V i).HasOrthogonalProjection]
    (hU : ∀ x, Tendsto (fun i ↦ (U i).starProjection x) l (𝓝 x))
    (hV : ∀ y, Tendsto (fun i ↦ (V i).starProjection y) l (𝓝 y)) :
    Tendsto (fun i ↦ Φ.opGauge (X - (V i).starProjection ∘L X ∘L (U i).starProjection)) l
      (𝓝 0) := by
  refine Φ.tendsto_opGauge_sub_comp_comp hX hX' (C := 1) (D := 1)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun x ↦ ?_) hV
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Submodule.starProjection_norm_le _
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact Submodule.starProjection_norm_le _
  · simpa [(isSelfAdjoint_starProjection _).adjoint_eq] using hU x

/-- **Finite-rank approximation.** Let `X` be an operator such that `Φ(A_i X) → 0` and
`Φ(A'_i X†) → 0` for all uniformly bounded nets `A_i`, `A'_i` converging strongly to `0`. Then
`X` is approximated in `Φ` by finite-rank operators. -/
theorem exists_rank_le_opGauge_sub_lt {X : E →L[𝕜] F}
    (hX : ∀ {ι : Type (max v w)} {l : Filter ι} {A : ι → F →L[𝕜] F} {C : ℝ≥0},
      (∀ i, ‖A i‖₊ ≤ C) → (∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) →
        Tendsto (fun i ↦ Φ.opGauge (A i ∘L X)) l (𝓝 0))
    (hX' : ∀ {ι : Type (max v w)} {l : Filter ι} {A : ι → E →L[𝕜] E} {C : ℝ≥0},
      (∀ i, ‖A i‖₊ ≤ C) → (∀ x, Tendsto (fun i ↦ A i x) l (𝓝 0)) →
        Tendsto (fun i ↦ Φ.opGauge (A i ∘L adjoint X)) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : E →L[𝕜] F) (k : ℕ), Y.rank ≤ k ∧ Φ.opGauge (X - Y) < ε := by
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
  obtain ⟨s, hs⟩ := ((Φ.tendsto_opGauge_sub_starProjection_comp_comp hX hX' hU hV).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨(V s).starProjection ∘L X ∘L (U s).starProjection, Module.finrank 𝕜 (U s), ?_, hs⟩
  rw [← comp_assoc]
  exact rank_comp_starProjection_le _ (Module.finrank_eq_rank 𝕜 (U s)).ge

variable (E F) in
/-- **Finite-rank operators are dense in a symmetrically normed ideal.** Suppose that every
operator `X : E →L F` and every operator `X' : F →L E` of finite induced gauge satisfy
`Φ(A_i X) → 0` and `Φ(A'_i X') → 0` for all uniformly bounded nets `A_i`, `A'_i` converging
strongly to `0`. Then the finite-rank operators are dense in the normed carrier of the ideal of
`Φ`. -/
theorem dense_setOf_rank_le_operatorIdealFamily
    (hΦ : ∀ X : E →L[𝕜] F, Φ.opGauge X < ∞ → ∀ {ι : Type (max v w)} {l : Filter ι}
      {A : ι → F →L[𝕜] F} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
        (∀ y, Tendsto (fun i ↦ A i y) l (𝓝 0)) → Tendsto (fun i ↦ Φ.opGauge (A i ∘L X)) l (𝓝 0))
    (hΦ' : ∀ X : F →L[𝕜] E, Φ.opGauge X < ∞ → ∀ {ι : Type (max v w)} {l : Filter ι}
      {A : ι → E →L[𝕜] E} {C : ℝ≥0}, (∀ i, ‖A i‖₊ ≤ C) →
        (∀ x, Tendsto (fun i ↦ A i x) l (𝓝 0)) →
          Tendsto (fun i ↦ Φ.opGauge (A i ∘L X)) l (𝓝 0)) :
    Dense {Y : ((Φ.operatorIdealFamily.{u, v, w} 𝕜).operatorGauge E F).Carrier |
      ∃ k : ℕ, Y.toContinuousLinearMap.rank ≤ k} := by
  refine Metric.dense_iff.2 fun X ε hε ↦ ?_
  have hX : Φ.opGauge X.toContinuousLinearMap < ∞ := by
    simpa only [OperatorIdealFamily.operatorGauge_apply, operatorIdealFamily_gauge] using
      X.gauge_lt_top
  obtain ⟨Y, k, hYk, hY⟩ := Φ.exists_rank_le_opGauge_sub_lt (hΦ _ hX)
    (hΦ' _ ((Φ.opGauge_adjoint _).trans_lt hX)) (ENNReal.ofReal_pos.2 hε)
  -- `Y = X − (X − Y)` lies in the ideal, since `X` does and `Φ(X − Y) < ε`
  have hXY : X.toContinuousLinearMap - Y ∈
      ((Φ.operatorIdealFamily.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule :=
    OperatorGauge.mem_finiteSubmodule.2 <| by
      rw [OperatorIdealFamily.operatorGauge_apply, operatorIdealFamily_gauge]
      exact hY.trans ENNReal.ofReal_lt_top
  refine ⟨⟨Y, by simpa using Submodule.sub_mem _ X.mem_finiteSubmodule hXY⟩, ?_, k, hYk⟩
  rw [Metric.mem_ball', dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε,
    OperatorGauge.Carrier.ofReal_norm_eq_gauge, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    OperatorIdealFamily.operatorGauge_apply, operatorIdealFamily_gauge]
  exact hY

end TauCeti.SymmetricGauge
