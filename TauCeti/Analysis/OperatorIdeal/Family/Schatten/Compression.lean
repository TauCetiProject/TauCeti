/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The compression bound for Schatten gauges

Let `X : E → F` be a bounded operator between Hilbert spaces, and let `P_i` on `E` and `Q_i` on
`F` be contractions converging strongly to the identities along a filter, for instance finite-rank
orthogonal projections increasing to the identity. Then every approximation number of `X` is at
most the lower limit of the approximation numbers of the compressions `Q_i X P_i`
(`TauCeti.singularValue_le_liminf_singularValue_comp_comp`), and for `1 ≤ p < ∞`

  `‖X‖_p ≤ liminf_i ‖Q_i X P_i‖_p`

(`TauCeti.schattenGauge_le_liminf_schattenGauge_comp_comp`).

For `r < aₙ(X)` the operator `X` is `s`-coercive, for some `s > r`, on an `(n + 1)`-dimensional
subspace `V` (`TauCeti.HasMinMaxLowerBound.of_completeSpace`). Strong convergence
`Q_i X P_i → X` is uniform on the unit ball of the finite-dimensional `V`
(`TauCeti.eventually_norm_apply_le_of_tendsto`), so the compressions are eventually
`(s - ε)`-coercive on `V`, and `r < aₙ(Q_i X P_i)` eventually
(`TauCeti.eventually_lt_singularValue_comp_comp`). Fatou's lemma for the sums `Σ aₙ^p`, through
their finite partial sums, gives the gauge bound.

At `p = ∞` only the case `n = 0` survives: `‖X‖ ≤ liminf ‖Q_i X P_i‖`
(`TauCeti.enorm_le_liminf_enorm_comp_comp`). The extended gauge bound fails at `p = ∞` for every
non-compact `X` when the `P_i` and `Q_i` are finite-rank orthogonal projections: the compressions
have finite rank and `‖Q_i X P_i‖_∞ ≤ ‖X‖`, while `‖X‖_∞ = ∞`.
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}

section Uniform

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*} {l : Filter ι}

/-- **Strong convergence is uniform on finite-dimensional subspaces.** If operators `A_i`
converge to zero at every vector of a finite-dimensional subspace `V`, then for every `ε > 0`,
eventually `‖A_i x‖ ≤ ε ‖x‖` for every `x ∈ V`. -/
theorem eventually_norm_apply_le_of_tendsto (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    {A : ι → E →L[𝕜] F} (hA : ∀ x ∈ V, Tendsto (fun i ↦ A i x) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ V, ‖A i x‖ ≤ ε * ‖x‖ := by
  let b := Module.finBasis 𝕜 V
  obtain ⟨C, hC, hCb⟩ := b.exists_opNorm_le (F := F)
  have hb : ∀ j, ∀ᶠ i in l, ‖A i (b j)‖ ≤ ε / C := fun j ↦
    (tendsto_norm_zero.comp (hA _ (b j).property)).eventually
      (eventually_le_nhds (div_pos hε hC))
  filter_upwards [eventually_all.2 hb] with i hi x hx
  have hnorm : ‖(A i).comp V.subtypeL‖ ≤ ε :=
    (hCb (div_pos hε hC).le hi).trans_eq (mul_div_cancel₀ ε hC.ne')
  simpa using ((A i).comp V.subtypeL).le_of_opNorm_le hnorm ⟨x, hx⟩

end Uniform

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι : Type*} {l : Filter ι} {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F}

omit [CompleteSpace E] in
/-- If contractions `P_i` and `Q_i` converge strongly to the identities, then the compressions
`Q_i X P_i` converge strongly to `X`. -/
theorem tendsto_comp_comp_apply (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) (x : E) : Tendsto (fun i ↦ (Q i).comp (X.comp (P i)) x) l (𝓝 (X x)) := by
  -- `Q_i X P_i x - X x = Q_i (X (P_i x - x)) + (Q_i (X x) - X x)`.
  have h₁ : Tendsto (fun i ↦ Q i (X (P i x - x))) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ (Q i).le_of_opNorm_le (hQ i) _) ?_
    simpa using (X.continuous.tendsto 0).comp
      (by simpa using (hPt x).sub_const x : Tendsto (fun i ↦ P i x - x) l (𝓝 0)) |>.norm
  have h₂ := (h₁.add ((hQt (X x)).sub_const (X x)))
  simp only [zero_add, sub_self] at h₂
  refine tendsto_sub_nhds_zero_iff.1 (h₂.congr fun i ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- **Approximation numbers under strongly convergent compressions.** If contractions `P_i` and
`Q_i` converge strongly to the identities and `r < aₙ(X)`, then eventually
`r < aₙ(Q_i X P_i)`. -/
theorem eventually_lt_singularValue_comp_comp (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) (n : ℕ) {r : ℝ} (hr : r < X.singularValue n) :
    ∀ᶠ i in l, r < ((Q i).comp (X.comp (P i))).singularValue n := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun i ↦ hr0.trans_le (NNReal.coe_nonneg _)
  obtain ⟨s, hrs, v, hv, hvs⟩ :=
    hasMinMaxLowerBound_iff.mp (HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := E) (F := F))
      X n hr0 hr
  set V := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hA : ∀ x ∈ V, Tendsto (fun i ↦ ((Q i).comp (X.comp (P i)) - X) x) l (𝓝 0) := by
    intro x _
    simpa using (tendsto_comp_comp_apply hQ hQt hPt X x).sub_const (X x)
  filter_upwards [eventually_norm_apply_le_of_tendsto V hA (half_pos (sub_pos.2 hrs))]
    with i hi
  have hc : (s + r) / 2 ≤ ((Q i).comp (X.comp (P i))).singularValue n := by
    refine ContinuousLinearMap.le_singularValue_of_linearIndependent _ hv fun x hx ↦ ?_
    have h₁ := hvs x hx
    have h₂ := hi x hx
    have h₃ : ‖X x‖ ≤ ‖((Q i).comp (X.comp (P i))) x‖ +
        ‖((Q i).comp (X.comp (P i)) - X) x‖ :=
      calc ‖X x‖ = ‖((Q i).comp (X.comp (P i))) x - ((Q i).comp (X.comp (P i)) - X) x‖ := by
            simp
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg x]
  linarith

/-- **Approximation numbers are lower semicontinuous along compressions.** If contractions `P_i`
and `Q_i` converge strongly to the identities, then `aₙ(X) ≤ liminf_i aₙ(Q_i X P_i)`. -/
theorem singularValue_le_liminf_singularValue_comp_comp (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) (n : ℕ) :
    (X.singularValue n : ℝ≥0∞) ≤
      liminf (fun i ↦ (((Q i).comp (X.comp (P i))).singularValue n : ℝ≥0∞)) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  lift c to ℝ≥0 using hc.ne_top
  have hc' : (c : ℝ) < X.singularValue n := by exact_mod_cast hc
  filter_upwards [eventually_lt_singularValue_comp_comp hQ hQt hPt X n hc'] with i hi
  exact_mod_cast hi.le

/-- The `p`-th power of an extended nonnegative number, as a monotone continuous map, commutes
with lower limits. -/
private theorem rpow_liminf [l.NeBot] {u : ι → ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) :
    liminf u l ^ q = liminf (fun i ↦ u i ^ q) l :=
  (ENNReal.monotone_rpow_of_nonneg hq).map_liminf_of_continuousAt u
    (ENNReal.continuous_rpow_const.continuousAt)

/-- Lower limits of extended nonnegative numbers are superadditive. -/
private theorem liminf_add_liminf_le (u v : ι → ℝ≥0∞) :
    liminf u l + liminf v l ≤ liminf (fun i ↦ u i + v i) l := by
  simp only [liminf_eq_iSup_iInf]
  refine ENNReal.biSup_add_biSup_le' ⟨Set.univ, univ_mem⟩ ⟨Set.univ, univ_mem⟩
    fun s hs t ht ↦ le_iSup₂_of_le (s ∩ t) (inter_mem hs ht) (le_iInf₂ fun i hi ↦ ?_)
  gcongr
  exacts [iInf₂_le i hi.1, iInf₂_le i hi.2]

/-- Lower limits are superadditive over finite sums of extended nonnegative numbers. -/
private theorem sum_liminf_le_liminf_sum (u : ℕ → ι → ℝ≥0∞) (k : ℕ) :
    ∑ n ∈ Finset.range k, liminf (u n) l ≤ liminf (fun i ↦ ∑ n ∈ Finset.range k, u n i) l := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    calc ∑ n ∈ Finset.range k, liminf (u n) l + liminf (u k) l
        ≤ liminf (fun i ↦ ∑ n ∈ Finset.range k, u n i) l + liminf (u k) l := by gcongr
      _ ≤ _ := liminf_add_liminf_le _ _

variable [CompleteSpace F]

/-- **The compression bound.** If contractions `P_i` on `E` and `Q_i` on `F` converge strongly to
the identities, for instance finite-rank orthogonal projections increasing strongly to the
identities, then for `1 ≤ p < ∞` and every bounded `X`, `‖X‖_p ≤ liminf_i ‖Q_i X P_i‖_p`. -/
theorem schattenGauge_le_liminf_schattenGauge_comp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp' : p ≠ ∞) (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) :
    schattenGauge p X ≤ liminf (fun i ↦ schattenGauge p ((Q i).comp (X.comp (P i)))) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp'
  set Y := fun i ↦ (Q i).comp (X.comp (P i))
  -- Fatou's lemma for `Σ aₙ^p`, through its finite partial sums.
  have hsum : ∑' n, (X.singularValue n : ℝ≥0∞) ^ p.toReal ≤
      liminf (fun i ↦ ∑' n, ((Y i).singularValue n : ℝ≥0∞) ^ p.toReal) l := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun k ↦ ?_
    calc ∑ n ∈ Finset.range k, (X.singularValue n : ℝ≥0∞) ^ p.toReal
        ≤ ∑ n ∈ Finset.range k,
            liminf (fun i ↦ ((Y i).singularValue n : ℝ≥0∞) ^ p.toReal) l := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [← rpow_liminf hq.le]
          exact ENNReal.rpow_le_rpow
            (singularValue_le_liminf_singularValue_comp_comp hQ hQt hPt X n) hq.le
      _ ≤ liminf (fun i ↦ ∑ n ∈ Finset.range k,
            ((Y i).singularValue n : ℝ≥0∞) ^ p.toReal) l := sum_liminf_le_liminf_sum _ k
      _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i ↦ sum_le_tsum _)
  simp only [schattenGauge_eq_tsum_of_ne_top p hp']
  rw [← rpow_liminf (one_div_nonneg.2 hq.le)]
  exact ENNReal.rpow_le_rpow hsum (one_div_nonneg.2 hq.le)

omit [CompleteSpace F] in
/-- **The operator norm under compressions.** If contractions `P_i` and `Q_i` converge strongly to
the identities, then `‖X‖ ≤ liminf_i ‖Q_i X P_i‖`. This is the case `n = 0` of
`TauCeti.singularValue_le_liminf_singularValue_comp_comp`, the part of the compression bound that
survives at `p = ∞`. -/
theorem enorm_le_liminf_enorm_comp_comp (hQ : ∀ i, ‖Q i‖ ≤ 1)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) : ‖X‖ₑ ≤ liminf (fun i ↦ ‖(Q i).comp (X.comp (P i))‖ₑ) l := by
  simpa only [ContinuousLinearMap.singularValue_zero, eNorm_eq_nnNorm] using
    singularValue_le_liminf_singularValue_comp_comp hQ hQt hPt X 0

end TauCeti
