/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.MeasureNoncompactness
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Subadditive

/-!
# The measure of noncompactness of a bounded operator

For a continuous linear map `T : E →L[𝕜] F`, `T.ballMeasureNoncompactness` is the ball-cover
measure of noncompactness `χ(T(B₁))` of the image of the closed unit ball. It vanishes exactly on
compact operators when `F` is complete, it is bounded by the operator norm, subadditive,
homogeneous, and, over a densely normed field, it satisfies `χ(T(A)) ≤ χ(T) χ(A)` for bounded `A`
and is submultiplicative under composition.

For an endomorphism `T`, `T.ballNoncompactnessRadius` is
`r_χ(T) = inf_{n ≥ 1} χ(T ^ n) ^ (1 / n)`. It is homogeneous and unchanged by adding a compact
operator. Over a densely normed field, Fekete's lemma for submultiplicative sequences makes it also
the limit of `χ(T ^ n) ^ (1 / n)`. On a complex Banach space it is at most the spectral
radius by Gelfand's formula. In an infinite-dimensional space over a complete densely normed field,
closed balls have measure equal to their radius by Riesz's lemma, so the identity has
`χ = r_χ = 1`.

These quantities enter Hennion's bound for the essential spectral radius of quasi-compact
operators.

## References

* H. Hennion, *Quasi-compacité. Cas des noyaux lipschitziens et des noyaux markoviens*,
  Publications mathématiques et informatiques de Rennes (1995), fascicule 2, pp. 1–50, §5,
  Définitions 5.1–5.2 and Propositions 5.1–5.2, pp. 19–20.
  <https://www.numdam.org/item/PSMIR_1995___2_A6_0.pdf>
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Set

variable {𝕜 E : Type*} [DenselyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- In an infinite-dimensional normed space over a complete densely normed field, a closed ball
has measure of noncompactness equal to its radius. -/
theorem ballMeasureNoncompactness_closedBall (hE : ¬FiniteDimensional 𝕜 E) (x : E)
    (r : ℝ≥0) : (closedBall x r).ballMeasureNoncompactness = r := by
  refine le_antisymm (ballMeasureNoncompactness_closedBall_le x r)
    (le_ballMeasureNoncompactness_iff.mpr fun s N hN hc ↦ ?_)
  by_contra! hsr
  have hsr' : (s : ℝ) < r := by exact_mod_cast hsr
  have hr : (0 : ℝ) < r := s.coe_nonneg.trans_lt hsr'
  let V : Submodule 𝕜 E := Submodule.span 𝕜 ((· - x) '' N)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (hN.image _)
  have hV : ∃ z, z ∉ V := by
    by_contra! h
    exact hE ((LinearEquiv.ofTop V (Submodule.eq_top_iff'.mpr h)).finiteDimensional)
  -- Riesz's lemma gives a direction `z` far from `V`, relative to its norm.
  obtain ⟨ρ, hsρ, hρ⟩ := exists_between ((div_lt_one hr).mpr hsr')
  obtain ⟨z, hzV, hz⟩ := riesz_lemma V.isClosed_of_finiteDimensional hV hρ
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ hzV (h ▸ V.zero_mem)
  have hρ₀ : 0 < ρ := (div_nonneg s.coe_nonneg hr.le).trans_lt hsρ
  -- Scale `z` so that `x + d • z` lies in the ball but is farther than `s` from every centre.
  have hlt : s / (ρ * ‖z‖) < r / ‖z‖ := by
    have hsρr : (s : ℝ) < ρ * r := (div_lt_iff₀ hr).mp hsρ
    rw [div_lt_div_iff₀ (by positivity) hz₀]
    nlinarith
  obtain ⟨d, hd₁, hd₂⟩ := NormedField.exists_lt_norm_lt 𝕜 (by positivity) hlt
  have hd : d ≠ 0 := norm_pos_iff.mp ((by positivity : (0 : ℝ) ≤ _).trans_lt hd₁)
  have hmem : x + d • z ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact ((lt_div_iff₀ hz₀).mp hd₂).le
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hc hmem)
  have hfar :=
    hz (d⁻¹ • (y - x)) (V.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hy)))
  have heq : x + d • z - y = d • (z - d⁻¹ • (y - x)) := by
    rw [smul_sub, smul_inv_smul₀ hd]; abel
  rw [mem_closedBall, dist_eq_norm, heq, norm_smul] at hxy
  have h₁ : s < ‖d‖ * (ρ * ‖z‖) := (div_lt_iff₀ (by positivity)).mp hd₁
  exact hxy.not_gt (h₁.trans_le (mul_le_mul_of_nonneg_left hfar (norm_nonneg d)))

end Set

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*}

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The measure of noncompactness `χ(T)` of a bounded operator: the ball-cover measure of
noncompactness of the image of the closed unit ball. -/
noncomputable def ballMeasureNoncompactness (T : E →L[𝕜] F) : ℝ≥0∞ :=
  (T '' closedBall 0 1).ballMeasureNoncompactness

/-- Unfolding lemma for `ContinuousLinearMap.ballMeasureNoncompactness`. -/
theorem ballMeasureNoncompactness_def (T : E →L[𝕜] F) :
    T.ballMeasureNoncompactness = (T '' closedBall 0 1).ballMeasureNoncompactness :=
  (rfl)

/-- The measure of noncompactness of an operator is at most its norm. -/
theorem ballMeasureNoncompactness_le_nnNorm (T : E →L[𝕜] F) :
    T.ballMeasureNoncompactness ≤ ‖T‖₊ := by
  refine (Set.ballMeasureNoncompactness_mono ?_).trans
    (Set.ballMeasureNoncompactness_closedBall_le 0 ‖T‖₊)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  simpa using T.le_of_opNorm_le_of_le le_rfl hx

/-- The measure of noncompactness of an operator is finite. -/
theorem ballMeasureNoncompactness_lt_top (T : E →L[𝕜] F) : T.ballMeasureNoncompactness < ⊤ :=
  T.ballMeasureNoncompactness_le_nnNorm.trans_lt ENNReal.coe_lt_top

/-- The measure of noncompactness of an operator is finite. -/
theorem ballMeasureNoncompactness_ne_top (T : E →L[𝕜] F) : T.ballMeasureNoncompactness ≠ ⊤ :=
  T.ballMeasureNoncompactness_lt_top.ne

/-- The zero operator has zero measure of noncompactness. -/
@[simp] theorem ballMeasureNoncompactness_zero :
    (0 : E →L[𝕜] F).ballMeasureNoncompactness = 0 :=
  le_antisymm ((ballMeasureNoncompactness_le_nnNorm _).trans_eq (by simp)) bot_le

/-- The measure of noncompactness is subadditive. -/
theorem ballMeasureNoncompactness_add_le (S T : E →L[𝕜] F) :
    (S + T).ballMeasureNoncompactness ≤
      S.ballMeasureNoncompactness + T.ballMeasureNoncompactness :=
  (Set.ballMeasureNoncompactness_mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact add_mem_add (mem_image_of_mem S hx) (mem_image_of_mem T hx))).trans
    (Set.ballMeasureNoncompactness_add_le _ _)

/-- The measure of noncompactness is homogeneous. -/
@[simp] theorem ballMeasureNoncompactness_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).ballMeasureNoncompactness = ‖c‖₊ * T.ballMeasureNoncompactness := by
  have h : ⇑(c • T) '' closedBall 0 1 = c • (T '' closedBall 0 1) := by
    rw [← Set.image_smul, image_image]
    simp
  rw [ballMeasureNoncompactness_def, ballMeasureNoncompactness_def, h,
    Set.ballMeasureNoncompactness_smul]

/-- Negation preserves the measure of noncompactness. -/
@[simp] theorem ballMeasureNoncompactness_neg (T : E →L[𝕜] F) :
    (-T).ballMeasureNoncompactness = T.ballMeasureNoncompactness := by
  simpa using ballMeasureNoncompactness_smul (-1 : 𝕜) T

/-- Adding an operator of zero measure of noncompactness does not change the measure. -/
theorem ballMeasureNoncompactness_add_of_eq_zero (T : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : K.ballMeasureNoncompactness = 0) :
    (T + K).ballMeasureNoncompactness = T.ballMeasureNoncompactness := by
  refine le_antisymm ((ballMeasureNoncompactness_add_le T K).trans_eq (by simp [hK])) ?_
  calc T.ballMeasureNoncompactness = (T + K + -K).ballMeasureNoncompactness := by simp
    _ ≤ (T + K).ballMeasureNoncompactness := by
      simpa [hK] using ballMeasureNoncompactness_add_le (T + K) (-K)

/-- A compact operator has zero measure of noncompactness. -/
theorem _root_.IsCompactOperator.ballMeasureNoncompactness_eq_zero {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) : T.ballMeasureNoncompactness = 0 := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact 1
  exact Set.ballMeasureNoncompactness_eq_zero_iff.mpr (hK.totallyBounded.subset hTK)

/-- Adding a compact operator does not change the measure of noncompactness. -/
theorem ballMeasureNoncompactness_add_of_isCompactOperator (T : E →L[𝕜] F) {K : E →L[𝕜] F}
    (hK : IsCompactOperator K) :
    (T + K).ballMeasureNoncompactness = T.ballMeasureNoncompactness :=
  T.ballMeasureNoncompactness_add_of_eq_zero hK.ballMeasureNoncompactness_eq_zero

/-- Into a complete space, the operators of zero measure of noncompactness are exactly the
compact operators. -/
@[simp] theorem ballMeasureNoncompactness_eq_zero_iff [CompleteSpace F] {T : E →L[𝕜] F} :
    T.ballMeasureNoncompactness = 0 ↔ IsCompactOperator T := by
  refine ⟨fun h ↦ ?_, IsCompactOperator.ballMeasureNoncompactness_eq_zero⟩
  have hT := Set.ballMeasureNoncompactness_eq_zero_iff.mp h
  exact (isCompactOperator_iff_exists_mem_nhds_image_subset_compact T).mpr
    ⟨closedBall 0 1, closedBall_mem_nhds _ one_pos, _,
      hT.closure.isCompact_of_isClosed isClosed_closure, subset_closure⟩

/-- A cover of `A` of radius below `‖c‖` bounds `χ(T(A))` by `‖c‖ χ(T)`. Over a densely normed
field, `ballMeasureNoncompactness_image_le` is the sharp form. -/
theorem ballMeasureNoncompactness_image_le_of_lt_nnNorm (T : E →L[𝕜] F) {A : Set E} {c : 𝕜}
    (hc : A.ballMeasureNoncompactness < ‖c‖₊) :
    (T '' A).ballMeasureNoncompactness ≤ ‖c‖₊ * T.ballMeasureNoncompactness := by
  obtain ⟨r, hr, N, hN, hcov⟩ := Set.ballMeasureNoncompactness_lt_iff.mp hc
  have hc₀ : c ≠ 0 := by rintro rfl; simp at hr
  have hsub : T '' A ⊆ T '' N + c • (T '' closedBall 0 1) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hay⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hcov ha)
    have hnorm : ‖c⁻¹ • (a - y)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc₀), mul_one, ← dist_eq_norm]
      exact (mem_closedBall.mp hay).trans (by exact_mod_cast hr.le)
    refine ⟨T y, mem_image_of_mem T hy, c • T (c⁻¹ • (a - y)),
      smul_mem_smul_set (mem_image_of_mem T (mem_closedBall_zero_iff.mpr hnorm)), ?_⟩
    simp [smul_inv_smul₀ hc₀]
  calc (T '' A).ballMeasureNoncompactness
      ≤ (T '' N + c • (T '' closedBall 0 1)).ballMeasureNoncompactness :=
        Set.ballMeasureNoncompactness_mono hsub
    _ ≤ (T '' N).ballMeasureNoncompactness +
        (c • (T '' closedBall 0 1)).ballMeasureNoncompactness :=
        Set.ballMeasureNoncompactness_add_le _ _
    _ = ‖c‖₊ * T.ballMeasureNoncompactness := by
        rw [(hN.image T).ballMeasureNoncompactness_eq_zero, zero_add,
          Set.ballMeasureNoncompactness_smul, ballMeasureNoncompactness_def]

/-- Composing with an operator of zero measure of noncompactness on the right gives zero measure
of noncompactness. -/
theorem ballMeasureNoncompactness_comp_eq_zero_of_right (S : F →L[𝕜] G) {K : E →L[𝕜] F}
    (hK : K.ballMeasureNoncompactness = 0) : (S.comp K).ballMeasureNoncompactness = 0 := by
  rw [ballMeasureNoncompactness_def, coe_comp, image_comp]
  exact le_antisymm ((S.lipschitzWith.ballMeasureNoncompactness_image_le _).trans_eq
    (by rw [← ballMeasureNoncompactness_def, hK, mul_zero])) bot_le

/-- Composing with an operator of zero measure of noncompactness on the left gives zero measure
of noncompactness. -/
theorem ballMeasureNoncompactness_comp_eq_zero_of_left {K : F →L[𝕜] G} (T : E →L[𝕜] F)
    (hK : K.ballMeasureNoncompactness = 0) : (K.comp T).ballMeasureNoncompactness = 0 := by
  -- `T(B₁)` has measure below `‖c‖` for a large enough scalar `c`.
  obtain ⟨c, hc⟩ := NormedField.exists_lt_nnNorm 𝕜 ‖T‖₊
  rw [ballMeasureNoncompactness_def, coe_comp, image_comp]
  refine le_antisymm ((K.ballMeasureNoncompactness_image_le_of_lt_nnNorm (c := c) ?_).trans_eq
    (by rw [hK, mul_zero])) bot_le
  exact T.ballMeasureNoncompactness_le_nnNorm.trans_lt (ENNReal.coe_lt_coe.mpr hc)

/-- Endomorphisms of zero measure of noncompactness form a left ideal: multiplying such an
endomorphism on the left by any endomorphism gives zero measure of noncompactness. -/
theorem ballMeasureNoncompactness_mul_eq_zero_of_right (S : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : K.ballMeasureNoncompactness = 0) : (S * K).ballMeasureNoncompactness = 0 :=
  ballMeasureNoncompactness_comp_eq_zero_of_right S hK

/-- Endomorphisms of zero measure of noncompactness form a right ideal: multiplying such an
endomorphism on the right by any endomorphism gives zero measure of noncompactness. -/
theorem ballMeasureNoncompactness_mul_eq_zero_of_left {K : E →L[𝕜] E} (T : E →L[𝕜] E)
    (hK : K.ballMeasureNoncompactness = 0) : (K * T).ballMeasureNoncompactness = 0 :=
  ballMeasureNoncompactness_comp_eq_zero_of_left T hK

/-- Adding an operator of zero measure of noncompactness does not change the measure of
noncompactness of any power. -/
theorem ballMeasureNoncompactness_add_pow_of_eq_zero (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : K.ballMeasureNoncompactness = 0) (n : ℕ) :
    ((T + K) ^ n).ballMeasureNoncompactness = (T ^ n).ballMeasureNoncompactness := by
  -- `(T + K) ^ n` differs from `T ^ n` by an operator of zero measure of noncompactness.
  suffices h : ∃ L : E →L[𝕜] E, L.ballMeasureNoncompactness = 0 ∧ (T + K) ^ n = T ^ n + L by
    obtain ⟨L, hL, h⟩ := h
    rw [h, ballMeasureNoncompactness_add_of_eq_zero _ hL]
  induction n with
  | zero => exact ⟨0, ballMeasureNoncompactness_zero, by simp⟩
  | succ n ih =>
    obtain ⟨L, hL, h⟩ := ih
    refine ⟨T ^ n * K + L * (T + K), ?_, by rw [pow_succ, h, pow_succ]; noncomm_ring⟩
    rw [ballMeasureNoncompactness_add_of_eq_zero _
      (ballMeasureNoncompactness_mul_eq_zero_of_left _ hL)]
    exact ballMeasureNoncompactness_mul_eq_zero_of_right _ hK

/-- The noncompactness radius `r_χ(T) = inf_{n ≥ 1} χ(T ^ n) ^ (1 / n)` of an endomorphism; over
a densely normed field, by
`ballMeasureNoncompactness_pow_rpow_inv_tendsto_nhds_ballNoncompactnessRadius`
it is also the limit of `χ(T ^ n) ^ (1 / n)`. -/
noncomputable def ballNoncompactnessRadius (T : E →L[𝕜] E) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : n ≠ 0), (T ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ)

/-- The noncompactness radius is at most every root `χ(T ^ n) ^ (1 / n)`, `n ≥ 1`. -/
theorem ballNoncompactnessRadius_le_ballMeasureNoncompactness_pow_rpow_inv (T : E →L[𝕜] E) {n : ℕ}
    (hn : n ≠ 0) :
    T.ballNoncompactnessRadius ≤ (T ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ) :=
  iInf₂_le n hn

/-- Lower bounds for the noncompactness radius are lower bounds for every root
`χ(T ^ n) ^ (1 / n)`, `n ≥ 1`. -/
theorem le_ballNoncompactnessRadius_iff (T : E →L[𝕜] E) {a : ℝ≥0∞} :
    a ≤ T.ballNoncompactnessRadius ↔
      ∀ n : ℕ, n ≠ 0 → a ≤ (T ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ) :=
  le_iInf₂_iff

/-- The noncompactness radius is at most the measure of noncompactness. -/
theorem ballNoncompactnessRadius_le_ballMeasureNoncompactness (T : E →L[𝕜] E) :
    T.ballNoncompactnessRadius ≤ T.ballMeasureNoncompactness := by
  simpa using T.ballNoncompactnessRadius_le_ballMeasureNoncompactness_pow_rpow_inv one_ne_zero

/-- The noncompactness radius is finite. -/
theorem ballNoncompactnessRadius_lt_top (T : E →L[𝕜] E) : T.ballNoncompactnessRadius < ⊤ :=
  T.ballNoncompactnessRadius_le_ballMeasureNoncompactness.trans_lt
    T.ballMeasureNoncompactness_lt_top

/-- An operator of zero measure of noncompactness has zero noncompactness radius. -/
theorem ballNoncompactnessRadius_eq_zero_of_ballMeasureNoncompactness_eq_zero
    {T : E →L[𝕜] E} (hT : T.ballMeasureNoncompactness = 0) : T.ballNoncompactnessRadius = 0 :=
  le_antisymm (T.ballNoncompactnessRadius_le_ballMeasureNoncompactness.trans_eq hT) bot_le

/-- The zero operator has zero noncompactness radius. -/
@[simp] theorem ballNoncompactnessRadius_zero :
    (0 : E →L[𝕜] E).ballNoncompactnessRadius = 0 :=
  ballNoncompactnessRadius_eq_zero_of_ballMeasureNoncompactness_eq_zero
    ballMeasureNoncompactness_zero

/-- A compact operator has zero noncompactness radius. -/
theorem _root_.IsCompactOperator.ballNoncompactnessRadius_eq_zero {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) : T.ballNoncompactnessRadius = 0 :=
  ballNoncompactnessRadius_eq_zero_of_ballMeasureNoncompactness_eq_zero
    hT.ballMeasureNoncompactness_eq_zero

/-- The noncompactness radius is homogeneous. -/
@[simp] theorem ballNoncompactnessRadius_smul (c : 𝕜) (T : E →L[𝕜] E) :
    (c • T).ballNoncompactnessRadius = ‖c‖₊ * T.ballNoncompactnessRadius := by
  have h (n : ℕ) (hn : n ≠ 0) : ((c • T) ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ) =
      ‖c‖₊ * (T ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ) := by
    rw [smul_pow, ballMeasureNoncompactness_smul, nnNorm_pow, ENNReal.coe_pow,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.pow_rpow_inv_natCast hn]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [nnNorm_zero, ENNReal.coe_zero, zero_mul]
    refine le_antisymm ?_ bot_le
    exact (((0 : 𝕜) • T).ballNoncompactnessRadius_le_ballMeasureNoncompactness_pow_rpow_inv
      one_ne_zero).trans_eq ((h 1 one_ne_zero).trans (by simp))
  · have hc' : (‖c‖₊ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hc)
    simp only [ballNoncompactnessRadius, ENNReal.mul_iInf_of_ne hc' ENNReal.coe_ne_top]
    exact iInf_congr fun n ↦ iInf_congr (h n)

/-- Adding an operator of zero measure of noncompactness does not change the noncompactness
radius. -/
theorem ballNoncompactnessRadius_add_of_ballMeasureNoncompactness_eq_zero (T : E →L[𝕜] E)
    {K : E →L[𝕜] E} (hK : K.ballMeasureNoncompactness = 0) :
    (T + K).ballNoncompactnessRadius = T.ballNoncompactnessRadius := by
  simp only [ballNoncompactnessRadius, ballMeasureNoncompactness_add_pow_of_eq_zero T hK]

/-- Adding a compact operator does not change the noncompactness radius. -/
theorem ballNoncompactnessRadius_add_of_isCompactOperator (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    (T + K).ballNoncompactnessRadius = T.ballNoncompactnessRadius :=
  T.ballNoncompactnessRadius_add_of_ballMeasureNoncompactness_eq_zero
    hK.ballMeasureNoncompactness_eq_zero

end NontriviallyNormedField

section DenselyNormedField

variable [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The image of a bounded set `A` under `T` has measure of noncompactness at most `χ(T) χ(A)`. -/
theorem ballMeasureNoncompactness_image_le (T : E →L[𝕜] F) {A : Set E} (hA : IsBounded A) :
    (T '' A).ballMeasureNoncompactness ≤
      T.ballMeasureNoncompactness * A.ballMeasureNoncompactness := by
  have hAt := Set.ballMeasureNoncompactness_lt_top_iff.mpr hA
  -- `χ(T(A)) ≤ t χ(T)` for every `t > χ(A)`, and this condition on `t` is closed.
  have hclosed : IsClosed
      {t : ℝ≥0∞ | (T '' A).ballMeasureNoncompactness ≤ t * T.ballMeasureNoncompactness} :=
    isClosed_le continuous_const (ENNReal.continuous_mul_const T.ballMeasureNoncompactness_ne_top)
  have hmem : A.ballMeasureNoncompactness ∈ closure (Ioi A.ballMeasureNoncompactness) := by
    rw [closure_Ioi' ⟨⊤, hAt⟩]
    exact self_mem_Ici
  rw [mul_comm]
  refine hclosed.closure_subset_iff.mpr (fun t ht ↦ ?_) hmem
  obtain ⟨r, har, hrt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (mem_Ioi.mp ht)
  lift A.ballMeasureNoncompactness to ℝ≥0 using hAt.ne with a ha
  obtain ⟨c, hac, hcr⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 (ENNReal.coe_lt_coe.mp har)
  refine (T.ballMeasureNoncompactness_image_le_of_lt_nnNorm (c := c)
    (by rw [← ha]; exact ENNReal.coe_lt_coe.mpr hac)).trans ?_
  gcongr
  exact (ENNReal.coe_lt_coe.mpr hcr).le.trans hrt.le

/-- The measure of noncompactness is submultiplicative under composition. -/
theorem ballMeasureNoncompactness_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (S.comp T).ballMeasureNoncompactness ≤
      S.ballMeasureNoncompactness * T.ballMeasureNoncompactness := by
  rw [ballMeasureNoncompactness_def, coe_comp, image_comp]
  exact S.ballMeasureNoncompactness_image_le (T.lipschitzWith.isBounded_image isBounded_closedBall)

/-- The measure of noncompactness is submultiplicative on endomorphisms. -/
theorem ballMeasureNoncompactness_mul_le (S T : E →L[𝕜] E) :
    (S * T).ballMeasureNoncompactness ≤
      S.ballMeasureNoncompactness * T.ballMeasureNoncompactness :=
  ballMeasureNoncompactness_comp_le S T

/-- `χ(T ^ (m + n)) ≤ χ(T ^ m) χ(T ^ n)`. -/
theorem ballMeasureNoncompactness_pow_add_le (T : E →L[𝕜] E) (m n : ℕ) :
    (T ^ (m + n)).ballMeasureNoncompactness ≤
      (T ^ m).ballMeasureNoncompactness * (T ^ n).ballMeasureNoncompactness := by
  rw [pow_add]
  exact ballMeasureNoncompactness_mul_le _ _

/-- **Fekete's lemma** for the measure of noncompactness: `χ(T ^ n) ^ (1 / n)` converges to the
noncompactness radius. -/
theorem ballMeasureNoncompactness_pow_rpow_inv_tendsto_nhds_ballNoncompactnessRadius
    (T : E →L[𝕜] E) :
    Tendsto (fun n : ℕ ↦ (T ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ)) atTop
      (𝓝 T.ballNoncompactnessRadius) := by
  let u : ℕ → ℝ := fun n ↦ (T ^ n).ballMeasureNoncompactness.toReal
  have hu₀ (n : ℕ) : 0 ≤ u n := ENNReal.toReal_nonneg
  have hu : Submultiplicative u := fun m n ↦ by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ballMeasureNoncompactness_ne_top _)
      (ballMeasureNoncompactness_ne_top _)) (ballMeasureNoncompactness_pow_add_le T m n)
  have hroot (n : ℕ) :
      ENNReal.ofReal (u n ^ (n⁻¹ : ℝ)) = (T ^ n).ballMeasureNoncompactness ^ (n⁻¹ : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (hu₀ n) (by positivity),
      ENNReal.ofReal_toReal (ballMeasureNoncompactness_ne_top _)]
  have h := ENNReal.tendsto_ofReal (hu.tendsto_lim hu₀)
  simp only [hroot] at h
  convert h using 2
  refine le_antisymm (ge_of_tendsto h ((eventually_ne_atTop 0).mono fun n hn ↦
    T.ballNoncompactnessRadius_le_ballMeasureNoncompactness_pow_rpow_inv hn))
    (le_iInf₂ fun n hn ↦ ?_)
  rw [← hroot]
  exact ENNReal.ofReal_le_ofReal (hu.lim_le_rpow hu₀ hn)

end DenselyNormedField

section Identity

variable [DenselyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In an infinite-dimensional space over a complete densely normed field, the identity has
measure of noncompactness `1`. -/
theorem ballMeasureNoncompactness_one (hE : ¬FiniteDimensional 𝕜 E) :
    (1 : E →L[𝕜] E).ballMeasureNoncompactness = 1 := by
  simpa [ballMeasureNoncompactness_def] using Set.ballMeasureNoncompactness_closedBall hE 0 1

/-- In an infinite-dimensional space over a complete densely normed field, the identity has
noncompactness radius `1`. -/
theorem ballNoncompactnessRadius_one (hE : ¬FiniteDimensional 𝕜 E) :
    (1 : E →L[𝕜] E).ballNoncompactnessRadius = 1 := by
  refine tendsto_nhds_unique
    (1 : E →L[𝕜] E).ballMeasureNoncompactness_pow_rpow_inv_tendsto_nhds_ballNoncompactnessRadius ?_
  simp [ballMeasureNoncompactness_one hE]

end Identity

/-- On a complex Banach space the noncompactness radius is at most the spectral radius. -/
theorem ballNoncompactnessRadius_le_spectralRadius [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) :
    T.ballNoncompactnessRadius ≤ spectralRadius ℂ T := by
  refine le_of_tendsto_of_tendsto'
    T.ballMeasureNoncompactness_pow_rpow_inv_tendsto_nhds_ballNoncompactnessRadius
    (pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius T) fun n ↦ ?_
  rw [one_div, eNorm_eq_nnNorm]
  exact ENNReal.rpow_le_rpow (ballMeasureNoncompactness_le_nnNorm _) (by positivity)

end ContinuousLinearMap
