/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Energy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Ruzsa
import TauCeti.MeasureTheory.Measure.Prod.PathsOfLengthThree

/-!
# The Balog–Szemerédi–Gowers theorem for measures

Let `G` be a group with a measure `μ` invariant under left translation and under inversion, and
hence under right translation. If measurable sets `A` and `B` have small product set, then they
have large multiplicative energy `μ.mulEnergy A B`, by the Cauchy–Schwarz inequality
(`MeasureTheory.Measure.sq_measureReal_mul_sq_measureReal_le_mulEnergy_mul`). The
Balog–Szemerédi–Gowers theorem is a partial converse: sets of large energy have large subsets with
small product set.

* `MeasureTheory.Measure.balog_szemeredi_gowers`: if
  `μ.real A ^ (3 / 2) * μ.real B ^ (3 / 2) ≤ K * μ.mulEnergy A B` with `1 ≤ K`, then there are
  measurable `A' ⊆ A` and `B' ⊆ B` with `μ.real A ≤ 16 * K * μ.real A'`,
  `μ.real B ≤ 8 * K * μ.real B'` and
  `μ (A' * B') ≤ 2 ^ 20 * K ^ 8 * μ.real A ^ (1 / 2) * μ.real B ^ (1 / 2)`.
* `MeasureTheory.Measure.balog_szemeredi_gowers_mul_inv`: the symmetric form for one set `A` with
  `μ.real A ^ 3 ≤ K * μ.mulEnergy A A`, whose conclusion bounds `μ (A' * A'⁻¹)`. It follows by
  Ruzsa's triangle inequality.

The product set `A' * B'` need not be measurable, and is measured by the outer measure `μ`.

For the proof, call `x` a *popular product* if `(1_A ⋆ₘ[μ] 1_B) x` is at least
`√(μ.real A * μ.real B) / (2 * K)`. The unpopular products carry at most half of the energy, so a
proportion at least `1 / (2 * K)` of the pairs `(a, b) ∈ A ×ˢ B` have popular product. Gowers' lemma
on paths of length three (`MeasureTheory.exists_subset_forall_le_measureReal_paths`), applied to
the graph of these pairs, gives `A'` and `B'` such that every `a ∈ A'` and `b ∈ B'` are joined by
many paths `a, b₁, a₁, b`. Each path writes `a * b = (a * b₁) * (a₁ * b₁)⁻¹ * (a₁ * b)` as
`x * y⁻¹ * z` with `x`, `y`, `z` popular, and there are few popular products.

## References

* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28 (2008), 547–594,
  Theorem 5.2, for open precompact sets of a unimodular locally compact group.
* T. Tao and V. Vu, *Additive combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, Section 6.4.
-/

public section

open Set
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {G : Type*} {mG : MeasurableSpace G} [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] {A B P : Set G}

omit [SFinite μ] [μ.IsMulLeftInvariant] in
/-- The convolution of the indicators of `A` and `B`, as a real function. -/
private theorem indicator_one_mconvolution_indicator_one_eq (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    A.indicator (1 : G → ℝ) ⋆ₘ[μ] B.indicator 1 = fun x ↦ μ.real (A ∩ x • B⁻¹) :=
  funext fun x ↦ by simpa using indicator_one_mconvolution_indicator_one_apply (𝕜 := ℝ) hA hB x

/-- The function `x ↦ μ.real (A ∩ x • B⁻¹)` is integrable. -/
private theorem integrable_measureReal_inter_smul_inv (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    Integrable (fun x ↦ μ.real (A ∩ x • B⁻¹)) μ := by
  simpa only [indicator_one_mconvolution_indicator_one_eq hA hB] using
    integrable_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA hB hAfin hBfin

/-- The function `x ↦ μ.real (A ∩ x • B⁻¹)` has integral `μ.real A * μ.real B`. -/
private theorem integral_measureReal_inter_smul_inv (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    ∫ x, μ.real (A ∩ x • B⁻¹) ∂μ = μ.real A * μ.real B := by
  simpa [indicator_one_mconvolution_indicator_one_eq hA hB] using
    integral_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) hA hB hAfin hBfin

omit [μ.IsMulLeftInvariant] in
/-- The superlevel sets of `x ↦ μ.real (A ∩ x • B⁻¹)` are measurable. -/
private theorem measurableSet_setOf_le_measureReal_inter_smul_inv (hA : MeasurableSet A)
    (hB : MeasurableSet B) (t : ℝ) : MeasurableSet {x : G | t ≤ μ.real (A ∩ x • B⁻¹)} :=
  measurableSet_le measurable_const (measurable_measure_inter_smul_inv hA hB).ennreal_toReal

/-- If `s` bounds the convolution of the indicators of `A` and `B`, then the products `x` with
`t ≤ (1_A ⋆ₘ[μ] 1_B) x` carry all of the energy but `t * (μ.real A * μ.real B)`. -/
private theorem mulEnergy_le_mul_setIntegral_add (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) {s t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ x : G, μ.real (A ∩ x • B⁻¹) ≤ s) :
    μ.mulEnergy A B ≤ s * (∫ x in {x : G | t ≤ μ.real (A ∩ x • B⁻¹)}, μ.real (A ∩ x • B⁻¹) ∂μ) +
      t * (μ.real A * μ.real B) := by
  set r : G → ℝ := fun x ↦ μ.real (A ∩ x • B⁻¹)
  have hr0 (x : G) : 0 ≤ r x := measureReal_nonneg
  have hri : Integrable r μ := integrable_measureReal_inter_smul_inv hA hB hAfin hBfin
  have hr2 : Integrable (fun x ↦ r x ^ 2) μ := by
    simpa only [indicator_one_mconvolution_indicator_one_eq hA hB] using
      (memLp_indicator_one_mconvolution_indicator_one (𝕜 := ℝ) one_le_two
        hA hB hAfin hBfin).integrable_sq
  set P := {x | t ≤ r x}
  have hP : MeasurableSet P := measurableSet_setOf_le_measureReal_inter_smul_inv hA hB t
  have hi1 : Integrable (fun x ↦ s * P.indicator r x) μ := (hri.indicator hP).const_mul s
  have hi2 : Integrable (fun x ↦ t * r x) μ := hri.const_mul t
  calc μ.mulEnergy A B = ∫ x, r x ^ 2 ∂μ := mulEnergy_eq_integral_measureReal_sq hA hB
    _ ≤ ∫ x, (s * P.indicator r x + t * r x) ∂μ := by
      refine integral_mono hr2 (hi1.add hi2) fun x ↦ ?_
      by_cases hx : x ∈ P
      · simp only [indicator_of_mem hx]
        nlinarith [hr0 x, hs x, mul_nonneg ht (hr0 x)]
      · simp only [indicator_of_notMem hx]
        nlinarith [hr0 x, not_le.1 (show ¬ t ≤ r x from hx)]
    _ = s * (∫ x in P, r x ∂μ) + t * (μ.real A * μ.real B) := by
      rw [integral_add hi1 hi2]
      simp only [integral_const_mul, integral_indicator hP, r,
        integral_measureReal_inter_smul_inv hA hB hAfin hBfin]

/-- **Popular products.** If the energy of `A` and `B` is at least `s ^ 3 / K`, where
`s = √(μ.real A * μ.real B)`, then there is a set `P` of measure at most `2 * K * s` that contains
the product `a * b` for a proportion at least `1 / (2 * K)` of the pairs `(a, b) ∈ A ×ˢ B`. -/
private theorem exists_measurableSet_popular [μ.IsInvInvariant] (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA0 : 0 < μ.real A) (hB0 : 0 < μ.real B) {K : ℝ} (hK : 0 < K)
    (h : √(μ.real A * μ.real B) ^ 3 ≤ K * μ.mulEnergy A B) :
    ∃ P, MeasurableSet P ∧ μ P ≠ ∞ ∧ μ.real P ≤ 2 * K * √(μ.real A * μ.real B) ∧
      1 / (2 * K) * (μ.real A * μ.real B) ≤
        (μ.prod μ).real (A ×ˢ B ∩ {p | p.1 * p.2 ∈ P}) := by
  have hAfin : μ A ≠ ∞ := (ENNReal.toReal_pos_iff.1 hA0).2.ne
  have hBfin : μ B ≠ ∞ := (ENNReal.toReal_pos_iff.1 hB0).2.ne
  set s := √(μ.real A * μ.real B)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hA0 hB0)
  have hs2 : s ^ 2 = μ.real A * μ.real B := Real.sq_sqrt (mul_pos hA0 hB0).le
  have hrs (x : G) : μ.real (A ∩ x • B⁻¹) ≤ s := by
    refine Real.le_sqrt_of_sq_le ((sq _).trans_le (mul_le_mul ?_ ?_ measureReal_nonneg hA0.le))
    · exact measureReal_mono inter_subset_left hAfin
    · exact (congrFun (indicator_one_mconvolution_indicator_one_eq hA hB) x).symm.trans_le
        (indicator_one_mconvolution_indicator_one_le_measureReal_right hBfin x)
  -- A product is popular if it has at least `t = s / (2 * K)` representations.
  set t := s / (2 * K)
  have ht : 0 < t := by positivity
  set P := {x : G | t ≤ μ.real (A ∩ x • B⁻¹)}
  have hP : MeasurableSet P := measurableSet_setOf_le_measureReal_inter_smul_inv hA hB t
  have hri := integrable_measureReal_inter_smul_inv hA hB hAfin hBfin
  refine ⟨P, hP, (hri.measure_ge_lt_top ht).ne, ?_, ?_⟩
  · have hM := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x ↦ measureReal_nonneg) hri t
    rw [integral_measureReal_inter_smul_inv hA hB hAfin hBfin, ← hs2] at hM
    exact le_of_mul_le_mul_left (hM.trans_eq (by simp only [t]; field_simp)) ht
  have hE := mulEnergy_le_mul_setIntegral_add hA hB hAfin hBfin ht.le hrs
  have hPr : (μ.prod μ).real (A ×ˢ B ∩ {p | p.1 * p.2 ∈ P}) =
      ∫ x in P, μ.real (A ∩ x • B⁻¹) ∂μ := by
    rw [measureReal_def, ← setLIntegral_measure_inter_smul_inv hA hB hP]
    exact (integral_toReal (measurable_measure_inter_smul_inv hA hB).aemeasurable
      (.of_forall fun x ↦ (measure_mono inter_subset_left).trans_lt hAfin.lt_top)).symm
  rw [← hPr, ← hs2] at hE
  rw [← hs2]
  have h1 : s ^ 3 ≤ K * s * (μ.prod μ).real (A ×ˢ B ∩ {p | p.1 * p.2 ∈ P}) + s ^ 3 / 2 :=
    (h.trans (mul_le_mul_of_nonneg_left hE hK.le)).trans_eq (by simp only [t]; field_simp)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hs
  linarith

/-- If every `a ∈ A` and `b ∈ B` are joined by paths `a, b₁, a₁, b` of measure at least `c` whose
consecutive products `a * b₁`, `a₁ * b₁`, `a₁ * b` lie in `P`, then `c * μ (A * B) ≤ μ P ^ 3`.
Indeed `a * b = (a * b₁) * (a₁ * b₁)⁻¹ * (a₁ * b)`, so `a * b` has at least `c` representations
`x * y⁻¹ * z` with `x, y, z ∈ P`. -/
private theorem mul_measure_mul_le [μ.IsInvInvariant] (hP : MeasurableSet P) {c : ℝ≥0∞}
    (h : ∀ a ∈ A, ∀ b ∈ B,
      c ≤ (μ.prod μ) {p | a * p.1 ∈ P ∧ p.2 * p.1 ∈ P ∧ p.2 * b ∈ P}) :
    c * μ (A * B) ≤ μ P ^ 3 := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isInvInvariant μ
  -- The points `(w, x, z)` with `x, z ∈ P` and `y = z * w⁻¹ * x ∈ P`, that is `w = x * y⁻¹ * z`.
  set T : Set (G × (G × G)) := {q | (q.2.1 ∈ P ∧ q.2.2 ∈ P) ∧ q.2.2 * q.1⁻¹ * q.2.1 ∈ P}
  have hT : MeasurableSet T :=
    ((hP.preimage (by fun_prop)).inter (hP.preimage (by fun_prop))).inter
      (hP.preimage (by fun_prop))
  have hTm := measurable_measure_prodMk_left (ν := μ.prod μ) hT
  have hsub : A * B ⊆ {w | c ≤ (μ.prod μ) (Prod.mk w ⁻¹' T)} := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine (h a ha b hb).trans_eq ?_
    -- The change of variables `x = a * b₁`, `z = a₁ * b` preserves `μ.prod μ`.
    rw [← ((measurePreserving_mul_left μ a).prod
      (measurePreserving_mul_right μ b)).measure_preimage
      (measurable_prodMk_left hT).nullMeasurableSet]
    congr 1
    ext p
    simp [T, mul_assoc, and_assoc, and_comm]
  have hslice (p : G × G) : μ ((·, p) ⁻¹' T) = (P ×ˢ P).indicator (fun _ ↦ μ P) p := by
    by_cases hp : p ∈ P ×ˢ P
    · rw [indicator_of_mem hp]
      have hmp := (measurePreserving_mul_right μ p.1).comp
        ((measurePreserving_mul_left μ p.2).comp (measurePreserving_inv μ))
      rw [← hmp.measure_preimage hP.nullMeasurableSet]
      congr 1
      ext w
      simp [T, hp.1, hp.2]
    · rw [indicator_of_notMem hp, ← measure_empty (μ := μ)]
      congr 1
      ext w
      simpa [T] using fun h1 h2 ↦ absurd ⟨h1, h2⟩ hp
  calc c * μ (A * B) ≤ c * μ {w | c ≤ (μ.prod μ) (Prod.mk w ⁻¹' T)} := by gcongr
    _ ≤ ∫⁻ w, (μ.prod μ) (Prod.mk w ⁻¹' T) ∂μ := mul_meas_ge_le_lintegral hTm c
    _ = μ P ^ 3 := by
      rw [← prod_apply hT, prod_apply_symm hT]
      simp_rw [hslice]
      rw [lintegral_indicator_const (hP.prod hP), prod_prod]
      ring

/-- **The Balog–Szemerédi–Gowers theorem for measures.** Let `μ` be a measure on a group
invariant under left translation and inversion, and `A`, `B` measurable sets of large multiplicative
energy: `μ.real A ^ (3 / 2) * μ.real B ^ (3 / 2) ≤ K * μ.mulEnergy A B`, where `1 ≤ K`. Then there
are measurable subsets `A' ⊆ A` and `B' ⊆ B`, of proportion at least `1 / (16 * K)` and
`1 / (8 * K)`, with small product set:
`μ (A' * B') ≤ 2 ^ 20 * K ^ 8 * μ.real A ^ (1 / 2) * μ.real B ^ (1 / 2)`.

If `A` or `B` has infinite measure then its real measure is `0`, and the statement is trivial. -/
theorem balog_szemeredi_gowers [μ.IsInvInvariant] (hA : MeasurableSet A)
    (hB : MeasurableSet B) {K : ℝ} (hK : 1 ≤ K)
    (h : μ.real A ^ (3 / 2 : ℝ) * μ.real B ^ (3 / 2 : ℝ) ≤ K * μ.mulEnergy A B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, MeasurableSet A' ∧ MeasurableSet B' ∧
      μ.real A ≤ 16 * K * μ.real A' ∧ μ.real B ≤ 8 * K * μ.real B' ∧
      μ (A' * B') ≤
        ENNReal.ofReal (2 ^ 20 * K ^ 8 * μ.real A ^ (1 / 2 : ℝ) * μ.real B ^ (1 / 2 : ℝ)) := by
  -- If `A` or `B` has real measure `0`, one of the two sets can be taken empty.
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with hA0 | hA0
  · exact ⟨∅, empty_subset _, B, subset_rfl, .empty, hB, by simp [← hA0],
      le_mul_of_one_le_left measureReal_nonneg (by linarith), by simp⟩
  rcases (measureReal_nonneg (μ := μ) (s := B)).eq_or_lt with hB0 | hB0
  · exact ⟨A, subset_rfl, ∅, empty_subset _, hA, .empty,
      le_mul_of_one_le_left measureReal_nonneg (by linarith), by simp [← hB0], by simp⟩
  have hAB : 0 < μ.real A * μ.real B := mul_pos hA0 hB0
  have hK0 : 0 < K := by linarith
  rw [← Real.mul_rpow hA0.le hB0.le] at h
  rw [show 2 ^ 20 * K ^ 8 * μ.real A ^ (1 / 2 : ℝ) * μ.real B ^ (1 / 2 : ℝ) =
    2 ^ 20 * K ^ 8 * √(μ.real A * μ.real B) by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hA0.le hB0.le, mul_assoc]]
  have h' : √(μ.real A * μ.real B) ^ 3 ≤ K * μ.mulEnergy A B := by
    refine le_of_eq_of_le ?_ h
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hAB.le]
    norm_num
  obtain ⟨P, hP, hPfin, hPle, hPAB⟩ := exists_measurableSet_popular hA hB hA0 hB0 hK0 h'
  obtain ⟨A', hA'A, B', hB'B, hA', hB', hμA, hμB, hpath⟩ :=
    exists_subset_forall_le_measureReal_paths (hP.preimage measurable_mul) hA hB
      ((div_le_one (by positivity)).2 (by linarith)) hPAB
  refine ⟨A', hA'A, B', hB'B, hA', hB', ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hμA (by positivity : 0 ≤ 16 * K)
    exact le_of_eq_of_le (by field_simp; norm_num) this
  · have := mul_le_mul_of_nonneg_left hμB (by positivity : 0 ≤ 8 * K)
    exact le_of_eq_of_le (by field_simp; norm_num) this
  set s := √(μ.real A * μ.real B)
  have hs : 0 < s := Real.sqrt_pos.2 hAB
  have hs2 : s ^ 2 = μ.real A * μ.real B := Real.sq_sqrt hAB.le
  set c : ℝ := (1 / (2 * K)) ^ 5 / 4096 * (μ.real A * μ.real B)
  have hc : 0 < c := by positivity
  have hle := mul_measure_mul_le (A := A') (B := B') (c := ENNReal.ofReal c) hP
    fun a ha b hb ↦ (ENNReal.ofReal_le_ofReal (hpath a ha b hb)).trans
      (ENNReal.ofReal_toReal_le.trans (measure_mono inter_subset_right))
  rw [← ENNReal.ofReal_toReal hPfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at hle
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1
    (hle.trans ?_)
  rw [← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ measureReal_nonneg hPle 3).trans_eq ?_)
  simp only [c, ← hs2]
  field_simp
  norm_num

/-- **The Balog–Szemerédi–Gowers theorem for measures**, for a single set. If `μ` is a measure on a
group invariant under left translation and inversion, and
`μ.real A ^ 3 ≤ K * μ.mulEnergy A A` with `1 ≤ K`, then `A` has a measurable subset
`A'` of proportion at least `1 / (16 * K)` with
`μ (A' * A'⁻¹) ≤ 2 ^ 43 * K ^ 17 * μ.real A`. -/
theorem balog_szemeredi_gowers_mul_inv [μ.IsInvInvariant]
    (hA : MeasurableSet A) {K : ℝ} (hK : 1 ≤ K) (h : μ.real A ^ 3 ≤ K * μ.mulEnergy A A) :
    ∃ A' ⊆ A, MeasurableSet A' ∧ μ.real A ≤ 16 * K * μ.real A' ∧
      μ (A' * A'⁻¹) ≤ ENNReal.ofReal (2 ^ 43 * K ^ 17 * μ.real A) := by
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with hA0 | hA0
  · exact ⟨∅, empty_subset _, .empty, by simp [← hA0], by simp⟩
  obtain ⟨A', hA'A, B', -, hA', -, hμA, hμB, hAB⟩ := balog_szemeredi_gowers hA hA hK (by
    rw [← Real.rpow_add hA0]
    norm_num
    exact_mod_cast h)
  refine ⟨A', hA'A, hA', hμA, ?_⟩
  rw [mul_assoc, ← Real.rpow_add hA0, add_halves, Real.rpow_one] at hAB
  have hB'0 : 0 < μ.real B' := by
    by_contra! hB'
    nlinarith
  have hinv : μ (B'⁻¹ * A'⁻¹) = μ (A' * B') := by rw [← mul_inv_rev, measure_inv]
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isInvInvariant μ
  have htri := ruzsa_triangle_inequality_mulInv_mulInv_mulInv μ A' B'⁻¹ A'
  rw [inv_inv, hinv, measure_inv] at htri
  have hB'pos := ENNReal.toReal_pos_iff.1 hB'0
  refine (ENNReal.mul_le_mul_iff_left hB'pos.1.ne' hB'pos.2.ne).1
    (htri.trans ((mul_le_mul' hAB hAB).trans ?_))
  rw [← ENNReal.ofReal_toReal hB'pos.2.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 ^ 20 * K ^ 8 * μ.real A * (2 ^ 20 * K ^ 8 * μ.real A)
      = 2 ^ 40 * K ^ 16 * μ.real A * μ.real A := by ring
    _ ≤ 2 ^ 40 * K ^ 16 * μ.real A * (8 * K * μ.real B') := by gcongr
    _ = 2 ^ 43 * K ^ 17 * μ.real A * μ.real B' := by ring

end MeasureTheory.Measure
