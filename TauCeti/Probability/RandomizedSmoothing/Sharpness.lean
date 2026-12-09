/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Floor
public import TauCeti.Probability.RandomizedSmoothing.CertifiedRadius

/-!
# Sharpness of the certified radius

Write `Φ` for the standard Gaussian cdf, `Φ⁻¹` for its quantile and `P_c(x)` for the class
probability `classProb σ C c x` of a base classifier `C` under Gaussian noise of scale `σ`.
Cohen's theorem, `smoothCertified_of_bounds`, certifies the smoothed classifier at `x` with
class `A` and radius `(σ / 2) (Φ⁻¹ pA - Φ⁻¹ pB)` as soon as `pA ≤ P_A(x)` and `P_c(x) ≤ pB` for
every `c ≠ A`. This file shows that the radius cannot be improved: the bounds `pA`, `pB` alone
never certify a larger radius.

The extremal classifier is built from a unit vector `u`. A point `y` is sent to its *level*
`Φ (⟪y - x, u⟫ / σ)`, which under the noise at `x` is uniformly distributed on `[0, 1]`. The
class `A` is assigned to the levels at most `pA`, the class `B` to the levels above `1 - pB`, and
the slab of levels in between is cut into consecutive pieces of length `pB`, each given its own
class. Along `u`, the classes `A` and `B` are half-spaces, so their probabilities at `x + s • u`
are `Φ (Φ⁻¹ pA - s / σ)` and `Φ (Φ⁻¹ pB + s / σ)`, and the second exceeds the first exactly
beyond Cohen's radius.

The slab uses `⌈(1 - pA - pB) / pB⌉₊` classes besides `A` and `B`, and this count is optimal:
since the class probabilities sum to one, any classifier with `P_A(x) ≤ pA < 1` and
`P_c(x) ≤ pB` for every `c ≠ A` has at least `2 + ⌈(1 - pA - pB) / pB⌉₊` classes.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.exists_classifier_classProb_add_smul`: the slab
  classifier, with its class probabilities at `x` and along `u`.
* `TauCeti.Probability.RandomizedSmoothing.exists_classifier_not_certified`: beyond Cohen's
  radius, some classifier with the same bounds at `x` prefers `B` to `A` at `x + δ`.
* `TauCeti.Probability.RandomizedSmoothing.exists_classifier_isGreatest_smoothCertified`: for
  `pB ≤ pA`, some classifier with these bounds is certified at exactly Cohen's radius and no
  more.
* `TauCeti.Probability.RandomizedSmoothing.two_add_ceil_le_card_of_classProb_le`: the number of
  classes the construction uses is necessary.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Theorem 2, with its proof in Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/-! ### Classes of levels -/

section Level

variable {pA pB : ℝ} {A B : ι} {e : ℕ → ι}

/-- The class of the slab construction at the level `v`: `A` for `v ≤ pA`, `B` for `1 - pB < v`,
and in between the class `e j` on the piece `(pA + j pB, pA + (j + 1) pB]`. -/
private def levelClass (pA pB : ℝ) (A B : ι) (e : ℕ → ι) (v : ℝ) : ι :=
  if v ≤ pA then A else if 1 - pB < v then B else e (⌈(v - pA) / pB⌉₊ - 1)

/-- Between the levels `pA` and `1 - pB`, the index of the piece is less than the number
`⌈(1 - pA - pB) / pB⌉₊` of pieces. -/
private theorem ceil_sub_one_lt (hpB : 0 < pB) {v : ℝ} (h1 : pA < v) (h2 : v ≤ 1 - pB) :
    ⌈(v - pA) / pB⌉₊ - 1 < ⌈(1 - pA - pB) / pB⌉₊ := by
  have hpos : 0 < ⌈(v - pA) / pB⌉₊ := Nat.ceil_pos.2 (div_pos (by linarith) hpB)
  have hle : ⌈(v - pA) / pB⌉₊ ≤ ⌈(1 - pA - pB) / pB⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hpB.le)
  omega

/-- A level of a class other than `A` and `B` lies in the slab, and its class is that of its
piece. -/
private theorem levelClass_eq_of_ne {c : ι} (hcA : c ≠ A) (hcB : c ≠ B) {v : ℝ}
    (h : levelClass pA pB A B e v = c) :
    pA < v ∧ v ≤ 1 - pB ∧ e (⌈(v - pA) / pB⌉₊ - 1) = c := by
  unfold levelClass at h
  split_ifs at h with h1 h2
  · exact absurd h.symm hcA
  · exact absurd h.symm hcB
  · exact ⟨not_le.1 h1, not_lt.1 h2, h⟩

variable (hpB : 0 < pB) (hAB : A ≠ B)
  (he : ∀ j < ⌈(1 - pA - pB) / pB⌉₊, e j ≠ A ∧ e j ≠ B)
include hpB hAB he

/-- The levels of class `A` are those at most `pA`. -/
private theorem levelClass_eq_left_iff {v : ℝ} : levelClass pA pB A B e v = A ↔ v ≤ pA := by
  unfold levelClass
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, hAB.symm]
  · simpa [h1] using (he _ (ceil_sub_one_lt hpB (not_le.1 h1) (not_lt.1 h2))).1

/-- The levels of class `B` are those above `1 - pB`. -/
private theorem levelClass_eq_right_iff (hsum : pA + pB ≤ 1) {v : ℝ} :
    levelClass pA pB A B e v = B ↔ 1 - pB < v := by
  unfold levelClass
  split_ifs with h1 h2
  · simp only [hAB, false_iff, not_lt]
    linarith
  · simp [h2]
  · simpa [h2] using (he _ (ceil_sub_one_lt hpB (not_le.1 h1) (not_lt.1 h2))).2

omit hAB he in
/-- If the slab classes are distinct, the levels of any class other than `A` and `B` lie in one
piece of length `pB`. -/
private theorem exists_setOf_levelClass_eq_subset (hinj : InjOn e (Iio ⌈(1 - pA - pB) / pB⌉₊))
    {c : ι} (hcA : c ≠ A) (hcB : c ≠ B) :
    ∃ α, {v | levelClass pA pB A B e v = c} ⊆ Ioc α (α + pB) := by
  by_cases hc : ∃ v, levelClass pA pB A B e v = c
  · obtain ⟨v₀, hv₀⟩ := hc
    obtain ⟨h₀A, h₀B, h₀⟩ := levelClass_eq_of_ne hcA hcB hv₀
    refine ⟨pA + (⌈(v₀ - pA) / pB⌉₊ - 1 : ℕ) * pB, fun v hv => ?_⟩
    obtain ⟨hvA, hvB, hv⟩ := levelClass_eq_of_ne hcA hcB hv
    -- Distinct pieces carry distinct classes, so `v` lies in the piece of `v₀`.
    have hidx : ⌈(v - pA) / pB⌉₊ - 1 = ⌈(v₀ - pA) / pB⌉₊ - 1 :=
      hinj (ceil_sub_one_lt hpB hvA hvB) (ceil_sub_one_lt hpB h₀A h₀B) (hv.trans h₀.symm)
    set j := ⌈(v₀ - pA) / pB⌉₊ - 1
    have hpos : 0 < ⌈(v - pA) / pB⌉₊ := Nat.ceil_pos.2 (div_pos (by linarith) hpB)
    have hceil : ⌈(v - pA) / pB⌉₊ = j + 1 := by omega
    rw [Nat.ceil_eq_iff (by omega : j + 1 ≠ 0), Nat.add_sub_cancel, lt_div_iff₀ hpB,
      div_le_iff₀ hpB] at hceil
    push_cast at hceil
    constructor <;> nlinarith [hceil.1, hceil.2]
  · push Not at hc
    exact ⟨0, fun v hv => absurd hv (hc v)⟩

end Level

/-- The class assignment of the slab construction is measurable. -/
private theorem measurable_levelClass [MeasurableSpace ι] {pA pB : ℝ} {A B : ι} {e : ℕ → ι} :
    Measurable (levelClass pA pB A B e) :=
  Measurable.ite measurableSet_Iic measurable_const <|
    Measurable.ite measurableSet_Ioi measurable_const <|
      (measurable_from_nat (f := fun n => e (n - 1))).comp (Measurable.nat_ceil (by fun_prop))

/-! ### Gaussian probabilities of levels -/

/-- At a level `p ∈ (0, 1)`, the Gaussian probability that the shifted level
`Φ (⟪z, u⟫ + r)` is at most `p` is `Φ (Φ⁻¹ p - r)`. -/
private theorem measureReal_setOf_cdf_inner_add_le {u : E} (hu : ‖u‖ = 1) {p : ℝ}
    (hp : p ∈ Ioo 0 1) (r : ℝ) :
    (stdGaussian E).real {z | cdf (gaussianReal 0 1) (⟪z, u⟫ + r) ≤ p} =
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile p - r) := by
  have hset : {z : E | cdf (gaussianReal 0 1) (⟪z, u⟫ + r) ≤ p} =
      {z | ⟪z, u⟫ ≤ (gaussianReal 0 1).quantile p - r} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, le_sub_iff_add_le,
      ← (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le (a := ⟪z, u⟫ + r),
      cdf_quantile_gaussianReal 0 one_ne_zero hp]
  rw [hset, measureReal_stdGaussian_setOf_inner_le hu]

/-- At a level `p ∈ (0, 1)`, the Gaussian probability that the shifted level
`Φ (⟪z, u⟫ + r)` exceeds `1 - p` is `Φ (Φ⁻¹ p + r)`. -/
private theorem measureReal_setOf_one_sub_lt_cdf_inner_add {u : E} (hu : ‖u‖ = 1) {p : ℝ}
    (hp : p ∈ Ioo 0 1) (r : ℝ) :
    (stdGaussian E).real {z | 1 - p < cdf (gaussianReal 0 1) (⟪z, u⟫ + r)} =
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile p + r) := by
  have hp' : 1 - p ∈ Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  -- The level exceeds `1 - p = Φ (-Φ⁻¹ p)` exactly on an open half-space with normal `-u`.
  have hset : {z : E | 1 - p < cdf (gaussianReal 0 1) (⟪z, u⟫ + r)} =
      {z | ⟪z, -u⟫ < (gaussianReal 0 1).quantile p + r} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, ← cdf_quantile_gaussianReal 0 one_ne_zero hp',
      (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
      quantile_gaussianReal_one_sub 0 1 hp, inner_neg_right]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_stdGaussian_setOf_inner_lt (by rwa [norm_neg])]

/-- Under the standard Gaussian the level `Φ ⟪z, u⟫` is uniform on `[0, 1]`, so it lies in a set
contained in `(α, β]` with probability at most `β - α`. -/
private theorem measureReal_setOf_cdf_inner_mem_le {u : E} (hu : ‖u‖ = 1) {S : Set ℝ}
    {α β : ℝ} (hS : S ⊆ Ioc α β) (hαβ : α ≤ β) :
    (stdGaussian E).real {z | cdf (gaussianReal 0 1) ⟪z, u⟫ ∈ S} ≤ β - α := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hΦ : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  calc (stdGaussian E).real {z | cdf (gaussianReal 0 1) ⟪z, u⟫ ∈ S}
      ≤ (stdGaussian E).real ((cdf (gaussianReal 0 1) ∘ fun z => ⟪z, u⟫) ⁻¹' Ioc α β) :=
        measureReal_mono fun _ hz => hS hz
    _ = (volume.restrict (Icc (0 : ℝ) 1)).real (Ioc α β) := by
        rw [← map_measureReal_apply (hΦ.comp (by fun_prop)) measurableSet_Ioc,
          ← Measure.map_map hΦ (by fun_prop), map_inner_stdGaussian_of_norm_eq_one hu,
          Measure.cdf_map_eq_volume_restrict]
    _ ≤ volume.real (Ioc α β) :=
        ENNReal.toReal_mono measure_Ioc_lt_top.ne (Measure.restrict_apply_le _ _)
    _ = β - α := Real.volume_real_Ioc_of_le hαβ

/-- With at least `2 + n` classes, there are `n` distinct classes other than `A` and `B`, listed
by the indices below `n`. -/
private theorem exists_injOn_ne_and_ne [Fintype ι] {A B : ι} (hAB : A ≠ B) {n : ℕ}
    (hn : 2 + n ≤ Fintype.card ι) :
    ∃ e : ℕ → ι, (∀ j < n, e j ≠ A ∧ e j ≠ B) ∧ InjOn e (Iio n) := by
  classical
  have hcard : Fintype.card {c : ι // c ≠ A ∧ c ≠ B} = Fintype.card ι - 2 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun c : ι => c ≠ A ∧ c ≠ B) =
        (Finset.univ.erase A).erase B by ext; simp [and_comm],
      Finset.card_erase_of_mem (by simp [hAB.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨emb⟩ : Nonempty (Fin n ↪ {c : ι // c ≠ A ∧ c ≠ B}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard]; omega)
  refine ⟨fun j => if h : j < n then (emb ⟨j, h⟩).val else A,
    fun j hj => by simpa [hj] using (emb ⟨j, hj⟩).property, fun i hi j hj h => ?_⟩
  simp only [mem_Iio.1 hi, mem_Iio.1 hj, dite_true] at h
  exact Fin.mk.inj_iff.1 (emb.injective (Subtype.ext h))

/-! ### The slab classifier -/

/-- The slab classifier: the class of the level `Φ (⟪y - x, u⟫ / σ)` of `y`. -/
private def slabClassifier (σ pA pB : ℝ) (A B : ι) (e : ℕ → ι) (x u y : E) : ι :=
  levelClass pA pB A B e (cdf (gaussianReal 0 1) (⟪y - x, u⟫ / σ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At the noisy input `x + s • u + σ • z`, the level of the slab classifier is
`Φ (⟪z, u⟫ + s / σ)`. -/
private theorem slabClassifier_add_smul_add_smul {σ : ℝ} (hσ : σ ≠ 0) {pA pB : ℝ} {A B : ι}
    {e : ℕ → ι} {x u : E} (hu : ‖u‖ = 1) (s : ℝ) (z : E) :
    slabClassifier σ pA pB A B e x u (x + s • u + σ • z) =
      levelClass pA pB A B e (cdf (gaussianReal 0 1) (⟪z, u⟫ + s / σ)) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [slabClassifier, show x + s • u + σ • z - x = s • u + σ • z by abel, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, huu]
  congr 2
  field_simp
  ring

/-- **The slab classifier.** Let `u` be a unit vector, `pA, pB > 0` with `pA + pB ≤ 1`, and
suppose there are at least `2 + ⌈(1 - pA - pB) / pB⌉₊` classes. Then for any two classes
`A ≠ B` there is a measurable classifier whose class probabilities under Gaussian noise of scale
`σ ≠ 0` are at most `pB` at `x` for every class other than `A`, and are
`Φ (Φ⁻¹ pA - s / σ)` for `A` and `Φ (Φ⁻¹ pB + s / σ)` for `B` at every point `x + s • u`. In
particular they are `pA` and `pB` at `x`. -/
theorem exists_classifier_classProb_add_smul [Fintype ι] [MeasurableSpace ι] {σ : ℝ}
    (hσ : σ ≠ 0) {pA pB : ℝ} (hpA : 0 < pA) (hpB : 0 < pB) (hsum : pA + pB ≤ 1)
    (hk : 2 + ⌈(1 - pA - pB) / pB⌉₊ ≤ Fintype.card ι) {A B : ι} (hAB : A ≠ B) (x : E) {u : E}
    (hu : ‖u‖ = 1) :
    ∃ C : E → ι, Measurable C ∧ (∀ c, c ≠ A → classProb σ C c x ≤ pB) ∧ ∀ s : ℝ,
      classProb σ C A (x + s • u) =
          cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile pA - s / σ) ∧
        classProb σ C B (x + s • u) =
          cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile pB + s / σ) := by
  -- Choose distinct classes other than `A` and `B` for the pieces of the slab.
  obtain ⟨e, he, hinj⟩ := exists_injOn_ne_and_ne hAB hk
  have hpA' : pA ∈ Ioo 0 1 := ⟨hpA, by linarith⟩
  have hpB' : pB ∈ Ioo 0 1 := ⟨hpB, by linarith⟩
  -- The class probabilities are Gaussian probabilities of the shifted level `Φ (⟪z, u⟫ + s / σ)`.
  have hprob : ∀ (c : ι) (s : ℝ), classProb σ (slabClassifier σ pA pB A B e x u) c (x + s • u) =
      (stdGaussian E).real
        {z | levelClass pA pB A B e (cdf (gaussianReal 0 1) (⟪z, u⟫ + s / σ)) = c} := by
    intro c s
    simp_rw [classProb_def, slabClassifier_add_smul_add_smul hσ hu]
  have hA : ∀ s : ℝ, classProb σ (slabClassifier σ pA pB A B e x u) A (x + s • u) =
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile pA - s / σ) := fun s => by
    simp_rw [hprob, levelClass_eq_left_iff hpB hAB he]
    exact measureReal_setOf_cdf_inner_add_le hu hpA' _
  have hB : ∀ s : ℝ, classProb σ (slabClassifier σ pA pB A B e x u) B (x + s • u) =
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile pB + s / σ) := fun s => by
    simp_rw [hprob, levelClass_eq_right_iff hpB hAB he hsum]
    exact measureReal_setOf_one_sub_lt_cdf_inner_add hu hpB' _
  refine ⟨slabClassifier σ pA pB A B e x u,
    measurable_levelClass.comp ((cdf (gaussianReal 0 1)).mono.measurable.comp (by fun_prop)),
    fun c hcA => ?_, fun s => ⟨hA s, hB s⟩⟩
  have hx := hprob c 0
  rw [zero_smul, add_zero] at hx
  by_cases hcB : c = B
  · subst hcB
    have := hB 0
    rw [zero_smul, add_zero, zero_div, add_zero,
      cdf_quantile_gaussianReal 0 one_ne_zero hpB'] at this
    exact this.le
  -- A slab class occupies one piece of the slab, which has probability `pB`.
  obtain ⟨α, hα⟩ := exists_setOf_levelClass_eq_subset hpB hinj hcA hcB
  simp_rw [hx, zero_div, add_zero]
  simpa using measureReal_setOf_cdf_inner_mem_le hu hα (by linarith)

/-! ### Sharpness -/

/-- Beyond Cohen's radius the probability of `B` overtakes that of `A`: if
`(σ / 2) (a - b) < s` with `σ > 0`, then `Φ (a - s / σ) < Φ (b + s / σ)`. -/
private theorem cdf_sub_div_lt_cdf_add_div {σ : ℝ} (hσ : 0 < σ) {a b s : ℝ}
    (hs : σ / 2 * (a - b) < s) :
    cdf (gaussianReal 0 1) (a - s / σ) < cdf (gaussianReal 0 1) (b + s / σ) := by
  refine strictMono_cdf_gaussianReal 0 one_ne_zero ?_
  have : a - b < 2 * s / σ := by
    rw [lt_div_iff₀ hσ]
    linarith
  linarith [show 2 * s / σ = s / σ + s / σ by ring]

/-- **Sharpness of Cohen's radius** (Cohen–Rosenfeld–Kolter, Theorem 2). Let `pA, pB > 0` with
`pA + pB ≤ 1`, and suppose there are at least `2 + ⌈(1 - pA - pB) / pB⌉₊` classes. For every
`δ` beyond the radius `(σ / 2) (Φ⁻¹ pA - Φ⁻¹ pB)` there is a measurable classifier with
`P_A(x) = pA`, `P_B(x) = pB` and `P_c(x) ≤ pB` for every `c ≠ A`, for which `B` is strictly more
probable than `A` at `x + δ`. -/
theorem exists_classifier_not_certified [Nontrivial E] [Fintype ι] [MeasurableSpace ι] {σ : ℝ}
    (hσ : 0 < σ) {pA pB : ℝ} (hpA : 0 < pA) (hpB : 0 < pB) (hsum : pA + pB ≤ 1)
    (hk : 2 + ⌈(1 - pA - pB) / pB⌉₊ ≤ Fintype.card ι) {A B : ι} (hAB : A ≠ B) (x δ : E)
    (hδ : σ / 2 * ((gaussianReal 0 1).quantile pA - (gaussianReal 0 1).quantile pB) < ‖δ‖) :
    ∃ C : E → ι, Measurable C ∧ classProb σ C A x = pA ∧ classProb σ C B x = pB ∧
      (∀ c, c ≠ A → classProb σ C c x ≤ pB) ∧
      classProb σ C A (x + δ) < classProb σ C B (x + δ) := by
  -- Write `δ = ‖δ‖ • u` for a unit vector `u`.
  obtain ⟨u, hu, hδu⟩ : ∃ u : E, ‖u‖ = 1 ∧ δ = ‖δ‖ • u := by
    rcases eq_or_ne δ 0 with rfl | hδ0
    · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
      exact ⟨u, hu, by simp⟩
    · exact ⟨‖δ‖⁻¹ • δ, norm_smul_inv_norm hδ0,
        (smul_inv_smul₀ (norm_ne_zero_iff.2 hδ0) δ).symm⟩
  obtain ⟨C, hC, hc, hs⟩ :=
    exists_classifier_classProb_add_smul hσ.ne' hpA hpB hsum hk hAB x hu
  have h0 := hs 0
  simp only [zero_smul, add_zero, zero_div, sub_zero] at h0
  refine ⟨C, hC, ?_, ?_, hc, ?_⟩
  · rw [h0.1, cdf_quantile_gaussianReal 0 one_ne_zero ⟨hpA, by linarith⟩]
  · rw [h0.2, cdf_quantile_gaussianReal 0 one_ne_zero ⟨hpB, by linarith⟩]
  · rw [hδu, (hs _).1, (hs _).2]
    exact cdf_sub_div_lt_cdf_add_div hσ hδ

/-- **Cohen's radius is the exact certified radius of some classifier.** Let
`0 < pB ≤ pA` with `pA + pB ≤ 1`, and suppose there are at least
`2 + ⌈(1 - pA - pB) / pB⌉₊` classes. Then some measurable classifier with `P_A(x) = pA`,
`P_B(x) = pB` and `P_c(x) ≤ pB` for every `c ≠ A` has `(σ / 2) (Φ⁻¹ pA - Φ⁻¹ pB)` as its
greatest certified radius at `x` with class `A`. -/
theorem exists_classifier_isGreatest_smoothCertified [Nontrivial E] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {σ : ℝ} (hσ : 0 < σ) {pA pB : ℝ}
    (hpB : 0 < pB) (hBA : pB ≤ pA) (hsum : pA + pB ≤ 1)
    (hk : 2 + ⌈(1 - pA - pB) / pB⌉₊ ≤ Fintype.card ι) {A B : ι} (hAB : A ≠ B) (x : E) :
    ∃ C : E → ι, Measurable C ∧ classProb σ C A x = pA ∧ classProb σ C B x = pB ∧
      (∀ c, c ≠ A → classProb σ C c x ≤ pB) ∧
      IsGreatest {R | SmoothCertified σ C x A R}
        (σ / 2 * ((gaussianReal 0 1).quantile pA - (gaussianReal 0 1).quantile pB)) := by
  have hpA' : pA ∈ Ioo 0 1 := ⟨hpB.trans_le hBA, by linarith⟩
  have hpB' : pB ∈ Ioo 0 1 := ⟨hpB, by linarith⟩
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  obtain ⟨C, hC, hc, hs⟩ :=
    exists_classifier_classProb_add_smul hσ.ne' hpA'.1 hpB hsum hk hAB x hu
  have h0 := hs 0
  simp only [zero_smul, add_zero, zero_div, sub_zero] at h0
  rw [cdf_quantile_gaussianReal 0 one_ne_zero hpA',
    cdf_quantile_gaussianReal 0 one_ne_zero hpB'] at h0
  refine ⟨C, hC, h0.1, h0.2, hc, smoothCertified_of_bounds hσ.le hC hpA' hpB' h0.1.ge hc,
    fun R hR => ?_⟩
  set R₀ := σ / 2 * ((gaussianReal 0 1).quantile pA - (gaussianReal 0 1).quantile pB) with hR₀def
  -- Since `pB ≤ pA`, Cohen's radius is nonnegative.
  have hR₀ : 0 ≤ R₀ := by
    refine mul_nonneg (by positivity) (sub_nonneg.2 (not_lt.1 fun h => ?_))
    have := strictMono_cdf_gaussianReal 0 one_ne_zero h
    rw [cdf_quantile_gaussianReal 0 one_ne_zero hpA',
      cdf_quantile_gaussianReal 0 one_ne_zero hpB'] at this
    linarith
  -- Beyond `R₀`, the point `x + s • u` halfway to `R` already prefers `B`.
  by_contra! hlt
  have hlt' := (smoothCertified_iff.1 hR) (((R₀ + R) / 2) • u)
    (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]; linarith) B hAB.symm
  rw [(hs _).1, (hs _).2] at hlt'
  exact hlt'.not_gt (cdf_sub_div_lt_cdf_add_div hσ (by rw [← hR₀def]; linarith))

/-- **The number of classes is necessary.** If `P_A(x) ≤ pA < 1` and `P_c(x) ≤ pB` for every
class `c ≠ A`, then there are at least `2 + ⌈(1 - pA - pB) / pB⌉₊` classes, since the class
probabilities sum to one. These bounds force `pB > 0`. -/
theorem two_add_ceil_le_card_of_classProb_le [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {σ : ℝ} {C : E → ι} (hC : Measurable C) {x : E} {A : ι}
    {pA pB : ℝ} (hpA : pA < 1) (hA : classProb σ C A x ≤ pA)
    (hB : ∀ c, c ≠ A → classProb σ C c x ≤ pB) :
    2 + ⌈(1 - pA - pB) / pB⌉₊ ≤ Fintype.card ι := by
  classical
  have hsum := sum_classProb hC σ x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A)] at hsum
  -- The classes other than `A` carry probability at least `1 - pA`, each at most `pB`.
  have hrest : ∑ c ∈ Finset.univ.erase A, classProb σ C c x ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * pB := by
    calc ∑ c ∈ Finset.univ.erase A, classProb σ C c x ≤ ∑ _c ∈ Finset.univ.erase A, pB :=
          Finset.sum_le_sum fun c hc => hB c (Finset.ne_of_mem_erase hc)
      _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * pB := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul]
  have hpos : 0 < ((Fintype.card ι - 1 : ℕ) : ℝ) * pB := by linarith
  have hpB : 0 < pB := pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  have hm : 1 ≤ Fintype.card ι - 1 := by
    by_contra! h
    rw [Nat.lt_one_iff.1 h, Nat.cast_zero, zero_mul] at hpos
    exact hpos.false
  have hceil : ⌈(1 - pA - pB) / pB⌉₊ ≤ Fintype.card ι - 2 := by
    rw [Nat.ceil_le, div_le_iff₀ hpB, show Fintype.card ι - 2 = (Fintype.card ι - 1) - 1 by omega,
      Nat.cast_sub hm, Nat.cast_one]
    nlinarith
  omega

end TauCeti.Probability.RandomizedSmoothing
