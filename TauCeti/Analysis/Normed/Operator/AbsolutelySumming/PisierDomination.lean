/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.WeakLpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.RCLike.ContinuousMap
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import TauCeti.Analysis.Normed.Order.OrderUnit
import TauCeti.Analysis.Normed.Order.PositiveLinearMap
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Pisier's domination theorem on `C(K)`

Let `K` be a nonempty compact Hausdorff space, `𝕜` be `ℝ` or `ℂ`, `1 ≤ q < ∞` and
`T : C(K, 𝕜) →L[𝕜] E`. Suppose `T` is `(q, 1)`-summing with constant `π`: the `ℓ^q` norm of
every finite image family `(T fᵢ)` is at most `π` times the weak `ℓ¹` norm of `(fᵢ)`. Then
there is a regular Borel probability measure `μ` on `K` with the mixed domination estimate
`‖T g‖ ≤ q ^ (1 / q) π (∫ ‖g‖ dμ) ^ (1 / q) ‖g‖ ^ (1 - 1 / q)` for every continuous `g`.

Together with `ContinuousLinearMap.norm_toLp_le_mul_weakLpNorm_one_of_mixed_bound`, which proves
the converse with the same constant, this shows that the best mixed domination constant lies
between the `(q, 1)`-summing constant and `q ^ (1 / q)` times it. It is the first step of
Pisier's factorization of `(q, 1)`-summing operators on `C(K)` through the Lorentz space
`L^{q,1}(μ)`.

The measure arises as a weak-star limit. Write `A` for the supremum of `∑ ‖T fᵢ‖ ^ q` over finite
families with `∑ |fᵢ| ≤ 1` pointwise, so `A ≤ π ^ q`. Take near maximizers `(fᵢ)` and norming
functionals `yᵢ` of their images. The real functionals
`g ↦ (∑ ‖T fᵢ‖ ^ q)⁻¹ ∑ ‖T fᵢ‖ ^ (q - 1) re yᵢ (T (g fᵢ))` on `C(K, ℝ)` take the value one at
`1` and have norms tending to one. By the Banach–Alaoglu theorem they have a weak-star limit point,
which is a positive normalized functional, hence integration against a regular probability measure
`μ` by the Riesz–Markov–Kakutani theorem. For `‖h‖ ≤ 1` the families `(h, (1 - |h|) fᵢ)` are
admissible, and Hölder's inequality in the limit gives
`‖T h‖ ^ q ≤ A (1 - (1 - ∫ |h| dμ) ^ q) ≤ q A ∫ |h| dμ`.

## Main results

* `ContinuousLinearMap.exists_isProbabilityMeasure_mixed_bound_of_summing`: a `(q, 1)`-summing
  operator on `C(K, 𝕜)` with constant `π` satisfies the mixed domination estimate with constant
  `q ^ (1 / q) π` for some regular probability measure on `K`.
* `ContinuousLinearMap.exists_isProbabilityMeasure_setLIntegral_bound_of_summing`: the same
  measure and constant dominate `‖T f‖` by the tail integral `∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt`, the
  normalized Lorentz gauge `‖f‖_{q,1} / q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 74–79.
* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Topology TauCeti
open scoped ENNReal

namespace ContinuousLinearMap

variable {K 𝕜 E : Type*} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The pointwise norm of a continuous function, as a real continuous function. -/
private abbrev normCM (h : C(K, 𝕜)) : C(K, ℝ) :=
  ⟨fun t ↦ ‖h t‖, h.continuous.norm⟩

/-- The `r`-th power sums `∑ ‖T fᵢ‖ ^ r` over finite families whose pointwise sum of moduli is
at most one. Their supremum is the `r`-th power of the `(r, 1)`-summing constant of `T`. -/
private def powerSums (T : C(K, 𝕜) →L[𝕜] E) (r : ℝ) : Set ℝ :=
  {s | ∃ (n : ℕ) (f : Fin n → C(K, 𝕜)), (∀ t, ∑ i, ‖f i t‖ ≤ 1) ∧ ∑ i, ‖T (f i)‖ ^ r = s}

/-- A finite `(q, 1)`-summing bound `π` bounds every power sum by `π ^ q`. -/
private theorem le_rpow_of_mem_powerSums {T : C(K, 𝕜) →L[𝕜] E} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {π : ℝ} (hπ : 0 ≤ π)
    (hT : ∀ (n : ℕ) (f : Fin n → C(K, 𝕜)),
      ‖WithLp.toLp q (fun i ↦ T (f i))‖ ≤ π * weakLpNorm (𝕜 := 𝕜) 1 f)
    {s : ℝ} (hs : s ∈ powerSums T q.toReal) : s ≤ π ^ q.toReal := by
  obtain ⟨n, f, hf, rfl⟩ := hs
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hW : weakLpNorm (𝕜 := 𝕜) 1 f ≤ 1 := by
    rw [ContinuousMap.weakLpNorm_eq_norm_piLp]
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ ?_
    simpa [PiLp.norm_eq_of_L1] using hf t
  have h := (hT n f).trans (mul_le_of_le_one_right hπ hW)
  rw [PiLp.norm_eq_sum hq0, one_div, Real.rpow_inv_le_iff_of_pos
    (Finset.sum_nonneg fun _ _ ↦ by positivity) hπ hq0] at h
  simpa using h

omit [CompactSpace K] in
/-- An upper bound `A` for the power sums controls `∑ ‖T fᵢ‖ ^ r` by `A w ^ r` for every family
whose pointwise sum of moduli is at most `w`. -/
private theorem sum_rpow_le_of_forall_sum_le {T : C(K, 𝕜) →L[𝕜] E} {r A : ℝ} (hr : 0 < r)
    (hA : ∀ s ∈ powerSums T r, s ≤ A) {n : ℕ} (f : Fin n → C(K, 𝕜)) {w : ℝ}
    (hw : ∀ t, ∑ i, ‖f i t‖ ≤ w) (hw0 : 0 ≤ w) :
    ∑ i, ‖T (f i)‖ ^ r ≤ A * w ^ r := by
  rcases hw0.eq_or_lt with rfl | hw0
  · have hf (i : Fin n) : f i = 0 := by
      ext t
      have := (Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j t)) (Finset.mem_univ i)).trans
        (hw t)
      simpa using le_antisymm this (norm_nonneg _)
    simp [hf, Real.zero_rpow hr.ne']
  · set c : 𝕜 := ((w⁻¹ : ℝ) : 𝕜)
    have hc : ‖c‖ = w⁻¹ := by simp [c, abs_of_pos hw0]
    have hmem : ∑ i, ‖T (c • f i)‖ ^ r ∈ powerSums T r := by
      refine ⟨n, fun i ↦ c • f i, fun t ↦ ?_, rfl⟩
      simp only [smul_apply, norm_smul, hc, ← Finset.mul_sum]
      exact (inv_mul_le_one₀ hw0).2 (hw t)
    have h := hA _ hmem
    simp only [map_smul, norm_smul, hc, Real.mul_rpow (inv_nonneg.2 hw0.le) (norm_nonneg _),
      ← Finset.mul_sum, Real.inv_rpow hw0.le] at h
    rwa [inv_mul_le_iff₀ (by positivity), mul_comm] at h

/-- The real functional `g ↦ S⁻¹ ∑ ‖T fᵢ‖ ^ (r - 1) re yᵢ (T (g fᵢ))` on `C(K, ℝ)`, with
`S = ∑ ‖T fᵢ‖ ^ r`. For near maximizers `f` and norming functionals `y` it nearly attains the
`(r, 1)`-summing constant. -/
private def testFunctional (T : C(K, 𝕜) →L[𝕜] E) (r : ℝ) {n : ℕ} (f : Fin n → C(K, 𝕜))
    (y : Fin n → StrongDual 𝕜 E) : C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun g := (∑ i, ‖T (f i)‖ ^ r)⁻¹ *
    ∑ i, ‖T (f i)‖ ^ r / ‖T (f i)‖ * RCLike.re (y i (T (g.realToRCLike 𝕜 * f i)))
  map_add' g₁ g₂ := by
    simp only [← ContinuousMap.realToRCLikeStarAlgHom_apply, map_add, add_mul,
      RCLike.re.map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [← ContinuousMap.realToRCLikeStarAlgHom_apply, map_smul, smul_mul_assoc,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) c,
      smul_eq_mul, RCLike.re_ofReal_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

section TestFunctional

variable {T : C(K, 𝕜) →L[𝕜] E} {r : ℝ} {n : ℕ} {f : Fin n → C(K, 𝕜)}
  {y : Fin n → StrongDual 𝕜 E}

private theorem testFunctional_apply (g : C(K, ℝ)) :
    testFunctional T r f y g = (∑ i, ‖T (f i)‖ ^ r)⁻¹ *
      ∑ i, ‖T (f i)‖ ^ r / ‖T (f i)‖ *
        RCLike.re (y i (T (g.realToRCLike 𝕜 * f i))) := (rfl)

/-- The test functional is bounded by the normalized `r`-th power sum of the images of the
products `g fᵢ`. -/
private theorem testFunctional_le (hr : 1 ≤ r) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hS : 0 < ∑ i, ‖T (f i)‖ ^ r) (g : C(K, ℝ)) :
    testFunctional T r f y g ≤
      ((∑ i, ‖T (g.realToRCLike 𝕜 * f i)‖ ^ r) / ∑ i, ‖T (f i)‖ ^ r) ^ r⁻¹ := by
  set S := ∑ i, ‖T (f i)‖ ^ r
  set B := ∑ i, ‖T (g.realToRCLike 𝕜 * f i)‖ ^ r
  have hre (i : Fin n) : RCLike.re (y i (T (g.realToRCLike 𝕜 * f i))) ≤
      ‖T (g.realToRCLike 𝕜 * f i)‖ :=
    (RCLike.re_le_norm _).trans ((le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (hy i)))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  -- Weighted Hölder with weights `aᵢ ^ r` applied to `bᵢ / aᵢ`, where `aᵢ = ‖T fᵢ‖` and
  -- `bᵢ = ‖T (g fᵢ)‖`; the terms with `aᵢ = 0` vanish on both sides.
  have hHolder := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hr
    (fun i ↦ ‖T (f i)‖ ^ r) (fun i ↦ ‖T (g.realToRCLike 𝕜 * f i)‖ / ‖T (f i)‖)
    (fun _ ↦ by positivity) fun _ ↦ by positivity
  have hterm (i : Fin n) : ‖T (f i)‖ ^ r * (‖T (g.realToRCLike 𝕜 * f i)‖ / ‖T (f i)‖) ^ r ≤
      ‖T (g.realToRCLike 𝕜 * f i)‖ ^ r := by
    rcases (norm_nonneg (T (f i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      positivity
    · rw [Real.div_rpow (norm_nonneg _) hpos.le, mul_div_cancel₀ _ (by positivity)]
  have hsum : ∑ i, ‖T (f i)‖ ^ r / ‖T (f i)‖ * RCLike.re (y i (T (g.realToRCLike 𝕜 * f i))) ≤
      S ^ (1 - r⁻¹) * B ^ r⁻¹ := calc
    _ ≤ ∑ i, ‖T (f i)‖ ^ r * (‖T (g.realToRCLike 𝕜 * f i)‖ / ‖T (f i)‖) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hre i) (norm_nonneg _))
          (by positivity)
    _ ≤ _ := hHolder.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)) (by positivity))
  calc
    testFunctional T r f y g ≤ S⁻¹ * (S ^ (1 - r⁻¹) * B ^ r⁻¹) := by
      rw [testFunctional_apply]
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hS.le)
    _ = (B / S) ^ r⁻¹ := by
      rw [Real.div_rpow hB hS.le, Real.rpow_sub hS, Real.rpow_one]
      field_simp

/-- The test functional of a near maximizer takes the value one at the constant function. -/
private theorem testFunctional_one (hr : 0 < r) (hy : ∀ i, y i (T (f i)) = ‖T (f i)‖)
    (hS : 0 < ∑ i, ‖T (f i)‖ ^ r) :
    testFunctional T r f y 1 = 1 := by
  have h (i : Fin n) : ‖T (f i)‖ ^ r / ‖T (f i)‖ *
      RCLike.re (y i (T ((1 : C(K, ℝ)).realToRCLike 𝕜 * f i))) = ‖T (f i)‖ ^ r := by
    rw [← ContinuousMap.realToRCLikeStarAlgHom_apply, map_one, one_mul, hy i, RCLike.ofReal_re]
    rcases (norm_nonneg (T (f i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hr.ne', zero_div, zero_mul]
    · exact div_mul_cancel₀ _ hpos.ne'
  rw [testFunctional_apply, Finset.sum_congr rfl fun i _ ↦ h i, inv_mul_cancel₀ hS.ne']

/-- The test functional is bounded by `(A / S) ^ (1 / r)` in the uniform norm, where `A` bounds the
power sums and `S = ∑ ‖T fᵢ‖ ^ r`. -/
private theorem testFunctional_le_mul_norm (hr : 1 ≤ r) {A : ℝ}
    (hA : ∀ s ∈ powerSums T r, s ≤ A) (hf : ∀ t, ∑ i, ‖f i t‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hS : 0 < ∑ i, ‖T (f i)‖ ^ r) (g : C(K, ℝ)) :
    testFunctional T r f y g ≤ (A / ∑ i, ‖T (f i)‖ ^ r) ^ r⁻¹ * ‖g‖ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpt (t : K) : ∑ i, ‖(g.realToRCLike 𝕜 * f i) t‖ ≤ ‖g‖ := by
    simp only [mul_apply, ContinuousMap.realToRCLike_apply, norm_mul, RCLike.norm_ofReal,
      ← Finset.mul_sum]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf t)).trans (by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm t)
  have hB := sum_rpow_le_of_forall_sum_le hr0 hA _ hpt (norm_nonneg g)
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun _ _ ↦ by positivity).trans (hA _ ⟨n, f, hf, rfl⟩)
  refine (testFunctional_le hr hy hS g).trans ?_
  calc
    _ ≤ (A * ‖g‖ ^ r / ∑ i, ‖T (f i)‖ ^ r) ^ r⁻¹ :=
      Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hS.le)
        (div_le_div_of_nonneg_right hB hS.le) (inv_nonneg.2 hr0.le)
    _ = (A / ∑ i, ‖T (f i)‖ ^ r) ^ r⁻¹ * ‖g‖ := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_rpow_inv (norm_nonneg _) hr0.ne']

/-- The two-sided form of `testFunctional_le_mul_norm`. -/
private theorem abs_testFunctional_le_mul_norm (hr : 1 ≤ r) {A : ℝ}
    (hA : ∀ s ∈ powerSums T r, s ≤ A) (hf : ∀ t, ∑ i, ‖f i t‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hS : 0 < ∑ i, ‖T (f i)‖ ^ r) (g : C(K, ℝ)) :
    |testFunctional T r f y g| ≤ (A / ∑ i, ‖T (f i)‖ ^ r) ^ r⁻¹ * ‖g‖ := by
  have hneg := testFunctional_le_mul_norm hr hA hf hy hS (-g)
  rw [map_neg, norm_neg] at hneg
  exact abs_le.2 ⟨by linarith, testFunctional_le_mul_norm hr hA hf hy hS g⟩

/-- The key estimate: for `‖h‖ ≤ 1` the admissible family `(h, (1 - |h|) fᵢ)` and Hölder's
inequality give `‖T h‖ ^ r + S max(0, φ(1 - |h|)) ^ r ≤ A` for the test functional `φ`. -/
private theorem rpow_add_mul_max_testFunctional_le (hr : 1 ≤ r) {A : ℝ}
    (hA : ∀ s ∈ powerSums T r, s ≤ A) (hf : ∀ t, ∑ i, ‖f i t‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hS : 0 < ∑ i, ‖T (f i)‖ ^ r) {h : C(K, 𝕜)} (hh : ‖h‖ ≤ 1) :
    ‖T h‖ ^ r + (∑ i, ‖T (f i)‖ ^ r) * max 0 (testFunctional T r f y (1 - normCM h)) ^ r ≤
      A := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set S := ∑ i, ‖T (f i)‖ ^ r
  set g : C(K, ℝ) := 1 - normCM h
  set B := ∑ i, ‖T (g.realToRCLike 𝕜 * f i)‖ ^ r
  have hht (t : K) : ‖h t‖ ≤ 1 := (h.norm_coe_le_norm t).trans hh
  -- The family `(h, (1 - |h|) fᵢ)` is admissible.
  have hmem : ‖T h‖ ^ r + B ∈ powerSums T r := by
    refine ⟨n + 1, Fin.cons h fun i ↦ g.realToRCLike 𝕜 * f i, fun t ↦ ?_, by
      simp [Fin.sum_univ_succ, B]⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_apply,
      ContinuousMap.realToRCLike_apply, norm_mul, RCLike.norm_ofReal, ← Finset.mul_sum, g,
      sub_apply, one_apply, ContinuousMap.coe_mk,
      abs_of_nonneg (sub_nonneg.2 (hht t))]
    nlinarith [hf t, hht t]
  -- Hölder bounds the second term by `B`.
  have hSB : S * max 0 (testFunctional T r f y g) ^ r ≤ B := by
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
    rcases le_total (testFunctional T r f y g) 0 with hneg | hpos
    · rw [max_eq_left hneg, Real.zero_rpow hr0.ne', mul_zero]
      exact hB
    · rw [max_eq_right hpos, ← le_div_iff₀' hS]
      calc
        _ ≤ (((B / S) ^ r⁻¹) ^ r) := by
          gcongr
          exact testFunctional_le hr hy hS g
        _ = B / S := Real.rpow_inv_rpow (div_nonneg hB hS.le) hr0.ne'
  linarith [hA _ hmem]

end TestFunctional

omit [CompactSpace K] in
private theorem powerSums_nonempty (T : C(K, 𝕜) →L[𝕜] E) (r : ℝ) : (powerSums T r).Nonempty :=
  ⟨0, 0, Fin.elim0, by simp, by simp⟩

omit [CompactSpace K] in
/-- Near maximizers of the power sums: admissible families `f n` with norming functionals `y n`
whose power sums `S n` lie in `[A / 2, A]` and tend to the supremum `A > 0`. -/
private theorem exists_nearMaximizers {T : C(K, 𝕜) →L[𝕜] E} {r : ℝ}
    (hbdd : BddAbove (powerSums T r)) (hA : 0 < sSup (powerSums T r)) :
    ∃ (m : ℕ → ℕ) (f : ∀ n, Fin (m n) → C(K, 𝕜)) (y : ∀ n, Fin (m n) → StrongDual 𝕜 E),
      (∀ n t, ∑ i, ‖f n i t‖ ≤ 1) ∧ (∀ n i, ‖y n i‖ ≤ 1 ∧ y n i (T (f n i)) = ‖T (f n i)‖) ∧
      (∀ n, sSup (powerSums T r) / 2 ≤ ∑ i, ‖T (f n i)‖ ^ r) ∧
      Tendsto (fun n ↦ ∑ i, ‖T (f n i)‖ ^ r) atTop (𝓝 (sSup (powerSums T r))) := by
  set A := sSup (powerSums T r)
  have hex (n : ℕ) : ∃ (m : ℕ) (f : Fin m → C(K, 𝕜)), (∀ t, ∑ i, ‖f i t‖ ≤ 1) ∧
      A - A / (n + 2) < ∑ i, ‖T (f i)‖ ^ r := by
    obtain ⟨s, ⟨m, f, hf, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (powerSums_nonempty T r)
      (sub_lt_self A (by positivity) : A - A / (n + 2) < A)
    exact ⟨m, f, hf, hs⟩
  choose m f hf hS using hex
  choose y hy using fun n i ↦ exists_dual_vector'' 𝕜 (T (f n i))
  have hSA (n : ℕ) : ∑ i, ‖T (f n i)‖ ^ r ≤ A := le_csSup hbdd ⟨_, _, hf n, rfl⟩
  refine ⟨m, f, y, hf, hy, fun n ↦ ?_, ?_⟩
  · have : A / (n + 2) ≤ A / 2 :=
      div_le_div_of_nonneg_left hA.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    linarith [hS n]
  · have h0 : Tendsto (fun n : ℕ ↦ A - A / ((n : ℝ) + 2)) atTop (𝓝 A) := by
      have : Tendsto (fun n : ℕ ↦ A / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n ↦ (hS n).le) hSA

/-- For `A > 0` a weak-star limit point of the test functionals of near maximizers is a
functional `L` of norm at most one with `L 1 = 1` and
`‖T h‖ ^ r + A max(0, L(1 - |h|)) ^ r ≤ A` whenever `‖h‖ ≤ 1`. -/
private theorem exists_normalized_functional {T : C(K, 𝕜) →L[𝕜] E} {r : ℝ} (hr : 1 ≤ r)
    (hbdd : BddAbove (powerSums T r)) (hA : 0 < sSup (powerSums T r)) :
    ∃ L : StrongDual ℝ C(K, ℝ), (∀ g, |L g| ≤ ‖g‖) ∧ L 1 = 1 ∧
      ∀ h : C(K, 𝕜), ‖h‖ ≤ 1 → ‖T h‖ ^ r + sSup (powerSums T r) *
        max 0 (L (1 - normCM h)) ^ r ≤ sSup (powerSums T r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨m, f, y, hf, hy, hS2, hSlim⟩ := exists_nearMaximizers hbdd hA
  set A := sSup (powerSums T r)
  have hAub : ∀ s ∈ powerSums T r, s ≤ A := fun s hs ↦ le_csSup hbdd hs
  set S : ℕ → ℝ := fun n ↦ ∑ i, ‖T (f n i)‖ ^ r
  have hSpos (n : ℕ) : 0 < S n := by linarith [hS2 n]
  -- The test functionals have norms `c n = (A / S n) ^ (1 / r)`, which tend to one.
  set c : ℕ → ℝ := fun n ↦ (A / S n) ^ r⁻¹
  have hc2 (n : ℕ) : c n ≤ 2 := by
    have h1 : 1 ≤ A / S n := (one_le_div (hSpos n)).2 (hAub _ ⟨_, _, hf n, rfl⟩)
    calc
      c n ≤ (A / S n) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (inv_le_one_of_one_le₀ hr)
      _ ≤ 2 := by rw [Real.rpow_one, div_le_iff₀ (hSpos n)]; linarith [hS2 n]
  have hle (n : ℕ) (g : C(K, ℝ)) : |testFunctional T r (f n) (y n) g| ≤ c n * ‖g‖ :=
    abs_testFunctional_le_mul_norm hr hAub (hf n) (fun i ↦ (hy n i).1) (hSpos n) g
  have habs (n : ℕ) (g : C(K, ℝ)) : ‖testFunctional T r (f n) (y n) g‖ ≤ 2 * ‖g‖ :=
    (hle n g).trans (mul_le_mul_of_nonneg_right (hc2 n) (norm_nonneg g))
  -- Banach–Alaoglu: the test functionals converge weak-star along an ultrafilter finer than
  -- `atTop`.
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨Φ, -, hΦ⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(K, ℝ)) 2).ultrafilter_le_nhds
      (U.map fun n ↦ StrongDual.toWeakDual
        ((testFunctional T r (f n) (y n)).mkContinuous 2 (habs n))) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact univ_mem' fun n ↦ by
          simpa using LinearMap.mkContinuous_norm_le _ zero_le_two (habs n))
  rw [Ultrafilter.coe_map] at hΦ
  have hlim (g : C(K, ℝ)) : Tendsto (fun n ↦ testFunctional T r (f n) (y n) g) U (𝓝 (Φ g)) :=
    ((WeakDual.continuous_eval continuous_id g).tendsto Φ).comp hΦ
  have hclim : Tendsto c U (𝓝 1) := by
    have := ((tendsto_const_nhds (x := A)).div (hSlim.mono_left hU) hA.ne').rpow_const
      (p := r⁻¹) (Or.inl (by simp [hA.ne']))
    simpa [hA.ne'] using this
  refine ⟨WeakDual.toStrongDual Φ, fun g ↦ ?_, ?_, fun h hh ↦ ?_⟩
  · -- `|φ g| ≤ c ‖g‖` with `c → 1` gives `|Φ g| ≤ ‖g‖`.
    simpa using le_of_tendsto_of_tendsto (hlim g).abs (hclim.mul_const ‖g‖)
      (Eventually.of_forall fun n ↦ hle n g)
  · exact tendsto_nhds_unique (hlim 1) (by
      simp only [testFunctional_one hr0 (fun i ↦ (hy _ i).2) (hSpos _)]
      exact tendsto_const_nhds)
  · -- The key estimate passes to the limit.
    refine le_of_tendsto' (tendsto_const_nhds.add ((hSlim.mono_left hU).mul
      ((tendsto_const_nhds.max (hlim _)).rpow_const (Or.inr hr0.le)))) fun n ↦ ?_
    exact rpow_add_mul_max_testFunctional_le hr hAub (hf n) (fun i ↦ (hy n i).1) (hSpos n) hh

section Measure

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- There is a regular probability measure `ν` on `K` with `‖T h‖ ^ r ≤ r A ∫ ‖h‖ dν` whenever
`‖h‖ ≤ 1`, where `A` is the supremum of the power sums. -/
private theorem exists_isProbabilityMeasure_rpow_le [Nonempty K] {T : C(K, 𝕜) →L[𝕜] E} {r : ℝ}
    (hr : 1 ≤ r) (hbdd : BddAbove (powerSums T r)) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ h : C(K, 𝕜), ‖h‖ ≤ 1 →
      ‖T h‖ ^ r ≤ r * sSup (powerSums T r) * ∫ t, ‖h t‖ ∂ν := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set A := sSup (powerSums T r)
  have hsingle (h : C(K, 𝕜)) (hh : ‖h‖ ≤ 1) : ‖T h‖ ^ r ≤ A :=
    le_csSup hbdd ⟨1, fun _ ↦ h, fun t ↦ by simpa using (h.norm_coe_le_norm t).trans hh, by simp⟩
  have hA0 : 0 ≤ A := by simpa [Real.zero_rpow hr0.ne'] using hsingle 0 (by simp)
  rcases hA0.eq_or_lt with hA | hA
  · -- If `A = 0` then `T` vanishes on the unit ball, and any regular probability measure works.
    obtain ⟨x⟩ := ‹Nonempty K›
    obtain ⟨ν, hν, hνr, -⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
      (ContinuousMap.evalCLM ℝ x).toLinearMap (by simp)
      fun g hg ↦ by simpa using ContinuousMap.le_def.1 hg x
    refine ⟨ν, hν, hνr, fun h hh ↦ ?_⟩
    rw [← hA, mul_zero, zero_mul]
    exact (hsingle h hh).trans hA.symm.le
  · obtain ⟨L, hLabs, hL1, hL⟩ := exists_normalized_functional hr hbdd hA
    obtain ⟨ν, hν, hνr, hνL⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
      L.toLinearMap (by simp [hL1]) fun g hg ↦
        LinearMapClass.apply_nonneg_of_abs_apply_le_mul_norm L (by simpa [hL1] using hLabs)
          (TauCeti.isOrderUnitNorm_continuousMap_one.nonneg_iff_norm_smul_sub_le.1 hg)
    refine ⟨ν, hν, hνr, fun h hh ↦ ?_⟩
    have hkey := hL h hh
    rw [map_sub, hL1, show L (normCM h) = ∫ t, ‖h t‖ ∂ν by simpa [hL1] using (hνL (normCM h)).symm]
      at hkey
    set x := ∫ t, ‖h t‖ ∂ν
    rcases le_or_gt 1 x with hx1 | hx1
    · have hrx : 1 ≤ r * x := by nlinarith
      nlinarith [hsingle h hh]
    · -- Bernoulli's inequality `(1 - x) ^ r ≥ 1 - r x`.
      rw [max_eq_right (by linarith)] at hkey
      have hb := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) hr
      rw [← sub_eq_add_neg] at hb
      nlinarith [mul_le_mul_of_nonneg_left hb hA.le]

/-- **Pisier's domination theorem.** Let `K` be a nonempty compact Hausdorff space and
`1 ≤ q < ∞`. If `T : C(K, 𝕜) →L[𝕜] E` is `(q, 1)`-summing with constant `π`, that is
`‖(T fᵢ)ᵢ‖_{ℓ^q} ≤ π ‖(fᵢ)ᵢ‖_{weak ℓ¹}` for every finite family, then some regular Borel
probability measure `μ` on `K` satisfies
`‖T g‖ ≤ q ^ (1 / q) π (∫ ‖g‖ dμ) ^ (1 / q) ‖g‖ ^ (1 - 1 / q)` for every `g`. -/
theorem exists_isProbabilityMeasure_mixed_bound_of_summing [Nonempty K] (T : C(K, 𝕜) →L[𝕜] E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {π : ℝ}
    (hT : ∀ (n : ℕ) (f : Fin n → C(K, 𝕜)),
      ‖WithLp.toLp q (fun i ↦ T (f i))‖ ≤ π * weakLpNorm (𝕜 := 𝕜) 1 f) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ g : C(K, 𝕜),
      ‖T g‖ ≤ q.toReal ^ (1 / q.toReal) * π * (∫ t, ‖g t‖ ∂μ) ^ (1 / q.toReal) *
        ‖g‖ ^ (1 - 1 / q.toReal) := by
  set r := q.toReal
  have hr : 1 ≤ r := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).2 (Fact.out : 1 ≤ q)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  -- The family consisting of the constant function `1` forces `0 ≤ π`.
  have hπ : 0 ≤ π := by
    obtain ⟨x⟩ := ‹Nonempty K›
    let one : Fin 1 → C(K, 𝕜) := fun _ ↦ 1
    have hW : 0 < weakLpNorm (𝕜 := 𝕜) 1 one := zero_lt_one.trans_le (by
      simpa [one, PiLp.norm_eq_of_L1] using ContinuousMap.norm_toLp_apply_le_weakLpNorm 1 one x)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hT 1 one)) hW
  have hπs (s : ℝ) (hs : s ∈ powerSums T r) : s ≤ π ^ r := le_rpow_of_mem_powerSums hq hπ hT hs
  have hAπ : sSup (powerSums T r) ≤ π ^ r := csSup_le (powerSums_nonempty T r) hπs
  obtain ⟨μ, hμ, hμr, hμT⟩ := exists_isProbabilityMeasure_rpow_le hr ⟨π ^ r, hπs⟩
  refine ⟨μ, hμ, hμr, fun g ↦ ?_⟩
  have hX : 0 ≤ ∫ t, ‖g t‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  -- The homogeneous form `‖T g‖ ^ r ≤ r π ^ r X ‖g‖ ^ (r - 1)`, by rescaling to the unit ball.
  have hhom : ‖T g‖ ^ r ≤ r * π ^ r * (∫ t, ‖g t‖ ∂μ) * ‖g‖ ^ (r - 1) := by
    rcases (norm_nonneg g).eq_or_lt with h0 | hpos
    · rw [norm_eq_zero.1 h0.symm, map_zero, norm_zero, Real.zero_rpow hr0.ne']
      positivity
    set c : 𝕜 := ((‖g‖⁻¹ : ℝ) : 𝕜)
    have hc : ‖c‖ = ‖g‖⁻¹ := by simp [c]
    have h1 := hμT (c • g) (by rw [norm_smul, hc, inv_mul_cancel₀ hpos.ne'])
    simp only [map_smul, norm_smul, hc, smul_apply, integral_const_mul,
      Real.mul_rpow (inv_nonneg.2 hpos.le) (norm_nonneg _), Real.inv_rpow hpos.le] at h1
    have h2 : ‖T g‖ ^ r ≤ r * sSup (powerSums T r) * (∫ t, ‖g t‖ ∂μ) * ‖g‖ ^ (r - 1) := by
      rw [Real.rpow_sub_one hpos.ne']
      rw [inv_mul_le_iff₀ (by positivity)] at h1
      calc _ ≤ _ := h1
        _ = _ := by field_simp
    exact h2.trans (by gcongr)
  calc
    ‖T g‖ = (‖T g‖ ^ r) ^ (1 / r) := by rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hr0.ne']
    _ ≤ (r * π ^ r * (∫ t, ‖g t‖ ∂μ) * ‖g‖ ^ (r - 1)) ^ (1 / r) :=
      Real.rpow_le_rpow (by positivity) hhom (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hX,
        Real.mul_rpow hr0.le (by positivity), ← Real.rpow_mul hπ, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hr0.ne', Real.rpow_one, show (r - 1) * (1 / r) = 1 - 1 / r by
          field_simp]

/-- **Pisier's domination theorem, tail form.** Let `K` be a nonempty compact Hausdorff space and
`1 ≤ q < ∞`. If `T : C(K, 𝕜) →L[𝕜] E` is `(q, 1)`-summing with constant `π`, then some regular
Borel probability measure `μ` on `K` satisfies
`‖T f‖ ≤ q ^ (1 / q) π ∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt` for every `f`. -/
theorem exists_isProbabilityMeasure_setLIntegral_bound_of_summing [Nonempty K]
    (T : C(K, 𝕜) →L[𝕜] E) {q : ℝ} (hq : 1 ≤ q) {π : ℝ}
    (hT : ∀ (n : ℕ) (f : Fin n → C(K, 𝕜)),
      ‖WithLp.toLp (.ofReal q) (fun i ↦ T (f i))‖ ≤ π * weakLpNorm (𝕜 := 𝕜) 1 f) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : C(K, 𝕜),
      ‖T f‖ₑ ≤ ENNReal.ofReal (q ^ (1 / q)) * ENNReal.ofReal π *
        ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hexp : 0 ≤ 1 - 1 / q := sub_nonneg.2 (div_le_one_of_le₀ hq hq0.le)
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  obtain ⟨μ, hμ, hreg, hmix⟩ :=
    T.exists_isProbabilityMeasure_mixed_bound_of_summing ENNReal.ofReal_ne_top hT
  rw [ENNReal.toReal_ofReal hq0.le] at hmix
  refine ⟨μ, hμ, hreg, T.eNorm_apply_le_mul_setLIntegral_of_forall_le μ hq fun g ↦ ?_⟩
  have hint : Integrable g μ := (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (.of_forall g.norm_coe_le_norm)
  have h := ENNReal.ofReal_le_ofReal (hmix g)
  rwa [ofReal_norm, ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul' (by positivity),
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hexp,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun t ↦ norm_nonneg (g t)) (by positivity),
    ofReal_norm, ofReal_integral_norm_eq_lintegral_eNorm hint] at h

end Measure

end ContinuousLinearMap
