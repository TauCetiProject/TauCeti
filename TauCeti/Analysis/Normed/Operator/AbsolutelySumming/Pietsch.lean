/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Analysis.Normed.Module.WeakDual.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.Normed.Module.WeakDual.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Pietsch domination

Let `1 ≤ p < ∞` and let `B` be the closed unit ball of the dual of `E`, carrying the weak-star
topology, in which it is compact (Banach–Alaoglu). The **Pietsch domination theorem** says that,
for every real `C`, an operator `T : E →L[𝕜] F` satisfies `πₚ(T) ≤ max C 0` exactly when there is
a regular Borel probability measure `ν` on `B` with
`‖T x‖ ≤ C (∫ |f x|ᵖ dν(f))^(1/p)` for all `x : E`.

For `C ≥ 0` the dominated estimate gives the bound on `πₚ(T)` by integrating the pointwise
inequality `∑ᵢ |f (xᵢ)|ᵖ ≤ (weak p-norm of x)ᵖ` against `ν`. Conversely, the functions
`f ↦ ∑ᵢ (‖T xᵢ‖ᵖ - Cᵖ |f (xᵢ)|ᵖ)` then form a convex cone in `C(B, ℝ)` that the summing inequality
keeps disjoint from the open cone of functions bounded below by a positive constant. A
Hahn–Banach separation of these two cones produces a positive linear functional on `C(B, ℝ)`,
and the Riesz–Markov–Kakutani theorem represents it, after normalization, by the measure `ν`.

The measurable structure on `B` is the subtype structure of a Borel structure on the weak dual,
so `ν` is a Borel measure for the weak-star topology.

Integrating the dominated estimate against the law of a random vector `X` in `E` and exchanging
the order of integration extends the summing inequality from finite families to distributions,
for `C ≥ 0`:
`∫ ‖T X‖ᵖ ≤ Cᵖ sup_{‖f‖ ≤ 1} ∫ |f X|ᵖ`.

## Main results

* `ContinuousLinearMap.summingENorm_le_ofReal_of_norm_le_integral`: a dominating probability
  measure bounds the `p`-summing gauge.
* `ContinuousLinearMap.exists_isProbabilityMeasure_of_summingENorm_le_ofReal`: an operator with
  `πₚ(T) ≤ max C 0` has a regular dominating probability measure with constant `C`.
* `ContinuousLinearMap.exists_isProbabilityMeasure_of_summingENorm_ne_top`: an absolutely
  `p`-summing operator is dominated with the constant `πₚ(T)`.
* `ContinuousLinearMap.summingENorm_le_ofReal_iff_exists_isProbabilityMeasure`: the Pietsch
  domination theorem.
* `ContinuousLinearMap.integral_norm_apply_rpow_le_of_summingENorm_le`: the integrated form
  `∫ ‖U X‖ᵖ ≤ πₚ(U)ᵖ sup_{‖f‖ ≤ 1} ∫ |f X|ᵖ` of the summing inequality for a random vector `X`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Theorem 8.2.8.
* J. Diestel, H. Jarchow and A. Tonge, *Absolutely Summing Operators*, Theorem 2.12.
-/

public section

noncomputable section

open Metric MeasureTheory TauCeti
open scoped ENNReal

namespace ContinuousLinearMap

section NormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 E) in
/-- The closed unit ball of the dual, as a set in the weak-star dual. -/
private abbrev dualBall : Set (WeakDual 𝕜 E) :=
  WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1

private theorem norm_le_one_of_mem_dualBall (f : dualBall 𝕜 E) :
    ‖WeakDual.toStrongDual (f : WeakDual 𝕜 E)‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp f.property

/-- **Pietsch domination**, the easy direction: if `‖T x‖ ≤ C (∫ |f x|ᵖ dν(f))^(1/p)` for a
probability measure `ν` on the dual unit ball, then `πₚ(T) ≤ max C 0`. -/
theorem summingENorm_le_ofReal_of_norm_le_integral [MeasurableSpace (WeakDual 𝕜 E)]
    [OpensMeasurableSpace (WeakDual 𝕜 E)]
    (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ}
    (ν : Measure (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1))
    [IsProbabilityMeasure ν]
    (hT : ∀ x : E,
      ‖T x‖ ≤ C * (∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν) ^ (1 / p.toReal)) :
    T.summingENorm p ≤ ENNReal.ofReal C := by
  -- For `C < 0` the hypothesis also holds with `0` in place of `C`.
  wlog hC : 0 ≤ C generalizing C
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hC).le, ← ENNReal.ofReal_zero]
    refine this (fun x ↦ (hT x).trans ?_) le_rfl
    gcongr
    exact (not_le.1 hC).le
  have hq : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
  have hint := ν.integrable_norm_apply_rpow p
  rw [summingENorm_le_ofReal_iff hC]
  intro n x
  set W := weakLpNorm (𝕜 := 𝕜) p x
  have hW : 0 ≤ W := apply_nonneg _ _
  have hsum : ∑ i, ‖T (x i)‖ ^ p.toReal ≤ (C * W) ^ p.toReal :=
    calc
      ∑ i, ‖T (x i)‖ ^ p.toReal ≤
          ∑ i, C ^ p.toReal * ∫ f, ‖(f : WeakDual 𝕜 E) (x i)‖ ^ p.toReal ∂ν := by
        gcongr with i
        exact (Real.le_mul_rpow_one_div_iff (norm_nonneg _) hC
          (integral_nonneg fun _ ↦ by positivity) hq).1 (hT _)
      _ = C ^ p.toReal * ∫ f, ∑ i, ‖(f : WeakDual 𝕜 E) (x i)‖ ^ p.toReal ∂ν := by
        rw [integral_finsetSum _ fun i _ ↦ hint (x i), Finset.mul_sum]
      _ ≤ C ^ p.toReal * ∫ _, W ^ p.toReal ∂ν :=
        mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun i _ ↦ hint (x i))
          (integrable_const _) fun f ↦ (sum_norm_eval_rpow_le_weakLpNorm p hp x _).trans <|
            Real.rpow_le_rpow (mul_nonneg hW (norm_nonneg _))
              (mul_le_of_le_one_right hW (norm_le_one_of_mem_dualBall f)) hq.le)
          (by positivity)
      _ = (C * W) ^ p.toReal := by simp [Real.mul_rpow hC hW]
  rw [PiLp.norm_eq_sum hq, one_div, Real.rpow_inv_le_iff_of_pos
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) hq]
  simpa using hsum

end NormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The summing inequality rules out a nonnegative combination of the functions
`f ↦ ‖T x‖ ^ p - C ^ p * ‖f x‖ ^ p` that is bounded below on the dual ball by some `δ > 0`. -/
private theorem exists_sum_lt_of_summingENorm_le (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ}
    (hC : 0 ≤ C) (hT : T.summingENorm p ≤ ENNReal.ofReal C) (w : E →₀ ℝ) (hw : ∀ x, 0 ≤ w x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : dualBall 𝕜 E, ∑ x ∈ w.support,
      w x * (‖T x‖ ^ p.toReal - C ^ p.toReal * ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal) < δ := by
  have hq : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
  by_contra! hge
  set s := w.support
  -- Rescale the points so that `p`-th powers of norms pick up the weights.
  let y : s → E := fun x ↦ ((w x ^ p.toReal⁻¹ : ℝ) : 𝕜) • (x : E)
  set A := ∑ x ∈ s, w x * ‖T x‖ ^ p.toReal
  have hA : ‖WithLp.toLp p (fun i ↦ T (y i))‖ = A ^ (1 / p.toReal) := by
    rw [PiLp.norm_eq_sum hq]
    have hy (x : s) : ‖T (y x)‖ ^ p.toReal = w x * ‖T x‖ ^ p.toReal :=
      by rw [map_smul, norm_ofReal_rpow_inv_smul_rpow (hw x) hq.ne']
    rw [Finset.sum_congr rfl fun x _ ↦ hy x,
      Finset.sum_coe_sort s fun x ↦ w x * ‖T x‖ ^ p.toReal]
  have hge' (f : dualBall 𝕜 E) :
      C ^ p.toReal * ∑ x ∈ s, w x * ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ≤ A - δ := by
    have := hge f
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at this ⊢
    simp only [mul_left_comm (C ^ p.toReal)]
    linarith
  have hAδ : 0 ≤ A - δ := by
    refine le_trans ?_ (hge' ⟨0, by simp⟩)
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (by positivity))
  -- The weak norm of `C • y` is at most `(A - δ) ^ (1 / p)`.
  have hweak : weakLpNorm (𝕜 := 𝕜) p ((C : 𝕜) • y) ≤ (A - δ) ^ (1 / p.toReal) := by
    rw [weakLpNorm_le_iff_unitBall]
    intro g hg
    have hmem : StrongDual.toWeakDual g ∈ dualBall 𝕜 E := by simpa using hg
    have h := hge' ⟨_, hmem⟩
    rw [PiLp.norm_eq_sum hq]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
    calc
      _ = ∑ x : s, C ^ p.toReal * (w x * ‖g x‖ ^ p.toReal) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Pi.smul_apply, map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg hC]
        rw [Real.mul_rpow hC (norm_nonneg _), map_smul,
          norm_ofReal_rpow_inv_smul_rpow (hw x) hq.ne']
      _ = C ^ p.toReal * ∑ x ∈ s, w x * ‖g x‖ ^ p.toReal := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort s fun x ↦ w x * ‖g x‖ ^ p.toReal]
      _ ≤ A - δ := h
  have hne : T.summingENorm p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
  have hsum : A ^ (1 / p.toReal) ≤ (A - δ) ^ (1 / p.toReal) :=
    calc
      A ^ (1 / p.toReal) ≤ (T.summingENorm p).toReal * weakLpNorm (𝕜 := 𝕜) p y :=
        hA ▸ norm_toLp_le_toReal_summingENorm_mul hne y
      _ ≤ C * weakLpNorm (𝕜 := 𝕜) p y :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hC hT) (apply_nonneg _ _)
      _ = weakLpNorm (𝕜 := 𝕜) p ((C : 𝕜) • y) := by
        rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hC]
      _ ≤ (A - δ) ^ (1 / p.toReal) := hweak
  rw [Real.rpow_le_rpow_iff (hAδ.trans (by linarith)) hAδ (by positivity)] at hsum
  linarith

/-- A Hahn–Banach separation in `C(B, ℝ)` gives a continuous linear functional `L` on the
continuous functions on the dual ball that is negative on the constant `1`, nonpositive on
nonnegative functions, and satisfies `‖T x‖ ^ p * L 1 ≥ C ^ p * L (f ↦ ‖f x‖ ^ p)`. -/
private theorem exists_separating_functional (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ} (hC : 0 ≤ C)
    (hT : T.summingENorm p ≤ ENNReal.ofReal C) :
    ∃ L : StrongDual ℝ C(dualBall 𝕜 E, ℝ), L 1 < 0 ∧ (∀ h, 0 ≤ h → L h ≤ 0) ∧
      ∀ x : E, C ^ p.toReal * L (WeakDual.evalRpow 1 p x) ≤ ‖T x‖ ^ p.toReal * L 1 := by
  let g : E → C(dualBall 𝕜 E, ℝ) := fun x ↦
    ‖T x‖ ^ p.toReal • 1 - C ^ p.toReal • WeakDual.evalRpow 1 p x
  let Φ : (E →₀ ℝ) →ₗ[ℝ] C(dualBall 𝕜 E, ℝ) := Finsupp.linearCombination ℝ g
  have hΦ (w : E →₀ ℝ) (f : dualBall 𝕜 E) : Φ w f = ∑ x ∈ w.support,
      w x * (‖T x‖ ^ p.toReal - C ^ p.toReal * ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal) := by
    simp only [Φ, g, Finsupp.linearCombination_apply, Finsupp.sum, FunLike.coe_sum,
      FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_one, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one, WeakDual.evalRpow_apply]
  -- The convex cone of nonnegative combinations of the `g x`.
  let Q : Set C(dualBall 𝕜 E, ℝ) := Φ '' Set.Ici 0
  -- `Q` misses the open convex cone of functions bounded below by a positive constant.
  have hdisj : Disjoint {h : C(dualBall 𝕜 E, ℝ) | ∃ δ > 0, ∀ f, δ ≤ h f} Q := by
    rw [Set.disjoint_left]
    rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
    obtain ⟨f, hf⟩ := exists_sum_lt_of_summingENorm_le hp hC hT w (Finsupp.le_def.1 hw) hδ
    exact (hhδ f).not_gt (hΦ w f ▸ hf)
  obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
    ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) hdisj
  have hu : u ≤ 0 := (hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L)
  refine ⟨L, (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le hu,
    fun h hh ↦ L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh, fun x ↦ ?_⟩
  -- `L` is bounded below on the cone `Q`, so it is nonnegative on each generator `g x`.
  have hgx := LinearMap.apply_nonneg_of_forall_le (L.toLinearMap ∘ₗ Φ)
    (fun w hw ↦ hLQ _ ⟨w, hw, rfl⟩) (w := Finsupp.single x 1)
    (Finsupp.single_nonneg.2 zero_le_one)
  simpa only [Φ, g, LinearMap.coe_comp, coe_coe, Function.comp_apply,
    Finsupp.linearCombination_single, one_smul, map_sub, map_smul, smul_eq_mul,
    sub_nonneg] using hgx

/-- **Pietsch domination**, the main direction: if `πₚ(T) ≤ max C 0` with `1 ≤ p < ∞`, there is a
regular Borel probability measure `ν` on the weak-star compact dual unit ball such that
`‖T x‖ ≤ C (∫ |f x|ᵖ dν(f))^(1/p)` for all `x`. For `C < 0` the hypothesis says that `πₚ(T) = 0`,
so `‖T‖ = 0`, and the Dirac mass at the zero functional is such a measure. -/
theorem exists_isProbabilityMeasure_of_summingENorm_le_ofReal [MeasurableSpace (WeakDual 𝕜 E)]
    [BorelSpace (WeakDual 𝕜 E)]
    (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ}
    (hT : T.summingENorm p ≤ ENNReal.ofReal C) :
    ∃ ν : Measure (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1),
      IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ x : E,
        ‖T x‖ ≤ C * (∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
  have hq : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
  rcases lt_or_ge C 0 with hC | hC
  · rw [ENNReal.ofReal_of_nonpos hC.le, nonpos_iff_eq_zero] at hT
    have hT0 : ‖T‖ = 0 := by
      have h := T.enorm_le_summingENorm (p := p)
      rw [hT, nonpos_iff_eq_zero, ← ofReal_norm, ENNReal.ofReal_eq_zero] at h
      exact le_antisymm h (norm_nonneg _)
    let z : dualBall 𝕜 E := ⟨(0 : WeakDual 𝕜 E), by simp⟩
    refine ⟨Measure.dirac z, inferInstance, inferInstance, fun x ↦ ?_⟩
    have hd : ∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂(Measure.dirac z) = 0 := by
      have hm : StronglyMeasurable fun f : dualBall 𝕜 E ↦ ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal := by
        have h := (WeakDual.evalRpow (𝕜 := 𝕜) 1 p x).continuous.stronglyMeasurable
        simpa only [funext (WeakDual.evalRpow_apply (𝕜 := 𝕜) 1 p x)] using h
      -- The value of the zero functional at `x` is `0` by definition.
      rw [integral_dirac' _ _ hm, show (z : WeakDual 𝕜 E) x = 0 from rfl, norm_zero,
        Real.zero_rpow hq.ne']
    rw [hd, Real.zero_rpow (by positivity), mul_zero]
    simpa [hT0] using T.le_opNorm x
  obtain ⟨L, hL1, hLpos, hLx⟩ := exists_separating_functional hp hC hT
  -- `-L` is a positive functional, and `(-L) h / (-L) 1 = L h / L 1`.
  obtain ⟨ν, hν, hreg, hνL⟩ := (-L.toLinearMap).exists_isProbabilityMeasure_integral_eq_div
    (neg_pos.2 hL1) fun h hh ↦ neg_nonneg.2 (hLpos h hh)
  refine ⟨ν, hν, hreg, fun x ↦ ?_⟩
  have hI : ∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν = L (WeakDual.evalRpow 1 p x) / L 1 := by
    simpa [neg_div_neg_eq] using hνL (WeakDual.evalRpow 1 p x)
  rw [Real.le_mul_rpow_one_div_iff (norm_nonneg _) hC (integral_nonneg fun _ ↦ by positivity) hq,
    hI, mul_div_assoc', le_div_iff_of_neg hL1]
  exact hLx x

/-- An absolutely `p`-summing operator, `1 ≤ p < ∞`, is dominated by a regular Borel probability
measure on the dual unit ball with the constant `πₚ(T)`. -/
theorem exists_isProbabilityMeasure_of_summingENorm_ne_top [MeasurableSpace (WeakDual 𝕜 E)]
    [BorelSpace (WeakDual 𝕜 E)] (hp : p ≠ ∞) {T : E →L[𝕜] F} (hT : T.summingENorm p ≠ ∞) :
    ∃ ν : Measure (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1),
      IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ x : E, ‖T x‖ ≤
        (T.summingENorm p).toReal * (∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
  exists_isProbabilityMeasure_of_summingENorm_le_ofReal hp
    (ENNReal.ofReal_toReal hT).ge

/-- **Pietsch domination theorem.** For `1 ≤ p < ∞` and any real `C`, an operator satisfies
`πₚ(T) ≤ max C 0` if and only if there is a regular Borel probability measure `ν` on the weak-star
compact dual unit ball with `‖T x‖ ≤ C (∫ |f x|ᵖ dν(f))^(1/p)` for all `x`. -/
theorem summingENorm_le_ofReal_iff_exists_isProbabilityMeasure
    [MeasurableSpace (WeakDual 𝕜 E)] [BorelSpace (WeakDual 𝕜 E)]
    (hp : p ≠ ∞) {T : E →L[𝕜] F} {C : ℝ} :
    T.summingENorm p ≤ ENNReal.ofReal C ↔
      ∃ ν : Measure (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) 1),
        IsProbabilityMeasure ν ∧ ν.Regular ∧ ∀ x : E,
          ‖T x‖ ≤ C * (∫ f, ‖(f : WeakDual 𝕜 E) x‖ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
  ⟨exists_isProbabilityMeasure_of_summingENorm_le_ofReal hp,
    fun ⟨ν, _, _, hν⟩ ↦ summingENorm_le_ofReal_of_norm_le_integral hp ν hν⟩

end RCLike

section Integral

variable {𝕜 E F Ω : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

/-- Evaluating the functionals of the dual ball along a strongly measurable map is jointly
measurable: on the separable range of the map, evaluation is continuous in the point and
measurable in the functional. -/
private theorem measurable_apply_dualBall [MeasurableSpace (WeakDual 𝕜 E)]
    [OpensMeasurableSpace (WeakDual 𝕜 E)] {X : Ω → E} (hX : StronglyMeasurable X) :
    Measurable fun q : Ω × dualBall 𝕜 E ↦ (q.2 : WeakDual 𝕜 E) (X q.1) := by
  borelize E
  let S := Set.range X
  have : SecondCountableTopology S := hX.isSeparable_range.secondCountableTopology
  have hev : Measurable fun q : S × dualBall 𝕜 E ↦ (q.2 : WeakDual 𝕜 E) (q.1 : E) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (x : S) (f : dualBall 𝕜 E) ↦ (f : WeakDual 𝕜 E) (x : E))
      (fun f ↦ (WeakDual.toStrongDual (f : WeakDual 𝕜 E)).continuous.comp continuous_subtypeVal)
      (fun x ↦ (WeakDual.continuous_eval continuous_subtypeVal (x : E)).measurable)
  exact hev.comp ((hX.measurable.subtype_mk (h := Set.mem_range_self)).prodMap measurable_id)

/-- **Pietsch domination, integrated form.** If `πₚ(U) ≤ C` with `0 ≤ C` and `1 ≤ p < ∞`, then for
every `p`-integrable random vector `X` in `E` whose scalar observables satisfy `∫ |f (X ω)|ᵖ dμ ≤ M`
for all functionals `‖f‖ ≤ 1`, one has `∫ ‖U (X ω)‖ᵖ dμ ≤ Cᵖ M`. This extends the defining
inequality of `πₚ` from finite families to arbitrary distributions. -/
theorem integral_norm_apply_rpow_le_of_summingENorm_le (hp : p ≠ ∞) {U : E →L[𝕜] F} {C : ℝ}
    (hC : 0 ≤ C) (hU : U.summingENorm p ≤ ENNReal.ofReal C) {X : Ω → E} (hX : MemLp X p μ)
    {M : ℝ} (hM : ∀ f : StrongDual 𝕜 E, ‖f‖ ≤ 1 → ∫ ω, ‖f (X ω)‖ ^ p.toReal ∂μ ≤ M) :
    ∫ ω, ‖U (X ω)‖ ^ p.toReal ∂μ ≤ C ^ p.toReal * M := by
  borelize (WeakDual 𝕜 E)
  have hq : 0 < p.toReal := (ENNReal.toReal_pos_iff_ne_top p).2 hp
  obtain ⟨ν, _, -, hUν⟩ := exists_isProbabilityMeasure_of_summingENorm_le_ofReal hp hU
  -- Work with a strongly measurable representative of `X`.
  set X' := hX.aestronglyMeasurable.mk X
  have hXX' : X =ᵐ[μ] X' := hX.aestronglyMeasurable.ae_eq_mk
  have hX'int : Integrable (fun ω ↦ ‖X' ω‖ ^ p.toReal) μ :=
    (hX.ae_eq hXX').integrable_norm_rpow
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  -- The integrand `(ω, f) ↦ ‖f (X' ω)‖ ^ p` is jointly measurable and dominated by `‖X' ω‖ ^ p`.
  let G : Ω → dualBall 𝕜 E → ℝ := fun ω f ↦ ‖(f : WeakDual 𝕜 E) (X' ω)‖ ^ p.toReal
  have hGm : Measurable (Function.uncurry G) :=
    (measurable_apply_dualBall hX.aestronglyMeasurable.stronglyMeasurable_mk).norm.pow_const _
  have hGle (ω : Ω) (f : dualBall 𝕜 E) : G ω f ≤ ‖X' ω‖ ^ p.toReal :=
    Real.rpow_le_rpow (norm_nonneg _)
      ((WeakDual.toStrongDual (f : WeakDual 𝕜 E)).le_of_opNorm_le
        (mem_closedBall_zero_iff.1 f.property) _ |>.trans_eq (one_mul _)) hq.le
  have hGint : Integrable (Function.uncurry G) (μ.prod ν) := by
    refine Integrable.mono' (hX'int.comp_fst ν) hGm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).trans_le (hGle q.1 q.2)
  calc ∫ ω, ‖U (X ω)‖ ^ p.toReal ∂μ
      = ∫ ω, ‖U (X' ω)‖ ^ p.toReal ∂μ :=
        integral_congr_ae (hXX'.mono fun ω h ↦ by simp only [h])
    _ ≤ ∫ ω, C ^ p.toReal * ∫ f, G ω f ∂ν ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          (hGint.integral_prod_left.const_mul _) (ae_of_all _ fun ω ↦ ?_)
        exact (Real.le_mul_rpow_one_div_iff (norm_nonneg _) hC
          (integral_nonneg fun _ ↦ by positivity) hq).1 (hUν _)
    _ = C ^ p.toReal * ∫ f, ∫ ω, G ω f ∂μ ∂ν := by
        rw [integral_const_mul, integral_integral_swap hGint]
    _ ≤ C ^ p.toReal * ∫ _f, M ∂ν := by
        refine mul_le_mul_of_nonneg_left (integral_mono hGint.integral_prod_right
          (integrable_const M) fun f ↦ ?_) (by positivity)
        calc ∫ ω, G ω f ∂μ
            = ∫ ω, ‖WeakDual.toStrongDual (f : WeakDual 𝕜 E) (X ω)‖ ^ p.toReal ∂μ :=
              integral_congr_ae (hXX'.mono fun ω h ↦ by
                simp only [G, h, WeakDual.toStrongDual_apply])
          _ ≤ M := hM _ (mem_closedBall_zero_iff.1 f.property)
    _ = C ^ p.toReal * M := by simp

end Integral

end ContinuousLinearMap
