/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Euclidean

/-!
# Examples: the hypotheses of the extrinsic characterization of Sobolev maps

A continuous map `f : M → N` is in `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`) exactly when
`ι ∘ f` is a Sobolev function, for a split immersion `ι` of `N` into a Banach space. These examples
concern the two hypotheses, that `ι` is a split immersion and that `f` is continuous.

* For Banach spaces `B` and `C`, the inclusion `v ↦ (v, 0)` of `B` into `B × C` has the continuous
  linear left inverse `Prod.fst`, so it is a split immersion
  (`TauCeti.SobolevImmersionCheck.isImmersion_inl`), and it gives the same Sobolev class
  (`TauCeti.SobolevImmersionCheck.isSobolevMap_inl_comp_iff`).
* The map `(x_j) ↦ (x_j / (j + 1))`, `j ≥ 0`, of `ℓ²` is linear, continuous and injective, but it
  has no continuous linear left inverse and is not a split immersion at any point
  (`TauCeti.SobolevImmersionCheck.injective_reciprocal`,
  `TauCeti.SobolevImmersionCheck.not_hasLeftInverse_reciprocal`,
  `TauCeti.SobolevImmersionCheck.not_isImmersionAt_reciprocal`).
* The curve `ι t = (sin t, sin 2t)`, `0 < t < 2π`, is an injective immersion onto a figure eight,
  and `ι t → ι π` as `t → 0`. Let `f` on `(-1, 1)` be `π` for `t ≤ 0` and `t` for `t > 0`. Then
  `ι ∘ f` is in `W^{1,p}_loc` for every `p`, while `f` is not continuous, so it is not a Sobolev map
  (`TauCeti.SobolevImmersionCheck.isSobolevMap_figureEight_comp_jump`,
  `TauCeti.SobolevImmersionCheck.not_isSobolevMap_jump`).
-/

public section

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold lp

namespace TauCeti.SobolevImmersionCheck

variable {p : ℝ≥0∞}

/-! ### The inclusion of a factor -/

section Inclusion

variable {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C]

/-- The inclusion `v ↦ (v, 0)` of a factor is a split immersion. -/
theorem isImmersion_inl {n : ℕ∞ω} :
    Manifold.IsImmersion 𝓘(ℝ, B) 𝓘(ℝ, B × C) n (ContinuousLinearMap.inl ℝ B C) :=
  ContinuousLinearMap.HasLeftInverse.isImmersion ⟨ContinuousLinearMap.fst ℝ B C, fun _ ↦ rfl⟩

/-- Composing with the inclusion `v ↦ (v, 0)` of a factor does not change the Sobolev class. The
other factor must be complete, because weak derivatives take values in complete spaces. -/
theorem isSobolevMap_inl_comp_iff [CompleteSpace C] {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [FiniteDimensional ℝ E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {f : M → B} :
    IsSobolevMap I 𝓘(ℝ, B × C) p (fun x ↦ (f x, (0 : C))) ↔ IsSobolevMap I 𝓘(ℝ, B) p f := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact iff_of_true (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
      (isSobolevMap_iff.2 ⟨continuous_of_discreteTopology, isEmptyElim⟩)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : CompleteSpace (B × C) := (h.memW1pLoc x₀).completeSpace
    have : CompleteSpace B := .fst_of_prod (X := C)
    exact h.contMDiff_comp (contDiff_fst (n := 1)).contMDiff le_rfl
  · have : CompleteSpace B := (h.memW1pLoc x₀).completeSpace
    exact h.contMDiff_comp (g := ContinuousLinearMap.inl ℝ B C)
      (ContinuousLinearMap.contDiff (n := 1) _).contMDiff le_rfl

end Inclusion

/-! ### An injective linear map that is not a split immersion -/

section Reciprocal

/-- The bounded sequence `1 / (j + 1)`. -/
def reciprocalSeq : ℓ^∞(ℕ, ℝ) :=
  ⟨fun j ↦ 1 / ((j : ℝ) + 1), memℓp_infty ⟨1, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hj : (0 : ℝ) < j + 1 := by positivity
    rw [Real.norm_of_nonneg (by positivity), div_le_one hj]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩⟩

/-- The values of `reciprocalSeq`. -/
@[simp]
theorem reciprocalSeq_apply (j : ℕ) : reciprocalSeq j = 1 / ((j : ℝ) + 1) := (rfl)

/-- The continuous linear map `(x_j) ↦ (x_j / (j + 1))` of `ℓ²`. -/
def reciprocal : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  lp.diagonalCLM reciprocalSeq

/-- The coordinates of `reciprocal x`. -/
@[simp]
theorem reciprocal_apply (x : ℓ²(ℕ, ℝ)) (j : ℕ) : reciprocal x j = 1 / ((j : ℝ) + 1) * x j := by
  rw [reciprocal, lp.diagonalCLM_apply, reciprocalSeq_apply]

/-- The map `(x_j) ↦ (x_j / (j + 1))` is injective. -/
theorem injective_reciprocal : Injective reciprocal := fun x y h ↦ lp.ext <| funext fun j ↦ by
  have hj := congrArg (fun z : ℓ²(ℕ, ℝ) ↦ z j) h
  simp only [reciprocal_apply] at hj
  exact mul_left_cancel₀ (by positivity) hj

/-- The map `(x_j) ↦ (x_j / (j + 1))` has no continuous linear left inverse: such an inverse `L`
sends the `j`-th unit vector divided by `j + 1` to the `j`-th unit vector, so `j + 1 ≤ ‖L‖` for
every `j`. -/
theorem not_hasLeftInverse_reciprocal : ¬ reciprocal.HasLeftInverse := by
  rintro ⟨L, hL⟩
  obtain ⟨j, hj⟩ := exists_nat_gt ‖L‖
  have hpos : (0 : ℝ) < j + 1 := by positivity
  have h := L.le_opNorm (reciprocal (lp.single 2 j 1))
  rw [hL, reciprocal, lp.diagonalCLM_single, reciprocalSeq_apply, mul_one,
    lp.norm_single (by norm_num), lp.norm_single (by norm_num), norm_one,
    Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀ hpos] at h
  linarith

/-- The map `(x_j) ↦ (x_j / (j + 1))` is not a split immersion at any point. -/
theorem not_isImmersionAt_reciprocal (x : ℓ²(ℕ, ℝ)) :
    ¬ Manifold.IsImmersionAt 𝓘(ℝ, ℓ²(ℕ, ℝ)) 𝓘(ℝ, ℓ²(ℕ, ℝ)) 1 reciprocal x := fun h ↦ by
  rw [(reciprocal.contDiff (n := 1)).contDiffOn.isImmersionAt_iff_hasLeftInverse isOpen_univ
    (mem_univ x) le_rfl, reciprocal.fderiv] at h
  exact not_hasLeftInverse_reciprocal h

end Reciprocal

/-! ### A figure eight and a discontinuous map -/

section FigureEight

/-- The curve `t ↦ (sin t, sin 2t)` in the plane. -/
def eightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t, Real.sin (2 * t)]

/-- The curve `t ↦ (sin t, sin 2t)` is smooth. -/
theorem contDiff_eightCurve {n : ℕ∞ω} : ContDiff ℝ n eightCurve := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simpa [eightCurve] using Real.contDiff_sin
  · simpa [eightCurve, comp_def] using
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id (f := fun _ ↦ (2 : ℝ)))

/-- The interval `(0, 2π)`, the source of the figure eight. -/
def eightSource : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩

/-- The figure eight `t ↦ (sin t, sin 2t)`, `0 < t < 2π`. -/
def figureEight (t : eightSource) : EuclideanSpace ℝ (Fin 2) := eightCurve t

/-- The figure eight is injective. -/
theorem injective_figureEight : Injective figureEight := by
  rintro ⟨s, hs0, hs⟩ ⟨t, ht0, ht⟩ h
  have h0 : Real.sin s = Real.sin t := by
    simpa [figureEight, eightCurve] using congrArg (fun v ↦ v 0) h
  have h1 : Real.sin (2 * s) = Real.sin (2 * t) := by
    simpa [figureEight, eightCurve] using congrArg (fun v ↦ v 1) h
  refine Subtype.ext ?_
  rw [Real.sin_two_mul, Real.sin_two_mul, h0] at h1
  -- Where `sin t ≠ 0` the cosines agree too, so `s` and `t` differ by a multiple of `2π`.
  by_cases hz : Real.sin t = 0
  · -- The only zero of the sine in `(0, 2π)` is `π`.
    have key (r : ℝ) (hr0 : 0 < r) (hr : r < 2 * Real.pi) (hsin : Real.sin r = 0) :
        r = Real.pi := by
      have h' : Real.sin (r - Real.pi) = 0 := by rw [Real.sin_sub_pi, hsin, neg_zero]
      linarith [(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h']
    exact (key s hs0 hs (h0.trans hz)).trans (key t ht0 ht hz).symm
  · have hcos : Real.cos s = Real.cos t := mul_left_cancel₀ (mul_ne_zero two_ne_zero hz) h1
    have hone : Real.cos (s - t) = 1 := by
      rw [Real.cos_sub, h0, hcos, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hone]

/-- The figure eight is a split immersion. -/
theorem isImmersionAt_figureEight (t : eightSource) :
    Manifold.IsImmersionAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 figureEight t := by
  have h : Manifold.IsImmersionAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 eightCurve t := by
    rw [contDiff_eightCurve.contDiffOn.isImmersionAt_iff_injective_fderiv isOpen_univ
      (mem_univ _) le_rfl, injective_iff_map_eq_zero]
    intro v hv
    have hd := (contDiff_eightCurve (n := 1)).differentiable one_ne_zero (t : ℝ)
    have h0 : HasDerivAt (fun s ↦ eightCurve s 0) (Real.cos t) t := by
      simpa [eightCurve] using Real.hasDerivAt_sin (t : ℝ)
    have h1 : HasDerivAt (fun s ↦ eightCurve s 1) (Real.cos (2 * t) * 2) t := by
      simpa [eightCurve] using ((hasDerivAt_id (t : ℝ)).const_mul 2).sin
    have e0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp _
      hd.hasFDerivAt).unique h0.hasFDerivAt
    have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp _
      hd.hasFDerivAt).unique h1.hasFDerivAt
    have c0 : v * Real.cos t = 0 := by
      simpa [hv] using (DFunLike.congr_fun e0 v).symm
    have c1 : v * (Real.cos (2 * t) * 2) = 0 := by
      simpa [hv] using (DFunLike.congr_fun e1 v).symm
    -- `cos t` and `cos 2t = 2 cos² t - 1` do not vanish together.
    rw [Real.cos_two_mul] at c1
    linear_combination 2 * Real.cos t * c0 - c1 / 2
  exact isImmersionAt_comp_subtypeVal_iff.2 h

/-- The interval `(-1, 1)`. -/
def jumpSource : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- The map from `(-1, 1)` to `(0, 2π)` that is `π` for `t ≤ 0` and `t` for `t > 0`. -/
def jump (t : jumpSource) : eightSource :=
  if h : (t : ℝ) ≤ 0 then ⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩
  else ⟨t, not_le.1 h, by linarith [t.property.2, Real.two_le_pi]⟩

/-- The figure eight along `jump` is the curve `t ↦ (sin t, sin 2t)` along `max t 0`. -/
theorem figureEight_comp_jump :
    figureEight ∘ jump = (fun t : ℝ ↦ eightCurve (max t 0)) ∘ ((↑) : jumpSource → ℝ) := by
  funext t
  by_cases h : (t : ℝ) ≤ 0
  · simp [figureEight, jump, h, eightCurve]
  · simp [figureEight, jump, h, (not_le.1 h).le]

/-- The composite of `jump` with the figure eight is in `W^{1,p}_loc` for every `p`. -/
theorem isSobolevMap_figureEight_comp_jump :
    IsSobolevMap 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p (figureEight ∘ jump) := by
  have h : LocallyLipschitz fun t : ℝ ↦ eightCurve (max t 0) :=
    (contDiff_eightCurve (n := 1)).locallyLipschitz.comp
      (LipschitzWith.id.max_const 0).locallyLipschitz
  rw [figureEight_comp_jump, isSobolevMap_iff_memW1pLocM, memW1pLocM_opens_iff]
  exact ⟨h.continuous.comp continuous_subtypeVal, h.locallyLipschitzOn.memW1pLoc⟩

/-- The map `jump` is not continuous. -/
theorem not_continuous_jump : ¬ Continuous jump := fun h ↦ by
  -- The points `t` with `jump t > 1` form an open set containing `0`, but no `t` in `(0, 1)`.
  have hopen : IsOpen {t : jumpSource | 1 < (jump t : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtypeVal.comp h)
  have h0 : (⟨0, by norm_num, by norm_num⟩ : jumpSource) ∈ {t : jumpSource | 1 < (jump t : ℝ)} := by
    simpa [jump] using by linarith [Real.two_le_pi]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ h0
  have hδ : 0 < min (ε / 2) (1 / 2) := by positivity
  have hδ1 : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hmem : (⟨min (ε / 2) (1 / 2), by linarith, hδ1⟩ : jumpSource) ∈
      {t : jumpSource | 1 < (jump t : ℝ)} := hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rw [mem_ofPred_eq, jump, dite_eq_right hδ.not_ge] at hmem
  exact absurd hmem hδ1.not_gt

/-- The map `jump` is not a Sobolev map, for any exponent. -/
theorem not_isSobolevMap_jump : ¬ IsSobolevMap 𝓘(ℝ) 𝓘(ℝ) p jump :=
  fun h ↦ not_continuous_jump h.continuous

end FigureEight

end TauCeti.SobolevImmersionCheck
