/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal
public import TauCeti.Geometry.Manifold.Sobolev.Map
public import TauCeti.Geometry.Symplectic.Lagrangian.FigureEight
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
* The map `j : (x_n) ↦ (x_n / (n + 1))`, `n ≥ 0`, of `ℓ²` (`TauCeti.Examples.HarmonicDiagonal.j`) is
  linear, continuous and injective (`TauCeti.Examples.HarmonicDiagonal.injective_j`), but it has no
  continuous linear left inverse (`TauCeti.Examples.HarmonicDiagonal.not_hasLeftInverse_j`), so it
  is not a split immersion at any point
  (`TauCeti.SobolevImmersionCheck.not_isImmersionAt_harmonicDiagonal`).
* The curve `ι t = (sin t, sin t cos t)`, `0 < t < 2π`, is the figure eight `TauCeti.figureEight`
  without the parameter `0` of its double point. It is an injective immersion
  (`TauCeti.SobolevImmersionCheck.injective_slitFigureEight`,
  `TauCeti.SobolevImmersionCheck.isImmersion_slitFigureEight`), and `ι t → ι π` as `t → 0`. Let `f`
  on `(-1, 1)` be `π` for `t ≤ 0` and `t` for `t > 0`. Then `ι ∘ f` is in `W^{1,p}_loc` for every
  `p`, while `f` is not continuous, so it is not a Sobolev map
  (`TauCeti.SobolevImmersionCheck.isSobolevMap_slitFigureEight_comp_jump`,
  `TauCeti.SobolevImmersionCheck.not_isSobolevMap_jump`).
-/

public section

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold lp

namespace TauCeti.SobolevImmersionCheck

open TauCeti.Examples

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

/-- The map `(x_n) ↦ (x_n / (n + 1))` of `ℓ²` is not a split immersion at any point, since it is
linear and has no continuous linear left inverse. -/
theorem not_isImmersionAt_harmonicDiagonal (x : ℓ²(ℕ, ℝ)) :
    ¬ Manifold.IsImmersionAt 𝓘(ℝ, ℓ²(ℕ, ℝ)) 𝓘(ℝ, ℓ²(ℕ, ℝ)) 1 (HarmonicDiagonal.j ℝ) x := fun h ↦ by
  rw [((HarmonicDiagonal.j ℝ).contDiff (n := 1)).contDiffOn.isImmersionAt_iff_hasLeftInverse
    isOpen_univ (mem_univ x) le_rfl, (HarmonicDiagonal.j ℝ).fderiv] at h
  exact HarmonicDiagonal.not_hasLeftInverse_j h

/-! ### A figure eight and a discontinuous map -/

section FigureEight

/-- The period `2π` of the figure eight is positive. -/
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The interval `(0, 2π)`, the source of the figure eight without the parameter `0`. -/
def eightSource : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩

/-- The figure eight `t ↦ (sin t, sin t cos t)` on `0 < t < 2π`: the closed curve
`TauCeti.figureEight` without the parameter `0`, one of the two parameters of its double point. -/
def slitFigureEight (t : eightSource) : ℝ × ℝ := figureEight ((t : ℝ) : AddCircle (2 * Real.pi))

/-- The figure eight on `(0, 2π)` is injective: the double point of the closed curve has the
parameters `0` and `π`, and only `π` is in `(0, 2π)`. -/
theorem injective_slitFigureEight : Injective slitFigureEight := by
  have hinj {s t : ℝ} (hs : s ∈ Ioo 0 (2 * Real.pi)) (ht : t ∈ Ico 0 (2 * Real.pi))
      (h : (s : AddCircle (2 * Real.pi)) = t) : s = t :=
    AddCircle.injOn_coe_Ico (2 * Real.pi) 0 (by simpa using Ioo_subset_Ico_self hs)
      (by simpa using ht) h
  -- A parameter in `(0, 2π)` of the double point is `π`.
  have hpi {s : ℝ} (hs : s ∈ Ioo 0 (2 * Real.pi)) (h : (s : AddCircle (2 * Real.pi)) ∈
      ({0, ((Real.pi : ℝ) : AddCircle (2 * Real.pi))} : Set _)) : s = Real.pi := by
    rcases h with h | h
    · exact absurd (hinj hs ⟨le_rfl, Real.two_pi_pos⟩ h) hs.1.ne'
    · exact hinj hs ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ h
  rintro ⟨s, hs⟩ ⟨t, ht⟩ h
  refine Subtype.ext ?_
  rcases figureEight_eq_figureEight_iff.1 h with h | ⟨h₁, h₂⟩
  · exact hinj hs (Ioo_subset_Ico_self ht) h
  · exact (hpi hs h₁).trans (hpi ht h₂).symm

/-- The figure eight on `(0, 2π)` is a split immersion. -/
theorem isImmersion_slitFigureEight :
    Manifold.IsImmersion 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ slitFigureEight :=
  isImmersion_comp_subtypeVal_iff.2 fun t _ ↦ (isImmersion_comp_isLocalDiffeomorph
    (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞) isImmersion_figureEight).isImmersionAt t

/-- The interval `(-1, 1)`. -/
def jumpSource : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- The map from `(-1, 1)` to `(0, 2π)` that is `π` for `t ≤ 0` and `t` for `t > 0`. -/
def jump (t : jumpSource) : eightSource :=
  if h : (t : ℝ) ≤ 0 then ⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩
  else ⟨t, not_le.1 h, by linarith [t.property.2, Real.two_le_pi]⟩

/-- The figure eight along `jump` is the closed curve `TauCeti.figureEight` along `max t 0`. -/
theorem slitFigureEight_comp_jump :
    slitFigureEight ∘ jump =
      (fun t : ℝ ↦ figureEight ((max t 0 : ℝ) : AddCircle (2 * Real.pi))) ∘
        ((↑) : jumpSource → ℝ) := by
  funext t
  by_cases h : (t : ℝ) ≤ 0
  · simp [slitFigureEight, jump, h]
  · simp [slitFigureEight, jump, h, (not_le.1 h).le]

/-- The composite of `jump` with the figure eight is in `W^{1,p}_loc` for every `p`. -/
theorem isSobolevMap_slitFigureEight_comp_jump :
    IsSobolevMap 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) p (slitFigureEight ∘ jump) := by
  have hsmooth : ContDiff ℝ ∞ fun t : ℝ ↦ figureEight (t : AddCircle (2 * Real.pi)) :=
    (contMDiff_figureEight.comp (AddCircle.contMDiff_coe _ ∞)).contDiff
  have h : LocallyLipschitz fun t : ℝ ↦
      figureEight ((max t 0 : ℝ) : AddCircle (2 * Real.pi)) :=
    (hsmooth.of_le (by simp)).locallyLipschitz.comp (LipschitzWith.id.max_const 0).locallyLipschitz
  rw [slitFigureEight_comp_jump, isSobolevMap_iff_memW1pLocM, memW1pLocM_opens_iff]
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
