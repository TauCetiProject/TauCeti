/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.AddCircle
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas

/-!
# Checks of the finite-atlas `C^k` seminorms on the circle

The compact chart seminorms of a function on a manifold measure its coordinate derivatives on
compact subsets of chart targets (`ContMDiffMap.chartDerivativeSeminorm`), and a finite atlas of
such pieces covering the manifold gives the finite-atlas `C^k` norm
(`ContMDiffMap.finiteAtlasSeminorm`). On the circle `ℝ / 2πℤ` the charts are local lifts to `ℝ`,
so the coordinate derivatives are the derivatives of the periodic lift
(`ContMDiffMap.chartIteratedFDeriv_addCircle_apply`). This file computes them for `sin θ`
(`TauCeti.Examples.SinCircle.sinCircle`).

Every derivative of `sin` is `± sin` or `± cos`, so it is bounded by `1`
(`TauCeti.Examples.SinCircle.chartDerivativeSeminorm_sinCircle_le_one`). A covering atlas reaches
the point `π/2` of the circle, where `|sin| = 1` in every lift, and the point `0`, where
`|cos| = 1`. So for every finite atlas covering the circle, the largest derivative seminorm of
order `j` over its pieces is `1` for every `j`
(`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinCircle`), and the finite-atlas
`C^k` norm of `sin θ` is `1` for every `k`
(`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinCircle`). The coordinate derivative is the
derivative in `θ` itself, with no rescaling by the period, and the value does not depend on the
choice of the covering atlas.
-/

public section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace TauCeti.Examples.SinCircle

/-- The period `2π` of the circle `ℝ / 2πℤ` is positive. -/
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The function `sin θ` on the circle `ℝ / 2πℤ`, the lift of the `2π`-periodic function `sin`. -/
noncomputable def sinCircle : C^∞⟮𝓘(ℝ), AddCircle (2 * π); 𝓘(ℝ), ℝ⟯ :=
  ⟨sin_periodic.lift, sin_periodic.contMDiff_lift contDiff_sin⟩

/-- `sin θ` at the class of a real number `t` is `sin t`. -/
@[simp]
theorem sinCircle_coe (t : ℝ) : sinCircle (t : AddCircle (2 * π)) = sin t :=
  (rfl)

/-- The lift of `sin θ` to `ℝ` is `sin`. -/
theorem sinCircle_comp_coe : sinCircle ∘ ((↑) : ℝ → AddCircle (2 * π)) = sin :=
  funext sinCircle_coe

/-- The coordinate derivatives of `sin θ` in every chart of the circle are the derivatives of
`sin`, read through the identification of `m`-linear maps on `ℝ` with their values at `1`. -/
theorem norm_chartIteratedFDeriv_sinCircle (x : AddCircle (2 * π)) (m : ℕ)
    (y : (extChartAt 𝓘(ℝ) x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv sinCircle x m (by exact_mod_cast le_top) y‖ =
      |iteratedDeriv m sin y| := by
  rw [ContMDiffMap.chartIteratedFDeriv_addCircle_apply, sinCircle_comp_coe,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

/-- **The derivative seminorms of `sin θ` are at most `1`**, on every compact piece of every
chart target, since every derivative of `sin` is `± sin` or `± cos`. -/
theorem chartDerivativeSeminorm_sinCircle_le_one (x : AddCircle (2 * π))
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ) x).target) (m : ℕ) :
    ContMDiffMap.chartDerivativeSeminorm x K m (by exact_mod_cast le_top) sinCircle ≤ 1 :=
  (ContMDiffMap.chartDerivativeSeminorm_le_iff x K m _ _ zero_le_one).2 fun y _ ↦ by
    rw [norm_chartIteratedFDeriv_sinCircle]
    exact abs_iteratedDeriv_sin_le_one m y

/-- A lift `t` of the point `π/2` of the circle has `|sin t| = 1`, and a lift of `0` has
`|cos t| = 1`; so every derivative of `sin` has absolute value `1` at a lift of one of them. -/
private theorem abs_iteratedDeriv_sin_eq_one (m : ℕ) {t : ℝ}
    (ht : (t : AddCircle (2 * π)) = if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0) :
    |iteratedDeriv m sin t| = 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · simp only [even_two_mul, ↓reduceIte] at ht
    have hsin : sin t = 1 := by
      rw [← sinCircle_coe, ht, sinCircle_coe, sin_pi_div_two]
    simp [hsin]
  · have hodd : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)
    simp only [hodd, ↓reduceIte] at ht
    have hcos : cos t = 1 := by
      have h := congrArg cos_periodic.lift ht
      rwa [Function.Periodic.lift_coe, ← QuotientAddGroup.mk_zero, Function.Periodic.lift_coe,
        cos_zero] at h
    simp [hcos]

/-- **Each derivative seminorm of `sin θ` over a covering atlas is `1`.** For a finite atlas of the
circle whose compact pieces `K i` cover it, the largest coordinate derivative of order `m` of
`sin θ` over the pieces is `1`, for every `m`. -/
theorem iSup_chartDerivativeSeminorm_sinCircle {ι : Type*} [Finite ι]
    (c : ι → AddCircle (2 * π)) (K : ∀ i, TopologicalSpace.Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hy : y ∈ (extChartAt 𝓘(ℝ) (c i)).source,
      (⟨extChartAt 𝓘(ℝ) (c i) y, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
        (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (m : ℕ) :
    ⨆ i, ContMDiffMap.chartDerivativeSeminorm (c i) (K i) m (by exact_mod_cast le_top)
      sinCircle = 1 := by
  -- The point of the circle where the derivative of order `m` of `sin` has absolute value `1`.
  obtain ⟨i, hy, hyK⟩ := hK (if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0)
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (ciSup_le fun i ↦ chartDerivativeSeminorm_sinCircle_le_one _ _ m) ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
  -- The chart coordinate `z` of that point lies in `K i`, and is a lift of the point.
  set z : (extChartAt 𝓘(ℝ) (c i)).target := ⟨_, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩
  have hz : ((z : ℝ) : AddCircle (2 * π)) =
      if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0 :=
    (AddCircle.extChartAt_symm_apply (c i) z.property).symm.trans
      ((extChartAt 𝓘(ℝ) (c i)).left_inv hy)
  rw [ContMDiffMap.chartDerivativeSeminorm_apply, ← abs_iteratedDeriv_sin_eq_one m hz,
    ← norm_chartIteratedFDeriv_sinCircle]
  exact ContinuousMap.norm_coe_le_norm
    ((ContMDiffMap.chartIteratedFDeriv sinCircle (c i) m _).restrict (K i : Set _)) ⟨z, hyK⟩

/-- **The finite-atlas `C^k` norm of `sin θ` is `1`**, for every finite atlas of the circle whose
compact pieces cover it, and every `k`. -/
theorem finiteAtlasSeminorm_sinCircle {ι : Type*} [Fintype ι]
    (c : ι → AddCircle (2 * π)) (K : ∀ i, TopologicalSpace.Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hy : y ∈ (extChartAt 𝓘(ℝ) (c i)).source,
      (⟨extChartAt 𝓘(ℝ) (c i) y, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
        (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (k : ℕ) :
    ContMDiffMap.finiteAtlasSeminorm c K k (by exact_mod_cast le_top) sinCircle = 1 := by
  refine le_antisymm ((ContMDiffMap.finiteAtlasSeminorm_le_iff c K k _ _ zero_le_one).2
    fun i m _ y hy ↦ ?_) ?_
  · exact (ContMDiffMap.chartDerivativeSeminorm_le_iff (c i) (K i) m _ _ zero_le_one).1
      (chartDerivativeSeminorm_sinCircle_le_one _ _ m) y hy
  · obtain ⟨i₀, -⟩ := hK 0
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦
      ContMDiffMap.chartDerivativeSeminorm (c i) (K i) 0 (by exact_mod_cast le_top) sinCircle)
    rw [← iSup_chartDerivativeSeminorm_sinCircle c K hK 0, ← hi]
    exact (ContMDiffMap.chartDerivativeSeminorm_le_chartCkSeminorm (c i) (K i) _ _
      (Nat.zero_le k) sinCircle).trans
      (ContMDiffMap.chartCkSeminorm_le_finiteAtlasSeminorm c K k _ i sinCircle)

end TauCeti.Examples.SinCircle
