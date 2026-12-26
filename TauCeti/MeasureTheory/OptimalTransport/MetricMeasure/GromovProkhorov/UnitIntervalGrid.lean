/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Uniform grids converge in Gromov–Prokhorov distance

The uniform law on the equally spaced points from zero to one converges to Lebesgue measure on
the unit interval. The bound is the width of one of the equal-mass cells used to couple the laws.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

/-- Grid point numbered `i` among the `n + 1` equally spaced nodes of the closed unit interval.
For the one-node grid the convention is to use zero. -/
noncomputable def closedGridPoint (n : ℕ) (i : Fin (n + 1)) : I :=
  ⟨(i : ℝ) / n, div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (by positivity)⟩

/-- The real coordinate of a closed grid node. -/
@[simp] theorem coe_closedGridPoint (n : ℕ) (i : Fin (n + 1)) :
    (closedGridPoint n i : ℝ) = (i : ℝ) / n := (rfl)

/-- The first node of each closed grid is `0`. -/
@[simp] theorem closedGridPoint_zero (n : ℕ) : closedGridPoint n 0 = 0 :=
  Subtype.ext (by simp)

/-- The nodes of each closed grid are distinct, including the degenerate one-node grid. -/
theorem closedGridPoint_injective (n : ℕ) : Function.Injective (closedGridPoint n) := by
  cases n with
  | zero =>
    intro i j _
    exact Fin.ext (by omega)
  | succ n =>
    intro i j h
    have e := congrArg Subtype.val h
    simp only [coe_closedGridPoint, div_left_inj₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)] at e
    exact Fin.ext (by exact_mod_cast e)

/-- Assigning each equal-mass cell to its grid node moves every point by at most one cell width. -/
theorem dist_closedGridPoint_cellFin_le (n : ℕ) (x : I) :
    dist x (closedGridPoint n (cellFin (n + 1) x)) ≤ 1 / (n + 1 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg x.property.1]
      using x.property.2
  set k : ℝ := (cellIdx (n + 1) x : ℝ) with hk_def
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : k ≤ n := by
    dsimp [k]
    exact_mod_cast Nat.le_of_lt_succ (cellIdx_lt (Nat.succ_pos n) x)
  have hk₀ : 0 ≤ k := Nat.cast_nonneg _
  have hx₀ : k / (n + 1) ≤ x := by simpa [k] using cellIdx_div_le (n + 1) x
  have hx₁ : (x : ℝ) ≤ (k + 1) / (n + 1) := by
    simpa [k] using le_cellIdx_add_one_div (Nat.succ_pos n) x
  have hy₀ : k / (n + 1) ≤ k / n := div_le_div_of_nonneg_left hk₀ hn' (by linarith)
  have hy₁ : k / n ≤ (k + 1) / (n + 1) := (div_le_div_iff₀ hn' (by positivity)).2 (by nlinarith)
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [coe_closedGridPoint, coe_cellFin, ← hk_def]
  rw [add_div] at hx₁ hy₁
  rw [abs_le]
  constructor <;> linarith

/-- The grid law is within one cell width of Lebesgue measure in the common interval. -/
theorem levyProkhorovEDist_volume_uniformOn_closedGrid_le (n : ℕ) :
    levyProkhorovEDist volume (uniformOn (range (closedGridPoint n))) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
  have hg : Measurable (closedGridPoint n) := measurable_of_countable _
  have hi : InjOn (closedGridPoint n) univ := (closedGridPoint_injective n).injOn
  rw [← image_univ, ← hi.bijOn_image.map_uniformOn,
    ← (measurePreserving_cellFin (m := n + 1)).map_eq,
    Measure.map_map hg measurable_cellFin]
  simpa only [Measure.map_id] using!
    Measure.levyProkhorovEDist_map_le_of_edist_le volume aemeasurable_id
      (hg.comp measurable_cellFin).aemeasurable (δ := ENNReal.ofReal (1 / (n + 1 : ℝ))) (by
        exact .of_forall fun x ↦ by
          simpa only [id_eq, edist_dist, Function.comp_apply] using
            ENNReal.ofReal_le_ofReal (dist_closedGridPoint_cellFin_le n x))

/-- The endpoint-inclusive uniform grids converge to the Lebesgue unit interval in
Gromov–Prokhorov distance, with rate at most `1 / (n + 1)`. -/
theorem gromovProkhorovEDist_volume_uniformOn_closedGrid_le (n : ℕ) :
    gromovProkhorovEDist (volume : Measure I) (uniformOn (range (closedGridPoint n))) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
  (gromovProkhorovEDist_le_levyProkhorovEDist _ _).trans
    (levyProkhorovEDist_volume_uniformOn_closedGrid_le n)

/-- Gromov–Prokhorov convergence of the uniform law on the equally spaced closed grids. -/
theorem tendsto_gromovProkhorovEDist_uniformOn_closedGrid :
    Tendsto (fun n ↦ gromovProkhorovEDist (volume : Measure I)
      (uniformOn (range (closedGridPoint n))))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ ↦ bot_le)
    gromovProkhorovEDist_volume_uniformOn_closedGrid_le
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end TauCeti.unitInterval
