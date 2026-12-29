/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Map.Pi
import TauCeti.Topology.Order.Cadlag

/-!
# Checks: finite projections of càdlàg paths

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Map.Pi`:

* for continuous real functions `f 0, f 1, …` on the state space, the laws of the paths
  `(f i ∘ x)ᵢ` in the sequence space `ℕ → ℝ` are tight as soon as those of `(f i ∘ x)_{i ∈ J}` are,
  for every finite `J`;
* the coordinates of the paths `(1_{[1, ∞)}, 1_{[1 + 1 / (n + 1), ∞)})` in the plane converge, but
  the paths do not, so projections on single indices are not enough;
* the constant paths `1 / (n + 1)` converge as real paths, but not as paths in `(0, ∞)`, so the
  assumption that the image of the state space in the product is closed cannot be omitted for the
  existence of a limit.
-/

open Filter MeasureTheory Set TauCeti TauCeti.Examples.SkorokhodFiniteDimensional Topology
open scoped NNReal

public section

namespace TauCeti.Examples.SkorokhodMapPi

-- Tightness of the laws of the paths `(f i ∘ x)ᵢ`, for continuous real functions `f i`. Only the
-- sequence space gets the distance `PiCountable.edist`: the finite products have the supremum one.
example {E : Type*} [PseudoEMetricSpace E] {f : ℕ → E → ℝ} (hf : ∀ i, Continuous (f i))
    {S : Set (Measure (Cadlag E))}
    (hS : ∀ J : Finset ℕ,
      IsTightMeasureSet (Measure.map (Cadlag.map fun e (i : J) ↦ f i e) '' S)) :
    letI : PseudoEMetricSpace (ℕ → ℝ) := PiCountable.pseudoEMetricSpace
    IsTightMeasureSet (Measure.map (Cadlag.map fun e i ↦ f i e) '' S) := by
  let : PseudoEMetricSpace (ℕ → ℝ) := PiCountable.pseudoEMetricSpace
  have hc : Continuous fun e i ↦ f i e := continuous_pi hf
  refine (IsInducing.id.isTightMeasureSet_cadlag_iff_forall_finset_map
    (f := fun i (v : ℕ → ℝ) ↦ v i) (range_id (α := ℕ → ℝ) ▸ isClosed_univ)).2 fun J ↦ ?_
  have hJ : Continuous fun (v : ℕ → ℝ) (i : J) ↦ v i := by fun_prop
  convert hS J using 1
  rw [image_image]
  refine image_congr fun P _ ↦ ?_
  rw [Measure.map_map hJ.cadlagMap.measurable hc.cadlagMap.measurable]
  exact congrArg (Measure.map · P) (funext fun x ↦ Cadlag.map_map x _ hc)

/-- The path `(1_{[1, ∞)}, 1_{[1 + 1 / (n + 1), ∞)})` in the plane. -/
noncomputable def twoJumps (n : ℕ) : Cadlag (Fin 2 → ℝ) :=
  ⟨fun t i ↦ ![unitStep 1, unitStep (1 + 1 / ((n : ℝ≥0) + 1))] i t,
    isCadlag_pi_iff.2 fun _ ↦ Cadlag.isCadlag _⟩

/-- The coordinates of the path `(1_{[1, ∞)}, 1_{[1 + 1 / (n + 1), ∞)})`. -/
theorem twoJumps_apply (n : ℕ) (t : ℝ≥0) (i : Fin 2) :
    twoJumps n t i = ![unitStep 1, unitStep (1 + 1 / ((n : ℝ≥0) + 1))] i t := by rfl

-- Both coordinates converge to `1_{[1, ∞)}`.
example (i : Fin 2) :
    Tendsto (fun n ↦ Cadlag.map (fun v ↦ v i) (twoJumps n)) atTop (𝓝 (unitStep 1)) := by
  have h (n : ℕ) : Cadlag.map (fun v ↦ v i) (twoJumps n) =
      ![unitStep 1, unitStep (1 + 1 / ((n : ℝ≥0) + 1))] i :=
    Cadlag.ext fun t ↦ by rw [Cadlag.map_apply _ (continuous_apply i), twoJumps_apply]
  simp only [h]
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_unitStep one_pos

-- The paths themselves have no limit: the difference of the coordinates is a spike.
example : ¬∃ y, Tendsto twoJumps atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  have hsub : Continuous fun v : Fin 2 → ℝ ↦ v 0 - v 1 := by fun_prop
  have hspike (n : ℕ) : Cadlag.map (fun v : Fin 2 → ℝ ↦ v 0 - v 1) (twoJumps n) = spike n :=
    Cadlag.ext fun t ↦ by
      have hle : (1 : ℝ≥0) ≤ 1 + 1 / ((n : ℝ≥0) + 1) := le_self_add
      rw [Cadlag.map_apply _ hsub]
      simp only [twoJumps_apply, spike_apply, unitStep_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      grind
  have h := (hsub.cadlagMap.tendsto y).comp hy
  simp only [Function.comp_def, hspike] at h
  exact not_tendsto_diracProba_spike <| Cadlag.tendsto_of_isTightMeasureSet
    h.isTightMeasureSet_range_dirac (dense_compl_singleton 1) fun _ ↦ tendsto_map_eval_spike

-- For the single map `(0, ∞) → ℝ`, all finite projections of the constant paths `1 / (n + 1)`
-- converge, but the paths have no limit in `(0, ∞)`.
example : letI x (n : ℕ) : Cadlag (Ioi (0 : ℝ)) :=
      .const ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat⟩
    (∀ J : Finset Unit, Tendsto
      (fun n ↦ Cadlag.map (fun (e : Ioi (0 : ℝ)) (_ : J) ↦ (e : ℝ)) (x n)) atTop
      (𝓝 (.const 0))) ∧ ¬∃ y, Tendsto x atTop (𝓝 y) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun J ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · simp only [Cadlag.map_const]
    exact (Cadlag.continuous_const.tendsto _).comp (tendsto_pi_nhds.2 fun _ ↦ h0)
  · have h := ((continuous_subtypeVal.comp Cadlag.continuous_eval_zero).tendsto y).comp hy
    exact (y 0).property.ne (tendsto_nhds_unique (by simpa [Function.comp_def] using h0) h)

end TauCeti.Examples.SkorokhodMapPi
