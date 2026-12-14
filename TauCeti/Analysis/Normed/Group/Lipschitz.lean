/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Analysis.Real.Sqrt

/-!
# Limits of translates of uniformly Lipschitz maps

For uniformly `K`-Lipschitz maps `u i` on a seminormed group, pointwise limits of the translates
`z ↦ u i (z + σ i)` and `z ↦ u i (z + σ' i)` are translates of each other when `σ' i - σ i`
converges.

## Main results

* `TauCeti.apply_eq_apply_add_of_tendsto_sub`: limits of translates of uniformly Lipschitz maps
  along shifts with convergent difference are translates of each other.
* `TauCeti.apply_eq_apply_add_prodMk_zero_of_tendsto_sub`: the same for maps on a product
  translated in the first coordinate.
* `LipschitzWith.norm_comp`: postcomposing a `K`-Lipschitz map with `‖·‖` is `K`-Lipschitz.
* `LipschitzOnWith.norm_le_norm_zero_add_mul`: a map `K`-Lipschitz on a set containing `0` is
  bounded there by `‖f 0‖ + K ‖z‖`; `LipschitzOnWith.norm_le_norm_zero_add_mul_of_mem_closedBall`
  is the bound `‖f 0‖ + K r` on the closed ball of radius `r`.
* `LipschitzOnWith.exists_closedBall_subset_and_norm_lt`: a map Lipschitz on a closed ball around
  `0` with `‖f 0‖ < ε` stays below `ε` on a smaller closed ball.
* `TauCeti.lipschitzWith_sqrt_one_add_norm_sq`: `x ↦ √(1 + ‖x‖²)` is `1`-Lipschitz.
* `TauCeti.continuous_inv_sqrt_one_add_norm_sq`: `x ↦ (√(1 + ‖x‖²))⁻¹` is continuous.
* `TauCeti.norm_le_sqrt_one_add_norm_sq`: `‖x‖ ≤ √(1 + ‖x‖²)`.
* `LipschitzWith.fun_prod`, `LipschitzWith.fun_sum`: a finite product (resp. sum) of
  `Kᵢ`-Lipschitz maps is `∑ Kᵢ`-Lipschitz.
* `LocallyLipschitz.fun_prod`, `LocallyLipschitz.fun_sum`: a finite product (resp. sum) of locally
  Lipschitz maps is locally Lipschitz.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

/-- **Limits of translates of uniformly Lipschitz maps.** Let `u i` be `K`-Lipschitz maps on a
seminormed additive group, and let `σ i`, `σ' i` be shifts whose difference `σ' i - σ i` tends to
`δ`. If the translates `z ↦ u i (z + σ i)` converge pointwise to `g` and the translates
`z ↦ u i (z + σ' i)` converge pointwise to `g'`, then `g'` is the translate `z ↦ g (z + δ)`. -/
theorem apply_eq_apply_add_of_tendsto_sub {ι E F : Type*} [SeminormedAddCommGroup E]
    [MetricSpace F] {l : Filter ι} [l.NeBot] {u : ι → E → F} {K : ℝ≥0}
    (hu : ∀ i, LipschitzWith K (u i)) {σ σ' : ι → E} {δ : E}
    (hδ : Tendsto (fun i ↦ σ' i - σ i) l (𝓝 δ)) {g g' : E → F}
    (hg : ∀ z, Tendsto (fun i ↦ u i (z + σ i)) l (𝓝 (g z)))
    (hg' : ∀ z, Tendsto (fun i ↦ u i (z + σ' i)) l (𝓝 (g' z))) (z : E) :
    g' z = g (z + δ) := by
  refine tendsto_nhds_unique (hg' z) ((hg (z + δ)).congr_dist ?_)
  -- The points `z + δ + σ i` and `z + σ' i` are `‖σ' i - σ i - δ‖` apart.
  have h : Tendsto (fun i ↦ (K : ℝ) * ‖σ' i - σ i - δ‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hδ).const_mul (K : ℝ)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) h
  calc dist (u i (z + δ + σ i)) (u i (z + σ' i))
      ≤ K * dist (z + δ + σ i) (z + σ' i) := (hu i).dist_le_mul _ _
    _ = K * ‖σ' i - σ i - δ‖ := by
      rw [dist_eq_norm, ← norm_neg]
      congr 2
      abel

/-- **Limits of translates in the first coordinate.** The special case of
`apply_eq_apply_add_of_tendsto_sub` for maps on a product `E × E'` translated by `(σ i, 0)` and
`(σ' i, 0)`: if `σ' i - σ i → δ`, the two pointwise limits differ by the translation `(δ, 0)`. -/
theorem apply_eq_apply_add_prodMk_zero_of_tendsto_sub {ι E E' F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [MetricSpace F] {l : Filter ι}
    [l.NeBot] {u : ι → E × E' → F} {K : ℝ≥0} (hu : ∀ i, LipschitzWith K (u i)) {σ σ' : ι → E}
    {δ : E} (hδ : Tendsto (fun i ↦ σ' i - σ i) l (𝓝 δ)) {g g' : E × E' → F}
    (hg : ∀ z, Tendsto (fun i ↦ u i (z + (σ i, 0))) l (𝓝 (g z)))
    (hg' : ∀ z, Tendsto (fun i ↦ u i (z + (σ' i, 0))) l (𝓝 (g' z))) (z : E × E') :
    g' z = g (z + (δ, 0)) :=
  apply_eq_apply_add_of_tendsto_sub hu (by simpa using hδ.prodMk_nhds tendsto_const_nhds) hg hg' z

/-- Postcomposing a `K`-Lipschitz map with `‖·‖` is `K`-Lipschitz. -/
theorem _root_.LipschitzWith.norm_comp {α F : Type*} [PseudoEMetricSpace α]
    [SeminormedAddGroup F] {K : ℝ≥0} {u : α → F} (hu : LipschitzWith K u) :
    LipschitzWith K fun x ↦ ‖u x‖ := by
  simpa only [one_mul, Function.comp_def] using
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : F → ℝ)).comp hu

/-- A map that is `K`-Lipschitz on a set containing `0` is bounded at each point `z` of the set by
its norm at `0` plus `K ‖z‖`. -/
theorem _root_.LipschitzOnWith.norm_le_norm_zero_add_mul {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} {s : Set E}
    (hf : LipschitzOnWith K f s) (h0 : 0 ∈ s) {z : E} (hz : z ∈ s) :
    ‖f z‖ ≤ ‖f 0‖ + K * ‖z‖ := by
  have h := hf.norm_sub_le hz h0
  rw [sub_zero] at h
  calc ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ K * ‖z‖ + ‖f 0‖ := by gcongr
    _ = ‖f 0‖ + K * ‖z‖ := add_comm _ _

/-- A map that is `K`-Lipschitz on the closed ball of radius `r` around `0` is bounded there by its
norm at `0` plus `K r`. -/
theorem _root_.LipschitzOnWith.norm_le_norm_zero_add_mul_of_mem_closedBall {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} {r : ℝ}
    (hf : LipschitzOnWith K f (Metric.closedBall 0 r)) {z : E} (hz : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ ‖f 0‖ + K * r :=
  (hf.norm_le_norm_zero_add_mul (Metric.mem_closedBall_self (dist_nonneg.trans hz)) hz).trans
    (by gcongr; exact mem_closedBall_zero_iff.1 hz)

/-- Shrinking the ball of a Lipschitz map keeps its values small: if `g` is `K`-Lipschitz on the
closed ball of radius `δ₀ > 0` around `0` and `‖g 0‖ < ε`, then the closed ball of some radius
`δ > 0` lies in the first ball and `‖g v‖ < ε` on it. -/
theorem _root_.LipschitzOnWith.exists_closedBall_subset_and_norm_lt {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {g : E → F} {δ₀ ε : ℝ}
    (hg : LipschitzOnWith K g (Metric.closedBall 0 δ₀)) (hδ₀ : 0 < δ₀) (hg₀ : ‖g 0‖ < ε) :
    ∃ δ > 0, Metric.closedBall (0 : E) δ ⊆ Metric.closedBall 0 δ₀ ∩ {v | ‖g v‖ < ε} :=
  Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (Metric.closedBall_mem_nhds 0 hδ₀)
      (((hg.continuousOn.continuousAt (Metric.closedBall_mem_nhds 0 hδ₀)).norm).eventually_lt
        continuousAt_const hg₀))

/-- The function `x ↦ √(1 + ‖x‖²)` on a seminormed group is `1`-Lipschitz. -/
theorem lipschitzWith_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] :
    LipschitzWith 1 fun x : E ↦ √(1 + ‖x‖ ^ 2) := by
  have h : LipschitzWith 1 fun t : ℝ ↦ √(1 + t ^ 2) :=
    LipschitzWith.mk_one (Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub zero_le_one)
  simpa only [one_mul, Function.comp_def] using h.comp (lipschitzWith_one_norm (E := E))

/-- The function `x ↦ (√(1 + ‖x‖²))⁻¹` on a seminormed group is continuous. -/
theorem continuous_inv_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] :
    Continuous fun x : E ↦ (√(1 + ‖x‖ ^ 2))⁻¹ :=
  lipschitzWith_sqrt_one_add_norm_sq.continuous.inv₀ fun _ ↦ by positivity

/-- In a seminormed group, `‖x‖ ≤ √(1 + ‖x‖²)`. -/
theorem norm_le_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] (x : E) :
    ‖x‖ ≤ √(1 + ‖x‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- A finite product of `Kᵢ`-Lipschitz maps into a seminormed commutative group is
`∑ Kᵢ`-Lipschitz. -/
@[to_additive /-- A finite sum of `Kᵢ`-Lipschitz maps into a seminormed additive
commutative group is `∑ Kᵢ`-Lipschitz. -/]
theorem _root_.LipschitzWith.fun_prod {α ι F : Type*} [PseudoEMetricSpace α]
    [SeminormedCommGroup F] {s : Finset ι} {K : ι → ℝ≥0} {u : ι → α → F}
    (hu : ∀ i ∈ s, LipschitzWith (K i) (u i)) :
    LipschitzWith (∑ i ∈ s, K i) fun x ↦ ∏ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LipschitzWith.const (1 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hu i (s.mem_insert_self i)).mul (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- A finite product of locally Lipschitz maps into a seminormed commutative group is locally
Lipschitz. -/
@[to_additive /-- A finite sum of locally Lipschitz maps into a seminormed additive commutative
group is locally Lipschitz. -/]
theorem _root_.LocallyLipschitz.fun_prod {α ι F : Type*} [PseudoEMetricSpace α]
    [SeminormedCommGroup F] {s : Finset ι} {u : ι → α → F}
    (hu : ∀ i ∈ s, LocallyLipschitz (u i)) :
    LocallyLipschitz fun x ↦ ∏ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (1 : F)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hu i (s.mem_insert_self i)).mul (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

end TauCeti
