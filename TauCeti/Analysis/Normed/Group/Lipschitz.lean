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
* `TauCeti.lipschitzWith_sqrt_one_add_norm_sq`: `x ↦ √(1 + ‖x‖²)` is `1`-Lipschitz.
* `TauCeti.continuous_inv_sqrt_one_add_norm_sq`: `x ↦ (√(1 + ‖x‖²))⁻¹` is continuous.
* `TauCeti.norm_le_sqrt_one_add_norm_sq`: `‖x‖ ≤ √(1 + ‖x‖²)`.
* `LipschitzWith.fun_prod`, `LipschitzWith.fun_sum`: a finite product (resp. sum) of
  `Kᵢ`-Lipschitz maps is `∑ Kᵢ`-Lipschitz.
* `LocallyLipschitz.fun_prod`, `LocallyLipschitz.fun_sum`: a finite product (resp. sum) of locally
  Lipschitz maps is locally Lipschitz.
* `LipschitzOnWith.snd_sub_comp_fst`: for `w` `L`-Lipschitz on `s` with values in `E × F` and an
  `M`-Lipschitz `A : E → F`, the map `u ↦ (w u).2 - A (w u).1` is `(1 + M) L`-Lipschitz on `s`.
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

/-- If `w` is `L`-Lipschitz on `s` with values in `E × F` and `A : E → F` is `M`-Lipschitz, then
`u ↦ (w u).2 - A (w u).1` is `(1 + M) L`-Lipschitz on `s`. -/
theorem _root_.LipschitzOnWith.snd_sub_comp_fst {α E F : Type*} [PseudoEMetricSpace α]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {w : α → E × F} {s : Set α}
    {L M : ℝ≥0} {A : E → F} (hw : LipschitzOnWith L w s) (hA : LipschitzWith M A) :
    LipschitzOnWith ((1 + M) * L) (fun u ↦ (w u).2 - A (w u).1) s :=
  ((LipschitzWith.prod_snd.comp_lipschitzOnWith hw).sub
    ((hA.comp LipschitzWith.prod_fst).comp_lipschitzOnWith hw)).weaken
    (by rw [mul_one, ← add_mul])

end TauCeti
