/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.MulAction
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
* `LipschitzOnWith.exists_eventually_norm_comp_le`: a Lipschitz map preserves eventual norm
  bounds for functions eventually in its domain of Lipschitz continuity.
* `LipschitzOnWith.norm_le_norm_add_mul_norm_sub`: for `x`, `y` in a set on which `f` is
  `K`-Lipschitz, `‖f y‖ ≤ ‖f x‖ + K ‖y - x‖`; `LipschitzWith.norm_le_norm_add_mul_norm_sub` is the
  version for all `x` and `y`.
* `LipschitzOnWith.norm_le_norm_zero_add_mul`: a map `K`-Lipschitz on a set containing `0` is
  bounded there by `‖f 0‖ + K ‖z‖`; `LipschitzOnWith.norm_le_norm_zero_add_mul_of_mem_closedBall`
  is the bound `‖f 0‖ + K r` on the closed ball of radius `r`.
* `LipschitzOnWith.exists_closedBall_subset_and_norm_lt`: a map Lipschitz on a closed ball around
  `0` with `‖f 0‖ < ε` stays below `ε` on a smaller closed ball.
* `TauCeti.lipschitzWith_sqrt_add_norm_sq`: for `b ≥ 0`, `x ↦ √(b + ‖x‖²)` is `1`-Lipschitz, and
  `TauCeti.lipschitzWith_sqrt_one_add_norm_sq` is its case `b = 1`.
* `TauCeti.continuous_inv_sqrt_one_add_norm_sq`: `x ↦ (√(1 + ‖x‖²))⁻¹` is continuous.
* `TauCeti.norm_le_sqrt_one_add_norm_sq`: `‖x‖ ≤ √(1 + ‖x‖²)`.
* `LipschitzWith.fun_prod`, `LipschitzWith.fun_sum`: a finite product (resp. sum) of
  `Kᵢ`-Lipschitz maps is `∑ Kᵢ`-Lipschitz.
* `LocallyLipschitz.fun_prod`, `LocallyLipschitz.fun_sum`: a finite product (resp. sum) of locally
  Lipschitz maps is locally Lipschitz.
* `LipschitzOnWith.snd_sub_comp_fst`: for `w` `L`-Lipschitz on `s` with values in `E × F` and an
  `M`-Lipschitz `A : E → F`, the map `u ↦ (w u).2 - A (w u).1` is `(1 + M) L`-Lipschitz on `s`.
* `LipschitzWith.const_smul_sub_const`: if `f` is `K`-Lipschitz, then `x ↦ c • f x - b` is
  `‖c‖ K`-Lipschitz.
* `LipschitzWith.of_const_smul_sub_const`: conversely, for `c ≠ 0`, if `x ↦ c • f x - b` is
  `K`-Lipschitz, then `f` is `K / ‖c‖`-Lipschitz.
* `TauCeti.nnNorm_mul_le_of_lipschitzWith_const_smul_sub_const`: if every Lipschitz constant of `f`
  is at least `L`, then every Lipschitz constant of `x ↦ c • f x - b` is at least `‖c‖ L`.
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

/-- A function eventually bounded in norm and eventually in `s` remains eventually bounded
after composition with a map Lipschitz on `s`. -/
theorem _root_.LipschitzOnWith.exists_eventually_norm_comp_le {α E F : Type*}
    [SeminormedAddGroup E] [SeminormedAddGroup F] {l : Filter α} {K : ℝ≥0}
    {f : E → F} {s : Set E} {g : α → E} {M : ℝ} (hf : LipschitzOnWith K f s)
    (hs : ∀ᶠ z in l, g z ∈ s) (hg : ∀ᶠ z in l, ‖g z‖ ≤ M) :
    ∃ B, ∀ᶠ z in l, ‖f (g z)‖ ≤ B := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨0, eventually_bot⟩
  obtain ⟨x, hx⟩ := hs.exists
  refine ⟨‖f (g x)‖ + K * (M + ‖g x‖), ?_⟩
  filter_upwards [hg, hs] with z hz hzs
  apply norm_le_norm_add_const_of_dist_le
  refine (hf.dist_le_mul _ hzs _ hx).trans ?_
  gcongr
  exact (dist_le_norm_add_norm _ _).trans (by gcongr)

/-- A map that is `K`-Lipschitz on a set grows at most linearly there:
`‖f y‖ ≤ ‖f x‖ + K ‖y - x‖` for `x` and `y` in the set. -/
theorem _root_.LipschitzOnWith.norm_le_norm_add_mul_norm_sub {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} {s : Set E}
    (hf : LipschitzOnWith K f s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y‖ ≤ ‖f x‖ + K * ‖y - x‖ :=
  (norm_le_insert' _ _).trans (add_le_add_right (hf.norm_sub_le hy hx) _)

/-- A `K`-Lipschitz map grows at most linearly: `‖f y‖ ≤ ‖f x‖ + K ‖y - x‖`. -/
theorem _root_.LipschitzWith.norm_le_norm_add_mul_norm_sub {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (x y : E) : ‖f y‖ ≤ ‖f x‖ + K * ‖y - x‖ :=
  hf.lipschitzOnWith.norm_le_norm_add_mul_norm_sub (Set.mem_univ x) (Set.mem_univ y)

/-- A map that is `K`-Lipschitz on a set containing `0` is bounded at each point `z` of the set by
its norm at `0` plus `K ‖z‖`. -/
theorem _root_.LipschitzOnWith.norm_le_norm_zero_add_mul {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} {s : Set E}
    (hf : LipschitzOnWith K f s) (h0 : 0 ∈ s) {z : E} (hz : z ∈ s) :
    ‖f z‖ ≤ ‖f 0‖ + K * ‖z‖ := by
  simpa only [sub_zero] using hf.norm_le_norm_add_mul_norm_sub h0 hz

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

/-- For `b ≥ 0`, the regularized norm `x ↦ √(b + ‖x‖²)` on a seminormed group is
`1`-Lipschitz. -/
theorem lipschitzWith_sqrt_add_norm_sq {E : Type*} [SeminormedAddGroup E] {b : ℝ} (hb : 0 ≤ b) :
    LipschitzWith 1 fun x : E ↦ √(b + ‖x‖ ^ 2) := by
  have h : LipschitzWith 1 fun t : ℝ ↦ √(b + t ^ 2) :=
    LipschitzWith.mk_one (Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub hb)
  simpa only [one_mul, Function.comp_def] using h.comp (lipschitzWith_one_norm (E := E))

/-- The function `x ↦ √(1 + ‖x‖²)` on a seminormed group is `1`-Lipschitz. -/
theorem lipschitzWith_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] :
    LipschitzWith 1 fun x : E ↦ √(1 + ‖x‖ ^ 2) :=
  lipschitzWith_sqrt_add_norm_sq zero_le_one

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
    [PseudoEMetricSpace E] [SeminormedAddCommGroup F] {w : α → E × F} {s : Set α}
    {L M : ℝ≥0} {A : E → F} (hw : LipschitzOnWith L w s) (hA : LipschitzWith M A) :
    LipschitzOnWith ((1 + M) * L) (fun u ↦ (w u).2 - A (w u).1) s :=
  ((LipschitzWith.prod_snd.comp_lipschitzOnWith hw).sub
    ((hA.comp LipschitzWith.prod_fst).comp_lipschitzOnWith hw)).weaken
    (by rw [mul_one, ← add_mul])

/-- If `f` is `K`-Lipschitz, then `x ↦ c • f x - b` is `‖c‖ K`-Lipschitz. -/
theorem _root_.LipschitzWith.const_smul_sub_const {α 𝕜 E : Type*} [PseudoEMetricSpace α]
    [SeminormedAddGroup 𝕜] [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    {K : ℝ≥0} {f : α → E} (hf : LipschitzWith K f) (c : 𝕜) (b : E) :
    LipschitzWith (‖c‖₊ * K) fun x ↦ c • f x - b := by
  simpa using ((lipschitzWith_smul c).comp hf).sub (LipschitzWith.const b)

/-- For `c ≠ 0`, if `x ↦ c • f x - b` is `K`-Lipschitz, then `f` is `K / ‖c‖`-Lipschitz. -/
theorem _root_.LipschitzWith.of_const_smul_sub_const {α 𝕜 E : Type*} [PseudoEMetricSpace α]
    [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {K : ℝ≥0} {f : α → E} {c : 𝕜} (hc : c ≠ 0) {b : E}
    (hf : LipschitzWith K fun x ↦ c • f x - b) : LipschitzWith (K / ‖c‖₊) f := by
  convert hf.const_smul_sub_const c⁻¹ (-(c⁻¹ • b)) using 1
  · rw [nnNorm_inv, div_eq_inv_mul]
  · ext x
    simp [smul_sub, smul_smul, hc]

/-- If every Lipschitz constant of `f` is at least `L`, then every Lipschitz constant of
`x ↦ c • f x - b` is at least `‖c‖ L`. -/
theorem nnNorm_mul_le_of_lipschitzWith_const_smul_sub_const {α 𝕜 E : Type*}
    [PseudoEMetricSpace α] [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] {f : α → E} {L K : ℝ≥0} {c : 𝕜} {b : E}
    (hL : ∀ K', LipschitzWith K' f → L ≤ K') (hf : LipschitzWith K fun x ↦ c • f x - b) :
    ‖c‖₊ * L ≤ K := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← le_div_iff₀' (nnNorm_pos.2 hc)]
  exact hL _ (hf.of_const_smul_sub_const hc)

end TauCeti
