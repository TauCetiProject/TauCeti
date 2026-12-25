/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Holder.IsBigO
import TauCeti.Analysis.Normed.Operator.Holder

/-!
# Hölder continuity of the top derivative of a composite

Let `τ` be `C^{k+1}` near a point `z₀` and `g` be `C^k`, with `k`th derivative `α`-Hölder near
`τ z₀`, for some `α ≤ 1`. Then the `k`th derivative of `g ∘ τ` is `α`-Hölder on a ball around
`z₀` (`TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp`).

By the Faà di Bruno formula (`iteratedFDerivWithin_comp`), the `k`th derivative of `g ∘ τ` is a
sum of multilinear expressions in the derivatives of `g` at `τ z` of order at most `k` and in the
derivatives of `τ` at `z` of order at most `k`, and Mathlib's
`FormalMultilinearSeries.taylorComp_sub_taylorComp_isBigO` reduces the Hölder estimate to Hölder
estimates for those factors. The derivatives of `τ`, and those of `g` of order less than `k`, are
`C^1`, hence locally Lipschitz on a convex source by the real mean-value estimate, and a Lipschitz
bound gives an `α`-Hölder bound at distances at most one
(`ContDiffWithinAt.isBigO_sub_dist_rpow_of_convex`). The derivative of order `k` of `g` is Hölder by
hypothesis, and `τ` is locally Lipschitz
(`HolderOnWith.isBigO_comp_sub_dist_rpow_of_lipschitzOnWith`). The resulting estimate gives a Hölder
bound on a relative ball (`Asymptotics.IsBigO.exists_holderOnWith_inter_ball`).

The argument is carried out on a convex source, which need not be open, over `ℝ` or `ℂ`
(`TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp_of_contDiffOn_succ_of_convex`); the version
on a neighbourhood of `z₀` follows by restricting to a ball. With `τ` a transition map between two
charts, possibly at a boundary or corner point, this is the estimate behind the independence of the
Hölder spaces `C^{k,α}` of a compact manifold from the choice of charts.

On a convex source, positive-order composition also preserves the Hölder exponent when both factors
are only `C^k` with Hölder top derivative
(`TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp_of_convex`).
This is the local counterpart of the positive-order composition estimate in
de la Llave and Obaya, *Regularity of the composition operator in spaces of
Hölder functions*, §4.

In the other order, a `C²` map `g` after a `C¹` map `p` with `α`-Hölder derivative has
`α`-Hölder derivative on a ball (`TauCeti.exists_ball_contDiffOn_holderOnWith_fderiv_comp`): the
derivative `Dg(p x) ∘ Dp(x)` is a bilinear expression in the factor `Dg ∘ p`, which is `C¹` and
hence Lipschitz on a closed ball, and in the Hölder factor `Dp`. This is how a coefficient field
built from `C^{1,α}` functions by smooth operations stays of class `C^{1,α}`. Conversely, for a
`C²` map `τ` and a `β`-Hölder field of linear maps `Φ`, the chain-rule field
`y ↦ Φ (τ y) ∘ Dτ y` is `β`-Hölder on a ball (`TauCeti.exists_holderOnWith_comp_comp_fderiv`).
-/

public section

open Asymptotics Filter Set Topology
open scoped NNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

variable {g : F → G} {τ : E → F} {s : Set E} {t : Set F} {k : ℕ} {α : ℝ≥0} {z₀ : E}

/-- The Faà di Bruno formula transfers local bounds on the derivative factors
to the top derivative of their composition. -/
private theorem isBigO_iteratedFDerivWithin_comp_of_factors {l : Filter E} (hs : s ∈ l)
    (hus : UniqueDiffOn 𝕜 s) (hut : UniqueDiffOn 𝕜 t)
    (hτ : ContDiffOn 𝕜 k τ s) (hg : ContDiffOn 𝕜 k g t) (hst : MapsTo τ s t)
    (hτc : ∀ m : ℕ, m ≤ k →
      Tendsto (iteratedFDerivWithin 𝕜 m τ s) l (𝓝 (iteratedFDerivWithin 𝕜 m τ s z₀)))
    (hgc : ∀ m : ℕ, m ≤ k →
      Tendsto (fun z ↦ iteratedFDerivWithin 𝕜 m g t (τ z)) l
        (𝓝 (iteratedFDerivWithin 𝕜 m g t (τ z₀))))
    (hgO : ∀ m : ℕ, m ≤ k →
      (fun a : E × E ↦ iteratedFDerivWithin 𝕜 m g t (τ a.1) -
        iteratedFDerivWithin 𝕜 m g t (τ a.2)) =O[l ×ˢ l] fun a ↦ dist a.1 a.2 ^ (α : ℝ))
    (hτO : ∀ m : ℕ, m ≤ k →
      (fun a : E × E ↦ iteratedFDerivWithin 𝕜 m τ s a.1 -
        iteratedFDerivWithin 𝕜 m τ s a.2) =O[l ×ˢ l] fun a ↦ dist a.1 a.2 ^ (α : ℝ)) :
    (fun a : E × E ↦ iteratedFDerivWithin 𝕜 k (g ∘ τ) s a.1 -
      iteratedFDerivWithin 𝕜 k (g ∘ τ) s a.2) =O[l ×ˢ l]
      fun a ↦ dist a.1 a.2 ^ (α : ℝ) := by
  have hO := FormalMultilinearSeries.taylorComp_sub_taylorComp_isBigO (n := k)
    (p₁ := fun a : E × E ↦ ftaylorSeriesWithin 𝕜 g t (τ a.1))
    (p₂ := fun a : E × E ↦ ftaylorSeriesWithin 𝕜 g t (τ a.2))
    (q₁ := fun a : E × E ↦ ftaylorSeriesWithin 𝕜 τ s a.1)
    (q₂ := fun a : E × E ↦ ftaylorSeriesWithin 𝕜 τ s a.2)
    (f := fun a : E × E ↦ dist a.1 a.2 ^ (α : ℝ)) (l := l ×ˢ l)
    (fun m hm ↦ ((hgc m hm).comp tendsto_fst).norm.isBoundedUnder_le)
    hgO
    (fun m hm ↦ ((hτc m hm).comp tendsto_fst).norm.isBoundedUnder_le)
    (fun m hm ↦ ((hτc m hm).comp tendsto_snd).norm.isBoundedUnder_le)
    hτO
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [prod_mem_prod hs hs] with a ha
  rw [iteratedFDerivWithin_comp (hg _ (hst ha.1)) (hτ _ ha.1) hut hus ha.1 hst le_rfl,
    iteratedFDerivWithin_comp (hg _ (hst ha.2)) (hτ _ ha.2) hut hus ha.2 hst le_rfl]

/-- The factors `D^m g ∘ τ`, `m ≤ k`, of the Faà di Bruno formula at a point `z₀` of a convex
source. If `τ` is `C^1` within `s` at `z₀` and the `k`th derivative of `g` is `α`-Hölder near
`τ z₀`, they are continuous and satisfy an `α`-Hölder estimate near `z₀` within `s`. -/
private theorem tendsto_and_isBigO_iteratedFDerivWithin_comp_right [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] (hα : α ≤ 1) (hs : Convex ℝ s) (hz : z₀ ∈ s) (hut : UniqueDiffOn 𝕜 t)
    (hτ : ContDiffWithinAt 𝕜 1 τ s z₀) (hg : ContDiffOn 𝕜 k g t) (hst : MapsTo τ s t) {K : Set F}
    (hK : K ∈ 𝓝[t] (τ z₀)) {C : ℝ≥0} (hH : HolderOnWith C α (iteratedFDerivWithin 𝕜 k g t) K)
    {m : ℕ} (hm : m ≤ k) :
    Tendsto (fun z ↦ iteratedFDerivWithin 𝕜 m g t (τ z)) (𝓝[s] z₀)
        (𝓝 (iteratedFDerivWithin 𝕜 m g t (τ z₀))) ∧
      (fun a : E × E ↦ iteratedFDerivWithin 𝕜 m g t (τ a.1) -
        iteratedFDerivWithin 𝕜 m g t (τ a.2)) =O[𝓝[s] z₀ ×ˢ 𝓝[s] z₀]
          fun a ↦ dist a.1 a.2 ^ (α : ℝ) := by
  refine ⟨((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hut _ (hst hz)).comp
    hτ.continuousWithinAt hst).tendsto, ?_⟩
  obtain hm | rfl := hm.lt_or_eq
  · -- Below the top order, the derivatives of `g` along `τ` are `C^1`.
    exact (((hg _ (hst hz)).iteratedFDerivWithin_right hut
      (by exact_mod_cast (by omega : 1 + m ≤ k)) (hst hz)).comp z₀ hτ
        hst).isBigO_sub_dist_rpow_of_convex hs hα
  · -- At the top order, `τ` is Lipschitz near `z₀` within `s`.
    let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
    have : IsScalarTower ℝ 𝕜 F := .of_algebraMap_smul fun _ _ ↦ rfl
    obtain ⟨L, W, hW, hL⟩ := (hτ.restrict_scalars ℝ).exists_lipschitzOnWith hs
    exact hH.isBigO_comp_sub_dist_rpow_of_lipschitzOnWith hW hL
      ((tendsto_nhdsWithin_iff.mpr ⟨hτ.continuousWithinAt,
        mem_of_superset self_mem_nhdsWithin hst⟩).eventually hK)

/-- **The Hölder chain rule for the top derivative on a convex source.** Let `τ` be `C^{k+1}` on a
convex set `s` of unique differentiability, mapping it into a set `t` of unique differentiability on
which `g` is `C^k`. If the `k`th derivative of `g` within `t` is `α`-Hölder on a neighbourhood of
`τ z₀` within `t`, with `α ≤ 1`, then the `k`th derivative of `g ∘ τ` within `s` is `α`-Hölder on
the points of `s` in a ball around `z₀`. The set `s` need not be open, so this applies to transition
maps between charts at a boundary or corner point. -/
theorem exists_holderOnWith_iteratedFDerivWithin_comp_of_contDiffOn_succ_of_convex
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (hα : α ≤ 1) (hs : Convex ℝ s) (hz : z₀ ∈ s)
    (hus : UniqueDiffOn 𝕜 s) (hut : UniqueDiffOn 𝕜 t) (hτ : ContDiffOn 𝕜 (k + 1) τ s)
    (hg : ContDiffOn 𝕜 k g t) (hst : MapsTo τ s t) {K : Set F} (hK : K ∈ 𝓝[t] (τ z₀)) {C : ℝ≥0}
    (hH : HolderOnWith C α (iteratedFDerivWithin 𝕜 k g t) K) :
    ∃ r > 0, ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDerivWithin 𝕜 k (g ∘ τ) s) (s ∩ Metric.ball z₀ r) := by
  have hgτ (m : ℕ) (hm : m ≤ k) := tendsto_and_isBigO_iteratedFDerivWithin_comp_right hα hs hz hut
    ((hτ z₀ hz).of_le (by simp)) hg hst hK hH hm
  -- The derivatives of `τ` of order at most `k` are `C^1` within `s` at `z₀`.
  have hτm (m : ℕ) (hm : m ≤ k) : ContDiffWithinAt 𝕜 1 (iteratedFDerivWithin 𝕜 m τ s) s z₀ :=
    (hτ z₀ hz).iteratedFDerivWithin_right hus (by exact_mod_cast (by omega : 1 + m ≤ k + 1)) hz
  exact (isBigO_iteratedFDerivWithin_comp_of_factors self_mem_nhdsWithin hus hut
    (hτ.of_le (by simp)) hg hst (fun m hm ↦ (hτm m hm).continuousWithinAt.tendsto)
    (fun m hm ↦ (hgτ m hm).1) (fun m hm ↦ (hgτ m hm).2)
    (fun m hm ↦ (hτm m hm).isBigO_sub_dist_rpow_of_convex hs hα)).exists_holderOnWith_inter_ball

/-- **The Hölder chain rule for the top derivative.** Let `τ` be `C^{k+1}` on a neighbourhood `s`
of `z₀`, mapping it into a set `t` of unique differentiability on which `g` is `C^k`. If the `k`th
derivative of `g` within `t` is `α`-Hölder on a neighbourhood of `τ z₀` within `t`, with `α ≤ 1`,
then the `k`th derivative of `g ∘ τ` within `s` is `α`-Hölder on a ball around `z₀`. -/
theorem exists_holderOnWith_iteratedFDerivWithin_comp (hα : α ≤ 1) (hs : s ∈ 𝓝 z₀)
    (hut : UniqueDiffOn 𝕜 t) (hτ : ContDiffOn 𝕜 (k + 1) τ s) (hg : ContDiffOn 𝕜 k g t)
    (hst : MapsTo τ s t) {K : Set F} (hK : K ∈ 𝓝[t] (τ z₀)) {C : ℝ≥0}
    (hH : HolderOnWith C α (iteratedFDerivWithin 𝕜 k g t) K) :
    ∃ r > 0, ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDerivWithin 𝕜 k (g ∘ τ) s) (Metric.ball z₀ r) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  -- Work on a ball inside `s`, which is convex and open.
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r, hr, L, hL⟩ :=
    exists_holderOnWith_iteratedFDerivWithin_comp_of_contDiffOn_succ_of_convex hα
    (convex_ball z₀ ε) (Metric.mem_ball_self hε) Metric.isOpen_ball.uniqueDiffOn hut
    (hτ.mono hεs) hg (hst.mono_left hεs) hK hH
  refine ⟨min ε r, lt_min hε hr, L, ?_⟩
  have hle : Metric.ball z₀ (min ε r) ⊆ Metric.ball z₀ ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine (hL.mono (subset_inter hle (Metric.ball_subset_ball (min_le_right _ _)))).congr
    fun z hz ↦ ?_
  rw [← iteratedFDerivWithin_inter_open (s := s) Metric.isOpen_ball (hle hz),
    inter_eq_self_of_subset_right hεs]

section Relative

variable {E₁ F₁ G₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  {s₁ : Set E₁} {t₁ : Set F₁} {τ₁ : E₁ → F₁} {g₁ : F₁ → G₁} {z₁ : E₁}

/-- On a convex source, composing two maps with Hölder top derivative preserves the
same local Hölder exponent in every positive order. The derivative is taken within
the original source set. -/
theorem exists_holderOnWith_iteratedFDerivWithin_comp_of_convex (hk : 0 < k) (hα : α ≤ 1)
    (hs : Convex ℝ s₁) (hz : z₁ ∈ s₁) (hus : UniqueDiffOn ℝ s₁) (hut : UniqueDiffOn ℝ t₁)
    (hτ : ContDiffOn ℝ k τ₁ s₁) (hg : ContDiffOn ℝ k g₁ t₁) (hst : MapsTo τ₁ s₁ t₁)
    {U : Set E₁} (hU : U ∈ 𝓝[s₁] z₁) {V : Set F₁} (hV : V ∈ 𝓝[t₁] (τ₁ z₁))
    {C D : ℝ≥0} (hτH : HolderOnWith C α (iteratedFDerivWithin ℝ k τ₁ s₁) U)
    (hgH : HolderOnWith D α (iteratedFDerivWithin ℝ k g₁ t₁) V) :
    ∃ r > 0, ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDerivWithin ℝ k (g₁ ∘ τ₁) s₁) (s₁ ∩ Metric.ball z₁ r) := by
  have hgτ (m : ℕ) (hm : m ≤ k) := tendsto_and_isBigO_iteratedFDerivWithin_comp_right hα hs hz hut
    ((hτ z₁ hz).of_le (by exact_mod_cast hk)) hg hst hV hgH hm
  exact (isBigO_iteratedFDerivWithin_comp_of_factors self_mem_nhdsWithin hus hut hτ hg hst
    (fun m hm ↦ (hτ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hus z₁ hz).tendsto)
    (fun m hm ↦ (hgτ m hm).1) (fun m hm ↦ (hgτ m hm).2)
    (fun m hm ↦ by
      obtain hm | rfl := hm.lt_or_eq
      · exact ((hτ z₁ hz).iteratedFDerivWithin_right hus
          (by exact_mod_cast (by omega : 1 + m ≤ k)) hz).isBigO_sub_dist_rpow_of_convex hs hα
      · exact hτH.isBigO_sub_dist_rpow hU)).exists_holderOnWith_inter_ball

end Relative

/-- **A `C²` map after a `C^{1,α}` map is `C^{1,α}`.** If `p` is `C¹` on a neighbourhood `s` of
`z₀` with `α`-Hölder derivative there, `α ≤ 1`, and `g` is `C²` at `p z₀`, then `g ∘ p` is `C¹`
with `α`-Hölder derivative on a ball around `z₀`. -/
theorem exists_ball_contDiffOn_holderOnWith_fderiv_comp {E V W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : V → W} {p : E → V} {s : Set E} {z₀ : E} {α C : ℝ≥0} (hα : α ≤ 1)
    (hs : s ∈ 𝓝 z₀) (hp : ContDiffOn ℝ 1 p s) (hpH : HolderOnWith C α (fderiv ℝ p) s)
    (hg : ContDiffAt ℝ 2 g (p z₀)) :
    ∃ r > 0, Metric.ball z₀ r ⊆ s ∧ ContDiffOn ℝ 1 (g ∘ p) (Metric.ball z₀ r) ∧
      ∃ K, HolderOnWith K α (fderiv ℝ (g ∘ p)) (Metric.ball z₀ r) := by
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  have hgt' : ContDiffOn ℝ 2 g (interior t) := hgt.mono interior_subset
  have hps : ContDiffOn ℝ 1 p (interior s) := hp.mono interior_subset
  -- The open set `U` on which `p` is `C¹` and `g` is `C²` near the values of `p`.
  set U := interior s ∩ p ⁻¹' interior t
  have hU : U ∈ 𝓝 z₀ :=
    inter_mem (interior_mem_nhds.mpr hs) ((hp.continuousOn.continuousAt hs).preimage_mem_nhds
      (interior_mem_nhds.mpr ht))
  have hmaps : MapsTo p U (interior t) := fun _ hx ↦ hx.2
  -- The factor `x ↦ Dg (p x)` is `C¹`, so Lipschitz near `z₀`; both factors are bounded there.
  have hDg : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g (p x)) U :=
    (hgt'.fderiv_of_isOpen isOpen_interior (by norm_num)).comp
      (hps.mono inter_subset_left) hmaps
  have hDp : ContinuousOn (fderiv ℝ p) U :=
    (hps.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).mono inter_subset_left
  obtain ⟨L, t', ht', hL⟩ := (hDg.contDiffAt hU).exists_lipschitzOnWith
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff_ball.mp <|
    (Filter.Eventually.and (eventually_mem_set.2 hU) (eventually_mem_set.2 ht')).and <|
    ((hDg.continuousOn.continuousAt hU).norm.eventually_lt_const (lt_add_one _)).and
      ((hDp.continuousAt hU).norm.eventually_lt_const (lt_add_one _))
  have hball : Metric.ball z₀ r ⊆ U := fun x hx ↦ (hrU x hx).1.1
  have hK₁ := (hL.mono fun x hx ↦ (hrU x hx).1.2).holderOnWith_of_norm_le
    (M := (‖fderiv ℝ g (p z₀)‖ + 1).toNNReal)
    (fun x hx ↦ (hrU x hx).2.1.le.trans (Real.le_coe_toNNReal _)) hα
  have hprod := (ContinuousLinearMap.compL ℝ E V W).holderOnWith_comp₂ hK₁
    (hpH.mono (hball.trans (inter_subset_left.trans interior_subset)))
    (Mf := (‖fderiv ℝ g (p z₀)‖ + 1).toNNReal) (Mg := (‖fderiv ℝ p z₀‖ + 1).toNNReal)
    (fun x hx ↦ (hrU x hx).2.1.le.trans (Real.le_coe_toNNReal _))
    (fun x hx ↦ (hrU x hx).2.2.le.trans (Real.le_coe_toNNReal _))
  refine ⟨r, hr, hball.trans (inter_subset_left.trans interior_subset),
    ((hgt'.of_le (by norm_num)).comp (hps.mono inter_subset_left) hmaps).mono hball, _,
    hprod.congr fun x hx ↦ ?_⟩
  -- The chain rule at points of the ball.
  have hpx : DifferentiableAt ℝ p x :=
    (hps.contDiffAt (isOpen_interior.mem_nhds (hball hx).1)).differentiableAt one_ne_zero
  have hgx : DifferentiableAt ℝ g (p x) :=
    (hgt'.contDiffAt (isOpen_interior.mem_nhds (hball hx).2)).differentiableAt two_ne_zero
  simp [fderiv_comp x hgx hpx]

/-- **The Hölder chain rule for a derivative field.** Let `τ` be `C²` at `y₀` and let `Φ` be a
`β`-Hölder field of linear maps on a set `t`, `β ≤ 1`. If `τ` takes values in `t` near `y₀` within
a set `S`, then `y ↦ Φ (τ y) ∘ Dτ y` is `β`-Hölder on `B(y₀, ρ) ∩ S` for some `ρ > 0`. With
`Φ = Dg` this is the derivative of `g ∘ τ`; the field `Φ` need not be a derivative on an open
set, which allows derivatives within a closed region. -/
theorem exists_holderOnWith_comp_comp_fderiv {V W G : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {τ : V → W} {y₀ : V} (hτ : ContDiffAt ℝ 2 τ y₀) {Φ : W → W →L[ℝ] G}
    {t : Set W} {C β : ℝ≥0} (hβ : β ≤ 1) (hΦ : HolderOnWith C β Φ t) {S : Set V}
    (hS : ∀ᶠ y in 𝓝[S] y₀, τ y ∈ t) :
    ∃ ρ > 0, ∃ K,
      HolderOnWith K β (fun y => (Φ (τ y)).comp (fderiv ℝ τ y)) (Metric.ball y₀ ρ ∩ S) := by
  obtain ⟨L₀, t₀, ht₀, hL₀⟩ := (hτ.of_le (by norm_num)).exists_lipschitzOnWith
  have hDτc := hτ.fderiv_right (m := 1) (by norm_num)
  obtain ⟨L₁, t₁, ht₁, hL₁⟩ := hDτc.exists_lipschitzOnWith
  have hM : ∀ᶠ y in 𝓝 y₀, ‖fderiv ℝ τ y‖ < ‖fderiv ℝ τ y₀‖ + 1 :=
    hDτc.continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhdsWithin_iff.1 hS
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (inter_mem ht₀ ht₁) hM) (Metric.ball_mem_nhds y₀ hε))
  set s := Metric.ball y₀ ρ ∩ S
  have hs₀ : s ⊆ t₀ := fun y hy => (hρs hy.1).1.1.1
  have hs₁ : s ⊆ t₁ := fun y hy => (hρs hy.1).1.1.2
  have hΦτ := hΦ.comp_lipschitzOnWith (hL₀.mono hs₀) fun y hy => hεS ⟨(hρs hy.1).2, hy.2⟩
  -- On `s` the Lipschitz field `Dτ` is bounded, hence Hölder.
  have hDτ := (hL₁.mono hs₁).holderOnWith_of_norm_le (M := (‖fderiv ℝ τ y₀‖ + 1).toNNReal)
    (fun y hy => (le_of_lt (hρs hy.1).1.2).trans (Real.le_coe_toNNReal _)) hβ
  obtain ⟨K, hK⟩ := (ContinuousLinearMap.compL ℝ V W G).exists_holderOnWith_comp₂_of_isBounded
    (Metric.isBounded_ball.subset inter_subset_left) hΦτ hDτ
  exact ⟨ρ, hρ, K, hK.congr fun y _ => by simp⟩

end TauCeti
