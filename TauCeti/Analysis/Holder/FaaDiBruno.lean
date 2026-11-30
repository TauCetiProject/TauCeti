/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.IsBigO
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.Leibniz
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
`C^1`, hence locally Lipschitz, and a Lipschitz bound gives an `α`-Hölder bound at distances at
most one (`ContDiffAt.isBigO_sub_dist_rpow`). The derivative of order `k` of `g` is Hölder by
hypothesis, and `τ` is locally Lipschitz (`HolderOnWith.isBigO_comp_sub_dist_rpow`). The
resulting estimate gives a Hölder bound on a ball (`Asymptotics.IsBigO.exists_holderOnWith_ball`).

On a convex source that need only be relatively open, positive-order composition
also preserves the Hölder exponent when both factors are only `C^k` with Hölder
top derivative (`TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp_of_convex`).
The lower derivative factors use the real mean-value estimate within the source.
This is the local counterpart of the positive-order composition estimate in
de la Llave and Obaya, *Regularity of the composition operator in spaces of
Hölder functions*, §4.

This is the estimate behind the independence of the Hölder spaces `C^{k,α}` of a compact manifold
from the choice of charts: with `τ` a transition map between two charts.

In the other order, a `C²` map `g` after a `C¹` map `p` with `α`-Hölder derivative has
`α`-Hölder derivative on a ball (`TauCeti.exists_ball_contDiffOn_holderOnWith_fderiv_comp`): the
derivative `Dg(p x) ∘ Dp(x)` is a bilinear expression in the factor `Dg ∘ p`, which is `C¹` and
hence Lipschitz on a closed ball, and in the Hölder factor `Dp`. This is how a coefficient field
built from `C^{1,α}` functions by smooth operations stays of class `C^{1,α}`.

At order two there is also a bound on an arbitrary set `s`, with an explicit constant
(`TauCeti.holderOnWith_fderiv_fderiv_comp`): by the second-order chain rule
`D²(g ∘ τ)(z) = D²g(τ z)(Dτ z ·, Dτ z ·) + Dg(τ z) ∘ D²τ(z)`, the second derivative of `g ∘ τ` is
`α`-Hölder on `s` as soon as `Dg ∘ τ`, `D²g ∘ τ`, `Dτ` and `D²τ` are bounded and `α`-Hölder there.
Unlike the local statements, `s` need not be open or a neighbourhood of a point, so the bound
holds up to the boundary of a domain on which `g` is only `C²` in the interior. Combined with
Leibniz's rule, a product `x ↦ φ x * v (χ x)` of a `C³` factor `φ` with a function `v` of class
`C^{2,α}` on a bounded convex open set, composed with a `C³` map `χ`, has `α`-Hölder second
derivative on any bounded convex open set `S` of a proper space that `χ` maps into the domain of
`v` and whose closure lies where `χ` and `φ` are `C³`
(`TauCeti.exists_holderOnWith_iteratedFDeriv_two_mul_comp`). This is how `C^{2,α}` regularity is
transferred through a smooth change of variables and a smooth weight, as for a Kelvin transform.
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

/-- The Hölder estimate for the top derivative of a composite on an open set `u`, in the form
`D z - D w = O(dist z w ^ α)` near `(z₀, z₀)`. -/
private theorem isBigO_iteratedFDerivWithin_comp_sub {u : Set E} (hα : α ≤ 1) (hu : IsOpen u)
    (hz₀ : z₀ ∈ u) (hut : UniqueDiffOn 𝕜 t) (hτ : ContDiffOn 𝕜 (k + 1) τ u)
    (hg : ContDiffOn 𝕜 k g t) (hst : MapsTo τ u t) {K : Set F} (hτK : ∀ᶠ z in 𝓝 z₀, τ z ∈ K)
    {C : ℝ≥0} (hH : HolderOnWith C α (iteratedFDerivWithin 𝕜 k g t) K) :
    (fun a : E × E ↦ iteratedFDerivWithin 𝕜 k (g ∘ τ) u a.1 -
      iteratedFDerivWithin 𝕜 k (g ∘ τ) u a.2) =O[𝓝 z₀ ×ˢ 𝓝 z₀]
        fun a ↦ dist a.1 a.2 ^ (α : ℝ) := by
  have hu' : u ∈ 𝓝 z₀ := hu.mem_nhds hz₀
  have hτk : ContDiffOn 𝕜 k τ u := hτ.of_le (by simp)
  have hτt : τ z₀ ∈ t := hst hz₀
  -- The derivatives of `τ` of order at most `k` are `C^1` at `z₀`.
  have hτm (m : ℕ) (hm : m ≤ k) : ContDiffAt 𝕜 1 (iteratedFDerivWithin 𝕜 m τ u) z₀ :=
    (ContDiffWithinAt.iteratedFDerivWithin_right (hτ z₀ hz₀) hu.uniqueDiffOn
      (by exact_mod_cast (by omega : 1 + m ≤ k + 1)) hz₀).contDiffAt hu'
  -- The derivatives of `g` of order at most `k`, along `τ`, are continuous at `z₀`.
  have hgc (m : ℕ) (hm : m ≤ k) :
      ContinuousAt (fun z ↦ iteratedFDerivWithin 𝕜 m g t (τ z)) z₀ :=
    (((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hut) _ hτt).comp
      (ContDiffWithinAt.continuousWithinAt (hτ z₀ hz₀)) hst).continuousAt hu'
  exact isBigO_iteratedFDerivWithin_comp_of_factors hu' hu.uniqueDiffOn hut hτk hg hst
    (fun m hm ↦ (hτm m hm).continuousAt.tendsto) (fun m hm ↦ (hgc m hm).tendsto)
    (fun m hm ↦ by
      rcases hm.lt_or_eq with hm | rfl
      · -- Below the top order, the derivatives of `g` along `τ` are `C^1`.
        refine ContDiffAt.isBigO_sub_dist_rpow (𝕜 := 𝕜)
          (φ := fun z ↦ iteratedFDerivWithin 𝕜 m g t (τ z)) ?_ one_ne_zero hα
        exact (ContDiffWithinAt.comp z₀ (ContDiffWithinAt.iteratedFDerivWithin_right (hg _ hτt)
          hut (by exact_mod_cast (by omega : 1 + m ≤ k)) hτt)
          (ContDiffWithinAt.of_le (hτ z₀ hz₀) (by simp)) hst).contDiffAt hu'
      · exact hH.isBigO_comp_sub_dist_rpow ((hτ.of_le (by simp) z₀ hz₀).contDiffAt hu') hτK)
    (fun m hm ↦ (hτm m hm).isBigO_sub_dist_rpow one_ne_zero hα)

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
  -- Work on the open set `interior s`, where the derivatives within `s` are unchanged.
  have hs' : interior s ∈ 𝓝 z₀ := interior_mem_nhds.mpr hs
  have hτ' : ContDiffOn 𝕜 (k + 1) τ (interior s) := hτ.mono interior_subset
  have hst' : MapsTo τ (interior s) t := hst.mono_left interior_subset
  have hτK : ∀ᶠ z in 𝓝 z₀, τ z ∈ K :=
    (tendsto_nhdsWithin_iff.mpr ⟨((hτ'.continuousOn _ (mem_of_mem_nhds hs')).continuousAt
      hs').tendsto, mem_of_superset hs' hst'⟩).eventually hK
  refine ((isBigO_iteratedFDerivWithin_comp_sub hα isOpen_interior (mem_of_mem_nhds hs') hut hτ'
    hg hst' hτK hH).congr' ?_ EventuallyEq.rfl).exists_holderOnWith_ball
  have hint (z : E) (hz : z ∈ interior s) :
      iteratedFDerivWithin 𝕜 k (g ∘ τ) (interior s) z = iteratedFDerivWithin 𝕜 k (g ∘ τ) s z :=
    iteratedFDerivWithin_congr_set
      ((eventuallyEqSet_univ.mpr (isOpen_interior.mem_nhds hz)).trans
        (eventuallyEqSet_univ.mpr (mem_interior_iff_mem_nhds.mp hz)).symm) k
  filter_upwards [prod_mem_prod hs' hs'] with a ha
  rw [hint _ ha.1, hint _ ha.2]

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
  have hτ₁ : ContDiffWithinAt ℝ 1 τ₁ s₁ z₁ :=
    (hτ z₁ hz).of_le (by exact_mod_cast hk)
  have htc : Tendsto τ₁ (𝓝[s₁] z₁) (𝓝[t₁] τ₁ z₁) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ₁.continuousWithinAt, mem_of_superset self_mem_nhdsWithin hst⟩
  obtain ⟨L, W, hW, hL⟩ := hτ₁.exists_lipschitzOnWith hs
  have hτc (m : ℕ) (hm : m ≤ k) :
      ContinuousWithinAt (iteratedFDerivWithin ℝ m τ₁ s₁) s₁ z₁ :=
    hτ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hus z₁ hz
  have hgc (m : ℕ) (hm : m ≤ k) :
      ContinuousWithinAt (fun z ↦ iteratedFDerivWithin ℝ m g₁ t₁ (τ₁ z)) s₁ z₁ :=
    ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hut) _ (hst hz)).comp
      hτ₁.continuousWithinAt hst
  refine (isBigO_iteratedFDerivWithin_comp_of_factors (z₀ := z₁) self_mem_nhdsWithin hus hut
    hτ hg hst (fun m hm ↦ (hτc m hm).tendsto) (fun m hm ↦ (hgc m hm).tendsto)
    (fun m hm ↦ by
      obtain hm | rfl := hm.lt_or_eq
      · have hd : ContDiffWithinAt ℝ 1 (iteratedFDerivWithin ℝ m g₁ t₁) t₁ (τ₁ z₁) :=
          (hg _ (hst hz)).iteratedFDerivWithin_right hut
            (by exact_mod_cast (by omega : 1 + m ≤ k)) (hst hz)
        exact (hd.comp z₁ hτ₁ hst).isBigO_sub_dist_rpow_of_convex hs hα
      · exact hgH.isBigO_comp_sub_dist_rpow_of_lipschitzOnWith hW hL (htc.eventually hV))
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

/-- **Hölder continuity of second derivatives through a `C²` map.** Let `g` be `C²` near `τ z`
and `τ` be `C²` near `z` for every `z ∈ s`. If on `s` the maps `Dg ∘ τ` and `D²g ∘ τ` are bounded
by `N₁` and `N₂` and `α`-Hölder with constants `H₁` and `H₂`, and `Dτ` and `D²τ` are bounded by
`G₁` and `G₂` and `α`-Hölder with constants `K₁` and `K₂`, then `D²(g ∘ τ)` is `α`-Hölder on `s`.
The set `s` is arbitrary: no openness or convexity is needed. -/
theorem holderOnWith_fderiv_fderiv_comp {N₁ N₂ G₁ G₂ H₁ H₂ K₁ K₂ : ℝ≥0}
    (hg : ∀ z ∈ s, ContDiffAt 𝕜 2 g (τ z)) (hτ : ∀ z ∈ s, ContDiffAt 𝕜 2 τ z)
    (hN₁ : ∀ z ∈ s, ‖fderiv 𝕜 g (τ z)‖ ≤ N₁) (hN₂ : ∀ z ∈ s, ‖fderiv 𝕜 (fderiv 𝕜 g) (τ z)‖ ≤ N₂)
    (hG₁ : ∀ z ∈ s, ‖fderiv 𝕜 τ z‖ ≤ G₁) (hG₂ : ∀ z ∈ s, ‖fderiv 𝕜 (fderiv 𝕜 τ) z‖ ≤ G₂)
    (hH₁ : HolderOnWith H₁ α (fun z ↦ fderiv 𝕜 g (τ z)) s)
    (hH₂ : HolderOnWith H₂ α (fun z ↦ fderiv 𝕜 (fderiv 𝕜 g) (τ z)) s)
    (hK₁ : HolderOnWith K₁ α (fderiv 𝕜 τ) s) (hK₂ : HolderOnWith K₂ α (fderiv 𝕜 (fderiv 𝕜 τ)) s) :
    HolderOnWith (H₂ * G₁ * G₁ + N₂ * K₁ * G₁ + N₂ * G₁ * K₁ + (H₁ * G₂ + N₁ * K₂)) α
      (fderiv 𝕜 (fderiv 𝕜 (g ∘ τ))) s := by
  have h₁ := ContinuousLinearMap.holderOnWith_bilinearComp hH₂ hK₁ hK₁ hN₂ hG₁ hG₁
  have h₂ := ContinuousLinearMap.holderOnWith_compL_comp hH₁ hK₂ hN₁ hG₂
  exact (h₁.add h₂).congr fun z hz ↦ (fderiv_fderiv_comp (hg z hz) (hτ z hz)).symm

/-- **Hölder second derivatives through a smooth change of variables and a smooth factor.** Let
`v` be `C²` on a bounded convex open set `H₀` with `α`-Hölder second derivative there, and let `χ`
and `φ` be `C³` on an open set `U` containing the closure of a bounded convex open set `S`, with
`χ` mapping `S` into `H₀`. Then `x ↦ φ x * v (χ x)` has `α`-Hölder second derivative on `S`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_mul_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F → ℝ}
    {φ : E → ℝ} {χ : E → F} {H₀ : Set F} {S U : Set E} {K α : ℝ≥0} (hα : α ≤ 1)
    (hH₀ : IsOpen H₀) (hH₀c : Convex ℝ H₀) (hH₀b : Bornology.IsBounded H₀)
    (hv : ContDiffOn ℝ 2 v H₀) (hvH : HolderOnWith K α (iteratedFDeriv ℝ 2 v) H₀) (hS : IsOpen S)
    (hSc : Convex ℝ S) (hSb : Bornology.IsBounded S) (hU : IsOpen U) (hSU : closure S ⊆ U)
    (hχ : ContDiffOn ℝ 3 χ U) (hφ : ContDiffOn ℝ 3 φ U) (hmaps : MapsTo χ S H₀) :
    ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 fun x ↦ φ x * v (χ x)) S := by
  have hK := hSb.isCompact_closure
  -- The bounds on `v` and its derivatives on `H₀`.
  obtain ⟨N, hN⟩ := hv.exists_bound_iteratedFDeriv_of_holderOnWith hH₀ hH₀c hH₀b hvH
  have hvH' (j : ℕ) (hj : j ≤ 2) := hv.holderOnWith_iteratedFDeriv_of_le hH₀ hH₀c hj hα hN hvH
  -- The bounds on `χ` and its derivatives on `S`; `χ` is Lipschitz there.
  obtain ⟨Mχ, Hχ, hMχ, hHχ⟩ :=
    hχ.exists_bound_and_holderOnWith_iteratedFDeriv_of_isCompact (k := 2) hU hα hK hSU
  obtain ⟨-, Lχ, -, hLχ⟩ :=
    hχ.exists_bound_and_holderOnWith_iteratedFDeriv_of_isCompact (k := 2) hU le_rfl hK hSU
  have hχL : HolderOnWith Lχ 1 χ S :=
    (holderOnWith_iteratedFDeriv_zero_iff.1 (hLχ 0 (by norm_num))).mono subset_closure
  -- The second derivative of `v ∘ χ` is Hölder on `S`, by the chain rule.
  have hw : ContDiffOn ℝ 2 (v ∘ χ) S :=
    hv.comp ((hχ.of_le (by norm_num)).mono (subset_closure.trans hSU)) hmaps
  have hv1 : HolderOnWith (K + 3 * N) α (fderiv ℝ v) H₀ :=
    holderOnWith_iteratedFDeriv_one_iff.1 (hvH' 1 (by norm_num))
  have hv2 : HolderOnWith (K + 3 * N) α (fderiv ℝ (fderiv ℝ v)) H₀ :=
    holderOnWith_iteratedFDeriv_one_iff.1 (holderOnWith_iteratedFDeriv_succ_iff.1 (hvH' 2 le_rfl))
  have hc1 := hv1.comp hχL hmaps
  have hc2 := hv2.comp hχL hmaps
  rw [mul_one] at hc1 hc2
  have hD2 := holderOnWith_fderiv_fderiv_comp (g := v) (τ := χ) (s := S) (α := α)
      (N₁ := N) (N₂ := N) (G₁ := Mχ) (G₂ := Mχ)
      (fun z hz ↦ hv.contDiffAt (hH₀.mem_nhds (hmaps hz)))
      (fun z hz ↦ (hχ.contDiffAt (hU.mem_nhds (hSU (subset_closure hz)))).of_le (by norm_num))
      (fun z hz ↦ by simpa only [norm_iteratedFDeriv_one] using hN 1 (by norm_num) _ (hmaps hz))
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hN 2 le_rfl _ (hmaps hz))
      (fun z hz ↦ by
        simpa only [norm_iteratedFDeriv_one] using hMχ 1 (by norm_num) z (subset_closure hz))
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hMχ 2 le_rfl z (subset_closure hz))
      hc1 hc2
      ((holderOnWith_iteratedFDeriv_one_iff.1 (hHχ 1 (by norm_num))).mono subset_closure)
      ((holderOnWith_iteratedFDeriv_one_iff.1
        (holderOnWith_iteratedFDeriv_succ_iff.1 (hHχ 2 le_rfl))).mono subset_closure)
  have hD2' := holderOnWith_iteratedFDeriv_succ_iff.2 (holderOnWith_iteratedFDeriv_one_iff.2 hD2)
  obtain ⟨Nw, hNw⟩ := hw.exists_bound_iteratedFDeriv_of_holderOnWith hS hSc hSb hD2'
  -- The bounds on `φ` and its derivatives on `S`, and Leibniz's rule.
  obtain ⟨Mφ, Hφ, hMφ, hHφ⟩ :=
    hφ.exists_bound_and_holderOnWith_iteratedFDeriv_of_isCompact (k := 2) hU hα hK hSU
  have h := (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_iteratedFDeriv_comp₂ (k := 2)
    ((hφ.of_le (by norm_num)).mono (subset_closure.trans hSU)) hw hS
    (fun j hj x hx ↦ hMφ j hj x (subset_closure hx)) hNw
    (fun j hj ↦ (hHφ j hj).mono subset_closure)
    (fun j hj ↦ hw.holderOnWith_iteratedFDeriv_of_le hS hSc hj hα hNw hD2')
  exact ⟨_, by simpa using h⟩

end TauCeti
