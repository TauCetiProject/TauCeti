/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Topology.Sym.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Sym.Metric

/-!
# Unordered fibres at the ends and on the boundary lines of the strip

Let `u` map a bounded set `Ω` of `ℂ` into a horizontal strip `{z | z.im ∈ s}` with `s` convex, such
as the open strip `0 < Im z < 1` or the closed strip `0 ≤ Im z ≤ 1`, continuously on the closure of
`Ω` away from four points `p₁`, `q₁`, `p₂`, `q₂` of its closure, with `Re u → -∞` at `p₁` and `p₂`
and `Re u → ∞` at `q₁` and `q₂`. If `v` is a continuous map from the strip to `Sym ℂ 2` whose
value at `z` consists of the points of `Ω` over `z`, then `v z` tends to the pair `{p₁, p₂}` as
`Re z → -∞` and to `{q₁, q₂}` as `Re z → ∞`. This is how the holomorphic maps to `Sym² ℂ` given by
the unordered fibres of a double cover of the strip, as for a rectangle, converge at the ends.

Such a map `v` also extends continuously to the boundary lines of the strip, when the fibres over
them are pairs of distinct points. Let `u` be continuous on a set `K`, with the points of `K` over
any compact set forming a compact set and every point of `K` a limit of points of `K` over the open
strip. If `v` is continuous on the open strip and its value at every point `z` of the closed strip
consists of the points of `K` over `z`, two distinct points when `z` is on a boundary line, then `v`
is continuous on the closed strip. For a rectangle `K` is its closure with the corners removed.

## Main results

* `TauCeti.exists_forall_re_lt_mem_union_ball`: the points of `Ω` at which `Re u` is very negative
  lie near `p₁` or `p₂`.
* `TauCeti.tendsto_comap_re_atBot_of_mem_iff`: `v z` tends to `{p₁, p₂}` as `Re z → -∞`.
* `TauCeti.tendsto_comap_re_atTop_of_mem_iff`: `v z` tends to `{q₁, q₂}` as `Re z → ∞`.
* `TauCeti.continuousOn_of_mem_iff_of_nodup`: `v` is continuous on the closed strip.

The proof at `Re z → -∞` counts the points of `v z` near each corner with a continuous function
equal to `1` near `p₁` and to `0` near `p₂`. For `Re z` very negative both points of `v z` lie near
`{p₁, p₂}`, and this count is a continuous function of `z` with values in `{0, 1, 2}`, hence
constant; points of `Ω` close to `p₁` and close to `p₂` show that the constant is `1`
(`TauCeti.exists_mem_ball_eq_pair`). The end `Re z → ∞` follows by the reflection `z ↦ -conj z`,
which preserves the strip and exchanges its ends. Near a point `ζ₀` of a boundary line, with
`v ζ₀ = {a, b}`, the same count shows that over the open strip near `ζ₀` one point of `v z` lies
near `a` and the other near `b`; by compactness the points of `K` over the closed strip near `ζ₀`
lie near `a` or `b`, and passing to the limit gives one near each of them.
-/

public section

open Complex Filter Function Metric Set Topology

open scoped ComplexConjugate

namespace TauCeti

/-- Let `u` be continuous on the closure of a bounded set `Ω` away from four points, with
`Re u → ∞` at `q₁` and `q₂`. Then the points of `Ω` at which `Re u` is very negative lie within
`r` of `p₁` or of `p₂`. -/
theorem exists_forall_re_lt_mem_union_ball {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
    {p₁ q₁ p₂ q₂ : ℂ} (hΩC : Ω ⊆ closure Ω \ {p₁, q₁, p₂, q₂}) {u : ℂ → ℂ}
    (hu : ContinuousOn u (closure Ω \ {p₁, q₁, p₂, q₂}))
    (huq₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₁) (comap re atTop))
    (huq₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₂) (comap re atTop)) {r : ℝ}
    (hr : 0 < r) : ∃ R, ∀ w ∈ Ω, (u w).re < R → w ∈ ball p₁ r ∪ ball p₂ r := by
  -- near `q₁` and `q₂` the real part of `u` is positive
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ :=
    Metric.mem_nhdsWithin_iff.1 (huq₁ (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))))
  obtain ⟨δ₂, hδ₂, hδ₂u⟩ :=
    Metric.mem_nhdsWithin_iff.1 (huq₂ (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))))
  -- away from the four corners the real part of `u` is bounded below
  set K := closure Ω \ (ball p₁ r ∪ ball p₂ r ∪ ball q₁ δ₁ ∪ ball q₂ δ₂)
  have hKC : K ⊆ closure Ω \ {p₁, q₁, p₂, q₂} := by
    rintro w ⟨hw, hwB⟩
    refine ⟨hw, fun hwC => hwB ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hwC
    rcases hwC with rfl | rfl | rfl | rfl <;> simp [hr, hδ₁, hδ₂]
  obtain ⟨M, hM⟩ := ((hΩb.isCompact_closure.diff (((isOpen_ball.union isOpen_ball).union
    isOpen_ball).union isOpen_ball)).image_of_continuousOn
    (continuous_re.comp_continuousOn (hu.mono hKC))).isBounded.bddBelow
  refine ⟨min M 0, fun w hw hwR => ?_⟩
  by_contra hwB
  have hpos (q : ℂ) (δ : ℝ)
      (hδu : ball q δ ∩ (closure Ω \ {p₁, q₁, p₂, q₂}) ⊆ u ⁻¹' (re ⁻¹' Ioi 0)) :
      w ∉ ball q δ := fun hwq => by
    have : 0 < (u w).re := hδu ⟨hwq, hΩC hw⟩
    linarith [min_le_right M 0]
  have hwK : w ∈ K := ⟨subset_closure hw, by
    simp only [mem_union, not_or] at hwB ⊢
    exact ⟨⟨hwB, hpos q₁ δ₁ hδ₁u⟩, hpos q₂ δ₂ hδ₂u⟩⟩
  have hMw : M ≤ (u w).re := hM ⟨w, hwK, rfl⟩
  linarith [min_le_left M 0]

/-- Along the end `Re z → -∞` of a horizontal strip `{z | z.im ∈ s}`, `s` convex, such as the
open strip `0 < Im z < 1` or the closed strip `0 ≤ Im z ≤ 1`, the unordered fibres `v z = u⁻¹(z)`
of a map `u` from a bounded set `Ω` to the strip tend to the corners `p₁` and `p₂` at which
`Re u → -∞`. -/
theorem tendsto_comap_re_atBot_of_mem_iff {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
    {p₁ q₁ p₂ q₂ : ℂ} (hp₁ : p₁ ∈ closure Ω) (hp₂ : p₂ ∈ closure Ω)
    (hΩC : Disjoint Ω {p₁, q₁, p₂, q₂}) (hp : p₁ ≠ p₂) {u : ℂ → ℂ}
    (hu : ContinuousOn u (closure Ω \ {p₁, q₁, p₂, q₂})) {s : Set ℝ} (hs : Convex ℝ s)
    (hΩS : MapsTo u Ω {z | z.im ∈ s})
    (hup₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₁) (comap re atBot))
    (hup₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₂) (comap re atBot))
    (huq₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₁) (comap re atTop))
    (huq₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₂) (comap re atTop))
    {v : ℂ → Sym ℂ 2} (hv : ContinuousOn v {z | z.im ∈ s})
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ s}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) :
    Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ s}) (𝓝 (p₁ ::ₛ p₂ ::ₛ .nil)) := by
  set C : Set ℂ := {p₁, q₁, p₂, q₂}
  set S : Set ℂ := {z | z.im ∈ s}
  replace hΩC : Ω ⊆ closure Ω \ C := fun w hw => ⟨subset_closure hw, hΩC.notMem_of_mem_left hw⟩
  rw [Sym.tendsto_nhds_iff_rel_dist_lt]
  intro ε hε
  set r := min ε (dist p₁ p₂ / 3)
  have hr : 0 < r := lt_min hε (div_pos (dist_pos.2 hp) three_pos)
  obtain ⟨R, hfar⟩ := exists_forall_re_lt_mem_union_ball hΩb hΩC hu huq₁ huq₂ hr
  -- over the far end `D` of the strip, every point of `v z` is near `p₁` or near `p₂`
  set D : Set ℂ := {z | z.im ∈ s ∧ z.re < R}
  have hDS : D ⊆ S := fun z hz => hz.1
  have hvD : ∀ z ∈ D, ∀ w ∈ v z, w ∈ ball p₁ r ∪ ball p₂ r := fun z hz w hw => by
    obtain ⟨hwΩ, rfl⟩ := (hvu z (hDS hz) w).1 hw
    exact hfar w hwΩ hz.2
  -- and there are points of `Ω` near `p₁` and near `p₂` over `D`
  have hnear (p : ℂ) (hpΩ : p ∈ closure Ω)
      (hup : Tendsto u (𝓝[closure Ω \ C] p) (comap re atBot)) :
      ∃ w ∈ ball p r, w ∈ v (u w) ∧ u w ∈ D := by
    have : (𝓝[Ω] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpΩ
    obtain ⟨w, ⟨hwΩ, hwr⟩, hwR⟩ := (Eventually.and (Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)))
      ((hup.mono_left (nhdsWithin_mono p hΩC)) (preimage_mem_comap (Iio_mem_atBot R)))).exists
    exact ⟨w, hwr, (hvu _ (hΩS hwΩ) w).2 ⟨hwΩ, rfl⟩, hΩS hwΩ, hwR⟩
  obtain ⟨w₁, hw₁r, hw₁, hz₁⟩ := hnear p₁ hp₁ hup₁
  obtain ⟨w₂, hw₂r, hw₂, hz₂⟩ := hnear p₂ hp₂ hup₂
  have hDc : Convex ℝ D :=
    (hs.linear_preimage imLm).inter ((convex_Iio R).linear_preimage reLm)
  have hpair := exists_mem_ball_eq_pair hDc.isPreconnected (hv.mono hDS)
    (by linarith [min_le_right ε (dist p₁ p₂ / 3), dist_pos.2 hp]) hvD hz₁ hz₂ hw₁ hw₁r hw₂ hw₂r
  -- so one point of `v z` is near `p₁` and the other near `p₂`
  have hD : D ∈ comap re atBot ⊓ 𝓟 S :=
    inter_mem_inf (preimage_mem_comap (Iio_mem_atBot R)) (mem_principal_self S) |>
      mem_of_superset <| fun z hz => ⟨hz.2, hz.1⟩
  filter_upwards [hD] with z hz
  obtain ⟨a, ha, b, hb, hab⟩ := hpair z hz
  rw [mem_ball, dist_comm] at ha hb
  simp only [hab, Sym.coe_cons, Sym.coe_nil, Multiset.insert_eq_cons]
  exact .cons (ha.trans_le (min_le_left _ _)) (.cons (hb.trans_le (min_le_left _ _)) .zero)

/-- Along the end `Re z → ∞` of a horizontal strip `{z | z.im ∈ s}`, `s` convex, the unordered
fibres `v z = u⁻¹(z)` of a map `u` from a bounded set `Ω` to the strip tend to the corners `q₁`
and `q₂` at which `Re u → ∞`. This follows from `TauCeti.tendsto_comap_re_atBot_of_mem_iff` by the
reflection `z ↦ -conj z`, which preserves the strip and exchanges its ends. -/
theorem tendsto_comap_re_atTop_of_mem_iff {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
    {p₁ q₁ p₂ q₂ : ℂ} (hq₁ : q₁ ∈ closure Ω) (hq₂ : q₂ ∈ closure Ω)
    (hΩC : Disjoint Ω {p₁, q₁, p₂, q₂}) (hq : q₁ ≠ q₂) {u : ℂ → ℂ}
    (hu : ContinuousOn u (closure Ω \ {p₁, q₁, p₂, q₂})) {s : Set ℝ} (hs : Convex ℝ s)
    (hΩS : MapsTo u Ω {z | z.im ∈ s})
    (hup₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₁) (comap re atBot))
    (hup₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₂) (comap re atBot))
    (huq₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₁) (comap re atTop))
    (huq₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₂) (comap re atTop))
    {v : ℂ → Sym ℂ 2} (hv : ContinuousOn v {z | z.im ∈ s})
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ s}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) :
    Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ s}) (𝓝 (q₁ ::ₛ q₂ ::ₛ .nil)) := by
  set S : Set ℂ := {z | z.im ∈ s}
  set σ : ℂ → ℂ := fun z => -conj z
  have hσc : Continuous σ := continuous_conj.neg
  have hσσ (z : ℂ) : σ (σ z) = z := by simp [σ]
  have hσS : MapsTo σ S S := fun z hz => by simpa [S, σ] using hz
  have hσ (l l' : Filter ℝ) (h : Tendsto Neg.neg l l') : Tendsto σ (comap re l) (comap re l') :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def, σ] using h.comp tendsto_comap)
  have hC : ({q₁, p₁, q₂, p₂} : Set ℂ) = {p₁, q₁, p₂, q₂} := by
    ext
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hσu {p : ℂ} {l l' : Filter ℝ} (h : Tendsto Neg.neg l l')
      (hp : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p) (comap re l)) :
      Tendsto (σ ∘ u) (𝓝[closure Ω \ {q₁, p₁, q₂, p₂}] p) (comap re l') :=
    hC ▸ (hσ l l' h).comp hp
  have hvu' (z : ℂ) (hz : z ∈ S) (w : ℂ) : w ∈ (v ∘ σ) z ↔ w ∈ Ω ∧ (σ ∘ u) w = z := by
    rw [comp_apply, hvu _ (hσS hz), comp_apply]
    constructor <;> rintro ⟨hw, h⟩ <;> refine ⟨hw, ?_⟩
    · rw [h, hσσ]
    · rw [← h, hσσ]
  have hend := tendsto_comap_re_atBot_of_mem_iff hΩb hq₁ hq₂ (hC ▸ hΩC) hq
    (hC ▸ hσc.comp_continuousOn hu) hs (hσS.comp hΩS) (hσu tendsto_neg_atTop_atBot huq₁)
    (hσu tendsto_neg_atTop_atBot huq₂) (hσu tendsto_neg_atBot_atTop hup₁)
    (hσu tendsto_neg_atBot_atTop hup₂) (hv.comp hσc.continuousOn hσS) hvu'
  simpa [Function.comp_def, hσσ] using
    hend.comp ((hσ _ _ tendsto_neg_atTop_atBot).inf (tendsto_principal_principal.2 hσS))

/-! ### Up to the boundary lines -/

/-- If `u` is continuous on `K` and the points of `K` over any compact set form a compact set, and
the points of `K` over `ζ₀` lie in an open set `U`, then so do the points of `K` over a ball around
`ζ₀`: the restriction of `u` to `K` is proper, hence closed. -/
private theorem exists_pos_forall_dist_lt_mem {K U : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u K)
    (hK : ∀ L, IsCompact L → IsCompact (K ∩ u ⁻¹' L)) (hU : IsOpen U) {ζ₀ : ℂ}
    (hζ₀ : ∀ w ∈ K, u w = ζ₀ → w ∈ U) :
    ∃ δ > 0, ∀ w ∈ K, dist (u w) ζ₀ < δ → w ∈ U := by
  have hp : IsProperMap (u ∘ ((↑) : K → ℂ)) := isProperMap_iff_isCompact_preimage.2
    ⟨hu.comp_continuous continuous_subtypeVal Subtype.property, fun L hL => by
      rw [Subtype.isCompact_iff, preimage_comp, Subtype.image_preimage_coe]
      exact hK L hL⟩
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (hp.isClosedMap.eventually_nhds_fiber (p := fun w : K => (w : ℂ) ∈ U) ζ₀ fun w hw =>
      (hU.preimage continuous_subtypeVal).mem_nhds (hζ₀ w w.property hw))
  exact ⟨δ, hδ, fun w hwK hw => h hw ⟨w, hwK⟩ rfl⟩

/-- A point `z` of the closed strip `0 ≤ Im z ≤ 1` is a limit of points of the open strip in any
ball containing it: move `z` vertically towards the line `Im w = 1 / 2`. -/
private theorem mem_closure_inter_ball {z ζ₀ : ℂ} {δ : ℝ} (hz : z.im ∈ Icc (0 : ℝ) 1)
    (hzδ : z ∈ ball ζ₀ δ) : z ∈ closure ({w : ℂ | w.im ∈ Ioo 0 1} ∩ ball ζ₀ δ) := by
  set g : ℝ → ℂ := fun t => z + (t * (1 / 2 - z.im) : ℝ) * I
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = z := by simp [g]
  have hgz : Tendsto g (𝓝[>] 0) (𝓝 z) := hg0 ▸ (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hgz ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ)),
    hgz.eventually (isOpen_ball.mem_nhds hzδ)] with t ht htδ
  refine ⟨?_, htδ⟩
  have him : (g t).im = (1 - t) * z.im + t / 2 := by simp [g]; ring
  simp only [mem_ofPred_eq, him, mem_Ioo]
  constructor <;> nlinarith [ht.1, ht.2, hz.1, hz.2]

/-- A point `c` of `K` is a limit of points of `K` over the open strip, so for every `δ, r > 0` some
`v z`, with `z` in the open strip within `δ` of `u c`, has a point within `r` of `c`. -/
private theorem exists_mem_inter_ball_mem_ball {K : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u K)
    (hKS : K ⊆ closure (K ∩ u ⁻¹' {z | z.im ∈ Ioo 0 1})) {v : ℂ → Sym ℂ 2}
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w, w ∈ v z ↔ w ∈ K ∧ u w = z) {c : ℂ} (hcK : c ∈ K)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ z ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∩ ball (u c) δ, ∃ w ∈ v z, w ∈ ball c r := by
  obtain ⟨ρ, hρ, hρu⟩ := Metric.continuousWithinAt_iff.1 (hu c hcK) δ hδ
  obtain ⟨w, ⟨hwK, hwS⟩, hwc⟩ := Metric.mem_closure_iff.1 (hKS hcK) (min ρ r) (lt_min hρ hr)
  rw [dist_comm] at hwc
  exact ⟨u w, ⟨hwS, hρu hwK (hwc.trans_le (min_le_left _ _))⟩, w,
    (hvu _ (Ioo_subset_Icc_self hwS) w).2 ⟨hwK, rfl⟩, hwc.trans_le (min_le_right _ _)⟩

/-- Passing to the limit: if over every point of the open strip within `δ` of `ζ₀` some point of
`v z` is within `r` of `c`, then over every point `z` of the closed strip within `δ` of `ζ₀` some
point of `K` over `z` is within distance `r` of `c`, since the points of `K` over a compact set form
a compact set. -/
private theorem exists_mem_closedBall_of_forall_inter_ball {K : Set ℂ} {u : ℂ → ℂ}
    (hu : ContinuousOn u K) (hK : ∀ L, IsCompact L → IsCompact (K ∩ u ⁻¹' L))
    {v : ℂ → Sym ℂ 2} (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w, w ∈ v z ↔ w ∈ K ∧ u w = z)
    {ζ₀ c : ℂ} {δ r : ℝ}
    (hD : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∩ ball ζ₀ δ, ∃ w ∈ v z, w ∈ ball c r) {z : ℂ}
    (hz : z.im ∈ Icc 0 1) (hzδ : z ∈ ball ζ₀ δ) : ∃ w ∈ K, u w = z ∧ w ∈ closedBall c r := by
  set G := (K ∩ u ⁻¹' closedBall ζ₀ δ) ∩ closedBall c r
  have hG : IsClosed (u '' G) := (((hK _ (isCompact_closedBall _ _)).inter_right
    isClosed_closedBall).image_of_continuousOn (hu.mono fun w hw => hw.1.1)).isClosed
  have hDG : {z : ℂ | z.im ∈ Ioo 0 1} ∩ ball ζ₀ δ ⊆ u '' G := fun z' hz' => by
    obtain ⟨w, hw, hwc⟩ := hD z' hz'
    obtain ⟨hwK, rfl⟩ := (hvu _ (Ioo_subset_Icc_self hz'.1) w).1 hw
    exact ⟨w, ⟨⟨hwK, mem_closedBall.2 (mem_ball.1 hz'.2).le⟩, ball_subset_closedBall hwc⟩, rfl⟩
  obtain ⟨w, ⟨⟨hwK, -⟩, hwc⟩, rfl⟩ := closure_minimal hDG hG (mem_closure_inter_ball hz hzδ)
  exact ⟨w, hwK, rfl, hwc⟩

/-- Continuity of `v` within the closed strip at a point `ζ₀` over which `v` is a pair of distinct
points `a` and `b`: the points of `K` over points near `ζ₀` lie near `a` or `b`, by compactness;
over the open strip there is one near each, by `TauCeti.exists_mem_ball_eq_pair`, and passing to the
limit gives one near each over the closed strip. -/
private theorem continuousWithinAt_of_coe_eq_pair {K : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u K)
    (hK : ∀ L, IsCompact L → IsCompact (K ∩ u ⁻¹' L))
    (hKS : K ⊆ closure (K ∩ u ⁻¹' {z | z.im ∈ Ioo 0 1})) {v : ℂ → Sym ℂ 2}
    (hv : ContinuousOn v {z | z.im ∈ Ioo 0 1})
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w, w ∈ v z ↔ w ∈ K ∧ u w = z) {ζ₀ a b : ℂ}
    (hζ₀ : ζ₀.im ∈ Icc 0 1) (hab : (v ζ₀ : Multiset ℂ) = {a, b}) (hne : a ≠ b) :
    ContinuousWithinAt v {z | z.im ∈ Icc 0 1} ζ₀ := by
  have hfib (w : ℂ) : w ∈ K ∧ u w = ζ₀ ↔ w = a ∨ w = b := by
    rw [← hvu ζ₀ hζ₀, ← Sym.mem_coe, hab]
    simp
  rw [ContinuousWithinAt, Sym.tendsto_nhds_iff_rel_dist_lt]
  intro ε hε
  set r := min ε (dist a b / 3)
  have hr : 0 < r := lt_min hε (div_pos (dist_pos.2 hne) three_pos)
  have hsep {c c' w : ℂ} (hcc' : dist c c' = dist a b) (hwc : dist w c ≤ r) :
      w ∉ ball c' r := fun hwc' => by
    have := dist_triangle_left c c' w
    rw [mem_ball] at hwc'
    linarith [min_le_right ε (dist a b / 3)]
  -- over a ball around `ζ₀`, the points of `K` lie near `a` or near `b`
  obtain ⟨δ, hδ, hnear⟩ := exists_pos_forall_dist_lt_mem (U := ball a r ∪ ball b r) hu hK
    (isOpen_ball.union isOpen_ball) fun w hwK hw => by
      rcases (hfib w).1 ⟨hwK, hw⟩ with rfl | rfl
      exacts [.inl (mem_ball_self hr), .inr (mem_ball_self hr)]
  -- over the open strip near `ζ₀` there is one point near `a` and one near `b`
  obtain ⟨haK, hau⟩ := (hfib a).2 (.inl rfl)
  obtain ⟨hbK, hbu⟩ := (hfib b).2 (.inr rfl)
  obtain ⟨z₁, hz₁, w₁, hw₁, hw₁r⟩ := hau ▸ exists_mem_inter_ball_mem_ball hu hKS hvu haK hδ hr
  obtain ⟨z₂, hz₂, w₂, hw₂, hw₂r⟩ := hbu ▸ exists_mem_inter_ball_mem_ball hu hKS hvu hbK hδ hr
  have hpair := exists_mem_ball_eq_pair
    (((convex_Ioo 0 1).linear_preimage imLm).inter (convex_ball ζ₀ δ)).isPreconnected
    (hv.mono inter_subset_left) (by linarith [min_le_right ε (dist a b / 3)])
    (fun z hz w hw => by
      obtain ⟨hwK, rfl⟩ := (hvu z (Ioo_subset_Icc_self hz.1) w).1 hw
      exact hnear w hwK hz.2) hz₁ hz₂ hw₁ hw₁r hw₂ hw₂r
  -- passing to the limit, over the closed strip near `ζ₀` there is a point near each of them
  have hside {z : ℂ} (hz : z.im ∈ Icc 0 1) (hzδ : z ∈ ball ζ₀ δ) {c c' : ℂ}
      (hcc' : dist c c' = dist a b) (hU : ∀ w, w ∈ ball a r ∪ ball b r → w ∈ ball c r ∪ ball c' r)
      (hD : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∩ ball ζ₀ δ, ∃ w ∈ v z, w ∈ ball c r) :
      ∃ w ∈ v z, dist c w < r := by
    obtain ⟨w, hwK, rfl, hwc⟩ := exists_mem_closedBall_of_forall_inter_ball hu hK hvu hD hz hzδ
    refine ⟨w, (hvu _ hz w).2 ⟨hwK, rfl⟩, ?_⟩
    rw [dist_comm, ← mem_ball]
    exact (hU w (hnear w hwK hzδ)).resolve_right (hsep hcc' (mem_closedBall.1 hwc))
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds ζ₀ hδ)] with z ⟨hz, hzδ⟩
  obtain ⟨wa, hwa, hwar⟩ := hside hz hzδ rfl (fun _ h => h) fun z hz => by
    obtain ⟨a', ha', b', -, h⟩ := hpair z hz
    exact ⟨a', by rw [← Sym.mem_coe, h]; simp, ha'⟩
  obtain ⟨wb, hwb, hwbr⟩ := hside hz hzδ (dist_comm b a) (fun _ h => h.symm) fun z hz => by
    obtain ⟨a', -, b', hb', h⟩ := hpair z hz
    exact ⟨b', by rw [← Sym.mem_coe, h]; simp, hb'⟩
  rw [hab]
  refine Sym.rel_dist_lt_pair_of_mem hwa hwb (fun h => ?_) (hwar.trans_le (min_le_left _ _))
    (hwbr.trans_le (min_le_left _ _))
  subst h
  linarith [dist_triangle_right a b wa, min_le_right ε (dist a b / 3), dist_pos.2 hne]

/-- **Unordered fibres up to the boundary lines of the strip.** Let `u` be continuous on a set
`K` of the plane, with the points of `K` over any compact set forming a compact set, and every
point of `K` a limit of points of `K` sent into the open strip `0 < Im z < 1`. Let `v` be a map to
`Sym ℂ 2`, continuous on the open strip, such that for every `z` in the closed strip
`0 ≤ Im z ≤ 1` the points of `v z` are those of `K` over `z`, and such that over the boundary lines
the two points of `v z` are distinct. Then `v` is continuous on the closed strip. -/
theorem continuousOn_of_mem_iff_of_nodup {K : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u K)
    (hK : ∀ L, IsCompact L → IsCompact (K ∩ u ⁻¹' L))
    (hKS : K ⊆ closure (K ∩ u ⁻¹' {z | z.im ∈ Ioo 0 1})) {v : ℂ → Sym ℂ 2}
    (hv : ContinuousOn v {z | z.im ∈ Ioo 0 1})
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w, w ∈ v z ↔ w ∈ K ∧ u w = z)
    (hnd : ∀ z : ℂ, z.im = 0 ∨ z.im = 1 → (v z : Multiset ℂ).Nodup) :
    ContinuousOn v {z | z.im ∈ Icc 0 1} := by
  intro ζ₀ hζ₀
  by_cases hS : ζ₀.im ∈ Ioo 0 1
  · exact (hv.continuousAt ((isOpen_Ioo.preimage continuous_im).mem_nhds hS)).continuousWithinAt
  -- on a boundary line `v ζ₀` is a pair of distinct points `a` and `b` of `K`
  have hbd : ζ₀.im = 0 ∨ ζ₀.im = 1 := by
    simpa using (Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨hζ₀, hS⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : ℂ, (v ζ₀ : Multiset ℂ) = {a, b} :=
    Multiset.card_eq_two.1 (v ζ₀).property
  exact continuousWithinAt_of_coe_eq_pair hu hK hKS hv hvu hζ₀ hab
    (by simpa [hab] using hnd ζ₀ hbd)

end TauCeti
