/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Sym.Basic
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Sym.Metric

/-!
# Unordered fibres at the ends of the strip

Let `u` map a bounded set `Ω` of `ℂ` into the strip `0 < Im z < 1`, continuously on the closure of
`Ω` away from four points `p₁`, `q₁`, `p₂`, `q₂` of its closure, with `Re u → -∞` at `p₁` and `p₂`
and `Re u → ∞` at `q₁` and `q₂`. If `v` is a continuous map from the strip to `Sym ℂ 2` whose
value at `z` consists of the points of `Ω` over `z`, then `v z` tends to the pair `{p₁, p₂}` as
`Re z → -∞` and to `{q₁, q₂}` as `Re z → ∞`. This is how the holomorphic maps to `Sym² ℂ` given by
the unordered fibres of a double cover of the strip, as for a rectangle, converge at the ends.

## Main results

* `TauCeti.exists_forall_re_lt_mem_union_ball`: the points of `Ω` at which `Re u` is very negative
  lie near `p₁` or `p₂`.
* `TauCeti.tendsto_comap_re_atBot_of_mem_iff`: `v z` tends to `{p₁, p₂}` as `Re z → -∞`.
* `TauCeti.tendsto_comap_re_atTop_of_mem_iff`: `v z` tends to `{q₁, q₂}` as `Re z → ∞`.

The proof at `Re z → -∞` counts the points of `v z` near each corner with a continuous function
equal to `1` near `p₁` and to `0` near `p₂`. For `Re z` very negative both points of `v z` lie near
`{p₁, p₂}`, and this count is a continuous function of `z` with values in `{0, 1, 2}`, hence
constant; points of `Ω` close to `p₁` and close to `p₂` show that the constant is `1`
(`TauCeti.exists_mem_ball_eq_pair`). The end `Re z → ∞` follows by the reflection `z ↦ -conj z`,
which preserves the strip and exchanges its ends.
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

/-- Along the end `Re z → -∞` of the strip, the unordered fibres `v z = u⁻¹(z)` of a map `u` from
a bounded set `Ω` to the strip tend to the corners `p₁` and `p₂` at which `Re u → -∞`. -/
theorem tendsto_comap_re_atBot_of_mem_iff {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
    {p₁ q₁ p₂ q₂ : ℂ} (hp₁ : p₁ ∈ closure Ω) (hp₂ : p₂ ∈ closure Ω)
    (hΩC : Disjoint Ω {p₁, q₁, p₂, q₂}) (hp : p₁ ≠ p₂) {u : ℂ → ℂ}
    (hu : ContinuousOn u (closure Ω \ {p₁, q₁, p₂, q₂})) (hΩS : MapsTo u Ω {z | z.im ∈ Ioo 0 1})
    (hup₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₁) (comap re atBot))
    (hup₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₂) (comap re atBot))
    (huq₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₁) (comap re atTop))
    (huq₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₂) (comap re atTop))
    {v : ℂ → Sym ℂ 2} (hv : ContinuousOn v {z | z.im ∈ Ioo 0 1})
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) :
    Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (p₁ ::ₛ p₂ ::ₛ .nil)) := by
  set C : Set ℂ := {p₁, q₁, p₂, q₂}
  set S : Set ℂ := {z | z.im ∈ Ioo 0 1}
  replace hΩC : Ω ⊆ closure Ω \ C := fun w hw => ⟨subset_closure hw, hΩC.notMem_of_mem_left hw⟩
  rw [Sym.tendsto_nhds_iff_rel_dist_lt]
  intro ε hε
  set r := min ε (dist p₁ p₂ / 3)
  have hr : 0 < r := lt_min hε (div_pos (dist_pos.2 hp) three_pos)
  obtain ⟨R, hfar⟩ := exists_forall_re_lt_mem_union_ball hΩb hΩC hu huq₁ huq₂ hr
  -- over the far end `D` of the strip, every point of `v z` is near `p₁` or near `p₂`
  set D : Set ℂ := {z | z.im ∈ Ioo 0 1 ∧ z.re < R}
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
    ((convex_Ioo 0 1).linear_preimage imLm).inter ((convex_Iio R).linear_preimage reLm)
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

/-- Along the end `Re z → ∞` of the strip, the unordered fibres `v z = u⁻¹(z)` of a map `u` from
a bounded set `Ω` to the strip tend to the corners `q₁` and `q₂` at which `Re u → ∞`. This
follows from `TauCeti.tendsto_comap_re_atBot_of_mem_iff` by the reflection `z ↦ -conj z`, which
preserves the strip and exchanges its ends. -/
theorem tendsto_comap_re_atTop_of_mem_iff {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
    {p₁ q₁ p₂ q₂ : ℂ} (hq₁ : q₁ ∈ closure Ω) (hq₂ : q₂ ∈ closure Ω)
    (hΩC : Disjoint Ω {p₁, q₁, p₂, q₂}) (hq : q₁ ≠ q₂) {u : ℂ → ℂ}
    (hu : ContinuousOn u (closure Ω \ {p₁, q₁, p₂, q₂})) (hΩS : MapsTo u Ω {z | z.im ∈ Ioo 0 1})
    (hup₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₁) (comap re atBot))
    (hup₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] p₂) (comap re atBot))
    (huq₁ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₁) (comap re atTop))
    (huq₂ : Tendsto u (𝓝[closure Ω \ {p₁, q₁, p₂, q₂}] q₂) (comap re atTop))
    {v : ℂ → Sym ℂ 2} (hv : ContinuousOn v {z | z.im ∈ Ioo 0 1})
    (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) :
    Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (q₁ ::ₛ q₂ ::ₛ .nil)) := by
  set S : Set ℂ := {z | z.im ∈ Ioo 0 1}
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
    (hC ▸ hσc.comp_continuousOn hu) (hσS.comp hΩS) (hσu tendsto_neg_atTop_atBot huq₁)
    (hσu tendsto_neg_atTop_atBot huq₂) (hσu tendsto_neg_atBot_atTop hup₁)
    (hσu tendsto_neg_atBot_atTop hup₂) (hv.comp hσc.continuousOn hσS) hvu'
  simpa [Function.comp_def, hσσ] using
    hend.comp ((hσ _ _ tendsto_neg_atTop_atBot).inf (tendsto_principal_principal.2 hσS))

end TauCeti
