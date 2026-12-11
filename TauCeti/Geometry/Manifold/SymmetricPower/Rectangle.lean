/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Rectangle
public import TauCeti.Geometry.Manifold.SymmetricPower.Fiber
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.Maps.Proper.Frontier
import TauCeti.Topology.Sym.Metric

/-!
# The holomorphic disc in the symmetric square of a Jordan rectangle

Let `Ω` be a bounded domain of `ℂ` whose frontier is a Jordan curve, with four distinct frontier
points `x₁`, `y₁`, `x₂`, `y₂` in cyclic order, so that `Ω` is a *rectangle* with these corners. In
Heegaard Floer homology such a rectangle, with two sides on `α`-curves and two on `β`-curves, is
the domain of a holomorphic disc in the symmetric square `Sym²(Σ)` from the generator
`{x₁, x₂}` to the generator `{y₁, y₂}`, counted by the differential of the hat complex of a nice
diagram. This file constructs that disc in the local model `Σ = ℂ`.

The construction is Lipshitz's passage from the cylindrical to the symmetric-product formulation.
The conformal double cover `u : Ω → {0 < Im z < 1}` of the strip by the rectangle
(`TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier`), branched at one
point `b`, is a proper map of the open sets, because it sends the frontier of `Ω` to the boundary
lines of the strip and the corners to its ends
(`TauCeti.isProperMap_restrict_of_mapsTo_frontier`). Its degree is two
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_eq_of_preimage_eq_singleton_of_isProperMap`):
the fibre over `u b` is `{b}`, and near `b` the nearby fibres consist of two unramified points. The
unordered fibre `z ↦ u⁻¹(z)` is then a holomorphic map from the strip to `Sym² ℂ`
(`TauCeti.exists_contMDiffOn_sym_mem_iff`, built on
`TauCeti.RiemannSurface.FiniteHolomorphicMap.fiberSym`).

## Main results

* `TauCeti.exists_contMDiffOn_sym_two_of_isJordanCurve_frontier`: there is a holomorphic map `v`
  from the strip `0 < Im z < 1` to `Sym² ℂ`, with its elementary-symmetric complex structure, whose
  points lie in `Ω`, such that every point of `Ω` lies in `v z` for exactly one `z`, the points of
  `Ω` lying in `v z` for `z` in a compact subset of the strip form a compact subset of `Ω` (so as
  `w` approaches the frontier of `Ω`, the `z` with `w ∈ v z` leaves every compact subset of the
  strip), `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`, and `v` meets
  the diagonal of `Sym² ℂ` exactly once, at a double point `{b, b}`.

The proof that `v` converges at the ends counts the points of `v z` near each corner with a
continuous function equal to `1` near `x₁` and to `0` near `x₂`. For `Re z` very negative both
points of `v z` lie near `{x₁, x₂}`, and this count is a continuous function of `z` with values in
`{0, 1, 2}`, hence constant; points of `Ω` close to `x₁` and close to `x₂` show that the constant is
`1` (`TauCeti.exists_mem_ball_eq_pair`).

Which two sides of the rectangle carry the two boundary lines of the strip, the continuous
extension of `v` to the closed strip with boundary on the tori `T_α` and `T_β`, and the
uniqueness of `v` up to translation are not addressed here.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004), 1027--1158.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. 10 (2006),
  955--1097, §13.
* S. Sarkar and J. Wang, *An algorithmic way to compute Heegaard Floer homologies*, Ann. of Math.
  171 (2010), 1213--1236.
-/

public noncomputable section

open Complex Filter Function Metric Set Topology

open scoped Manifold ContDiff ComplexConjugate

namespace TauCeti

/-! ### The unordered fibres near an end of the strip -/

/-- Let `u` be continuous on the closure of a bounded set `Ω` away from four points, with
`Re u → ∞` at `q₁` and `q₂`. Then the points of `Ω` at which `Re u` is very negative lie within
`r` of `p₁` or of `p₂`. -/
private theorem exists_forall_re_lt_mem_union_ball {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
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
a bounded domain `Ω` to the strip tend to the corners `p₁` and `p₂` at which `Re u → -∞`. -/
private theorem tendsto_comap_re_atBot_of_mem_iff {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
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

/-- The end `Re z → ∞` of the strip, from the end `Re z → -∞` by the reflection `z ↦ -conj z`,
which preserves the strip and exchanges its ends. -/
private theorem tendsto_comap_re_atTop_of_mem_iff {Ω : Set ℂ} (hΩb : Bornology.IsBounded Ω)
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

/-! ### The holomorphic disc of a rectangle -/

/-- The corners of `Ω` are frontier points, so they avoid the open set `Ω`. A map sending the rest
of the frontier to the boundary lines of the strip sends it outside the open strip, and a map whose
real part tends to `±∞` at the corners tends to infinity there. -/
private theorem disjoint_and_mapsTo_compl_and_tendsto_cocompact {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω) (hy₁ : y₁ ∈ frontier Ω)
    (hy₂ : y₂ ∈ frontier Ω) {u : ℂ → ℂ}
    (hufr : MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im = 0 ∨ z.im = 1})
    (hx₁u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₁) (comap re atBot))
    (hx₂u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₂) (comap re atBot))
    (hy₁u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₁) (comap re atTop))
    (hy₂u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₂) (comap re atTop)) :
    Disjoint Ω {x₁, y₁, x₂, y₂} ∧
      MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im ∈ Ioo 0 1}ᶜ ∧
      ∀ p ∈ ({x₁, y₁, x₂, y₂} : Set ℂ),
        Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] p) (cocompact ℂ) := by
  have hcoc (l : Filter ℝ) (hl : l ≤ cocompact ℝ) : comap re l ≤ cocompact ℂ := fun s hs => by
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
    exact mem_comap.2 ⟨_, hl (hK.image continuous_re).compl_mem_cocompact,
      fun z hz => hKs fun hzK => hz ⟨z, hzK, rfl⟩⟩
  refine ⟨disjoint_left.2 fun w hw hwC => notMem_empty w (hΩo.inter_frontier_eq.subset ⟨hw, ?_⟩),
    fun w hw => ?_, fun p hp => ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hwC
    rcases hwC with rfl | rfl | rfl | rfl
    exacts [hx₁, hy₁, hx₂, hy₂]
  · rcases hufr hw with h | h <;> simp [h]
  · simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [hx₁u.mono_right (hcoc _ atBot_le_cocompact),
      hy₁u.mono_right (hcoc _ atTop_le_cocompact), hx₂u.mono_right (hcoc _ atBot_le_cocompact),
      hy₂u.mono_right (hcoc _ atTop_le_cocompact)]

/-- **The holomorphic disc in `Sym² ℂ` with a Jordan rectangle as its domain.** Let `Ω` be a
bounded domain whose frontier is a Jordan curve, with frontier points `x₁`, `y₁`, `x₂`, `y₂` in
cyclic order: `x₁` and `x₂` separate `y₁` from `y₂` on the frontier. There is a map `v` from the
strip `0 < Im z < 1` to the symmetric square `Sym² ℂ`, holomorphic for its elementary-symmetric
complex structure, such that

* the points of every `v z` lie in `Ω`, and every point of `Ω` lies in `v z` for exactly one `z`:
  the domain of `v` is `Ω`, with multiplicity one;
* the points of `Ω` lying in `v z` for `z` in a compact subset of the strip form a compact subset
  of `Ω`, so as `w` approaches the frontier of `Ω`, the `z` with `w ∈ v z` leaves every compact
  subset of the strip;
* `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`;
* `v` meets the diagonal of `Sym² ℂ` at exactly one point of the strip, where its value is a
  double point `{b, b}` of `Ω`.

Here `v z` is the fibre over `z` of the conformal double cover of the strip by `Ω`. -/
theorem exists_contMDiffOn_sym_two_of_isJordanCurve_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    (hy₁ : y₁ ∈ frontier Ω \ {x₁, x₂}) (hy₂ : y₂ ∈ frontier Ω \ {x₁, x₂})
    (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
    ∃ v : ℂ → Sym ℂ 2, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w ∈ v z, w ∈ Ω) ∧
      (∀ w ∈ Ω, ∃! z, z.im ∈ Ioo 0 1 ∧ w ∈ v z) ∧
      (∀ K ⊆ {z : ℂ | z.im ∈ Ioo 0 1}, IsCompact K →
        IsCompact {w | w ∈ Ω ∧ ∃ z ∈ K, w ∈ v z}) ∧
      Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (x₁ ::ₛ x₂ ::ₛ .nil)) ∧
      Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (y₁ ::ₛ y₂ ::ₛ .nil)) ∧
      ∃ ζ, ζ.im ∈ Ioo 0 1 ∧ ∃ b ∈ Ω, v ζ = Sym.replicate 2 b ∧
        ∀ z, z.im ∈ Ioo 0 1 → z ≠ ζ → (v z : Multiset ℂ).Nodup := by
  obtain ⟨u, hud, huc, huΩ, hufr, hx₁u, hx₂u, hy₁u, hy₂u, b, hb, hcard⟩ :=
    exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hx₁ hx₂
      hy₁ hy₂ hsep
  set S : Set ℂ := {z | z.im ∈ Ioo 0 1}
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
  -- `u` is proper from `Ω` to the strip
  obtain ⟨hΩC, hfrS, hCu⟩ := disjoint_and_mapsTo_compl_and_tendsto_cocompact hΩo hx₁ hx₂ hy₁.1
    hy₂.1 hufr hx₁u hx₂u hy₁u hy₂u
  have hp := isProperMap_restrict_of_mapsTo_frontier hΩo hΩb.isCompact_closure hΩC huc huΩ hfrS hCu
  -- one fibre is a single point, and the others are pairs
  have hcard₁ : Ω ∩ u ⁻¹' {u b} = {b} := by
    obtain ⟨a, ha⟩ := ncard_eq_one.1 ((hcard (u b) (huΩ hb)).trans (by simp))
    -- `b` lies in the fibre over `u b`, which is `{a}`
    have hab : b = a := by
      have h : b ∈ Ω ∩ u ⁻¹' {u b} := ⟨hb, rfl⟩
      rwa [ha, mem_singleton_iff] at h
    rw [ha, hab]
  have hcard₂ (z : ℂ) (hz : z ∈ S) (hzb : z ≠ u b) : (Ω ∩ u ⁻¹' {z}).ncard = 2 :=
    (hcard z hz).trans (by simp [hzb])
  obtain ⟨v, hvc, hvu⟩ := exists_contMDiffOn_sym_mem_iff hΩo (isOpen_Ioo.preimage continuous_im)
    ⟨⟨I / 2, by norm_num [S]⟩, ((convex_Ioo 0 1).linear_preimage imLm).isPreconnected⟩ hud huΩ
    hp hb hcard₁ two_pos hcard₂
  have hx₁₂ : x₁ ≠ x₂ := by
    rintro rfl
    refine hsep (IsPreconnected.subset_connectedComponentIn ?_ hy₁ subset_rfl hy₂)
    simpa using (hΩJ.isPathConnected_sdiff_singleton x₁).isConnected.isPreconnected
  refine ⟨v, hvc, fun z hz w hw => ((hvu z hz w).1 hw).1,
    fun w hw => ⟨u w, ⟨huΩ hw, (hvu _ (huΩ hw) w).2 ⟨hw, rfl⟩⟩,
      fun z ⟨hz, hwz⟩ => ((hvu z hz w).1 hwz).2.symm⟩, fun K hKS hK => ?_,
    tendsto_comap_re_atBot_of_mem_iff hΩb (frontier_subset_closure hx₁)
      (frontier_subset_closure hx₂) hΩC hx₁₂ huc huΩ hx₁u hx₂u hy₁u hy₂u hvc.continuousOn hvu,
    tendsto_comap_re_atTop_of_mem_iff hΩb (frontier_subset_closure hy₁.1)
      (frontier_subset_closure hy₂.1) hΩC (fun h => hsep (h ▸ mem_connectedComponentIn hy₁)) huc
      huΩ hx₁u hx₂u hy₁u hy₂u hvc.continuousOn hvu,
    u b, huΩ hb, b, hb, ?_, fun z hz hzb => ?_⟩
  · -- the points over a compact subset of the strip
    have : {w | w ∈ Ω ∧ ∃ z ∈ K, w ∈ v z} = Ω ∩ u ⁻¹' K := Set.ext fun w =>
      and_congr_right fun hw => ⟨fun ⟨z, hzK, hwz⟩ =>
        mem_preimage.2 (((hvu z (hKS hzK) w).1 hwz).2 ▸ hzK),
        fun hwK => ⟨u w, hwK, (hvu _ (hKS hwK) w).2 ⟨hw, rfl⟩⟩⟩
    exact this ▸ isCompact_inter_preimage_of_mapsTo_frontier hΩo hΩb.isCompact_closure hΩC huc
      hfrS hCu hK hKS
  · -- the double point
    refine Sym.coe_injective (Multiset.eq_replicate.2 ⟨(v (u b)).property, fun c hc => ?_⟩)
    have : c ∈ Ω ∩ u ⁻¹' {u b} := (hvu _ (huΩ hb) c).1 hc
    rwa [hcard₁] at this
  · -- elsewhere the two points are distinct
    classical
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, Sym.card_coe, ← ncard_coe_finset]
    convert hcard₂ z hz hzb using 2
    ext w
    simp [hvu z hz]

end TauCeti
