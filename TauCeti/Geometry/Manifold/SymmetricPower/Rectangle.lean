/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Rectangle
public import TauCeti.Geometry.Manifold.SymmetricPower.Fiber
import TauCeti.Analysis.Complex.StripEnd
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.Maps.Proper.Frontier

/-!
# The holomorphic map to the symmetric square of `ℂ` with a Jordan rectangle as domain

Let `Ω` be a bounded domain of `ℂ` whose frontier is a Jordan curve, with four distinct frontier
points `x₁`, `y₁`, `x₂`, `y₂` in cyclic order, so that `Ω` is a *rectangle* with these corners. In
Heegaard Floer homology such a rectangle, with two sides on `α`-curves and two on `β`-curves, is
the domain of a holomorphic disc in the symmetric square `Sym²(Σ)` from the generator
`{x₁, x₂}` to the generator `{y₁, y₂}`, counted by the differential of the hat complex of a nice
diagram. In the local model `Σ = ℂ`, this file constructs the holomorphic map from the open strip
to `Sym² ℂ` underlying that disc: its interior, with its asymptotics at the ends of the strip.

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
`TauCeti.RiemannSurface.FiniteHolomorphicMap.fiberSym`), and it converges at the ends of the strip
to the pairs of corners (`TauCeti.tendsto_comap_re_atBot_of_mem_iff` and
`TauCeti.tendsto_comap_re_atTop_of_mem_iff`).

## Main results

* `TauCeti.exists_contMDiffOn_sym_two_of_mapsTo_strip`: for a holomorphic double cover `u` of the
  strip `0 < Im z < 1` by a bounded open set `Ω`, branched at one point `b`, sending the frontier
  away from four corners to the boundary lines of the strip and the corners `x₁`, `x₂` and `y₁`,
  `y₂` to its two ends, there is a holomorphic map `v` from the strip to `Sym² ℂ`, with its
  elementary-symmetric complex structure, with `v z` the fibre of `u` over `z`, such that the
  points of `Ω` over a compact subset of the strip form a compact subset of `Ω`, `v z` tends to
  `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`, and `v` meets the diagonal of
  `Sym² ℂ` only at `u b`, where it is the double point `{b, b}`.
* `TauCeti.exists_contMDiffOn_sym_two_of_isJordanCurve_frontier`: for a Jordan rectangle `Ω`, the
  conformal double cover `u` of the strip by `Ω` and such a map `v`.

Which two sides of the rectangle carry the two boundary lines of the strip is settled for the
double cover `u` in `TauCeti.exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier`.
The double cover `u` is unique up to translation among strip maps of `Ω` with the same side
labelling and the same negative corner (`TauCeti.exists_eqOn_add_of_mapsTo_frontier_diff`). The
continuous extension of `v` to the closed strip with boundary on the tori `T_α` and `T_β`, and the
uniqueness of `v` up to translation among discs of its class, are not addressed here.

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
  have hcoc (l : Filter ℝ) (hl : l ≤ cocompact ℝ) : comap re l ≤ cocompact ℂ :=
    (comap_mono hl).trans (comap_cocompact_le continuous_re)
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

/-- **The holomorphic map to `Sym² ℂ` given by a double cover of the strip.** Let `Ω` be a bounded
open set with frontier points `x₁ ≠ x₂` and `y₁ ≠ y₂`, and let `u` be a holomorphic map from `Ω` to
the strip `0 < Im z < 1`, continuous on the closure of `Ω` away from these four points, sending the
rest of the frontier to the boundary lines of the strip, with `Re u → -∞` at `x₁` and `x₂` and
`Re u → ∞` at `y₁` and `y₂`, whose fibres are pairs except for the single point `b`. There is a map
`v` from the strip to the symmetric square `Sym² ℂ`, holomorphic for its elementary-symmetric
complex structure, such that

* `v z` is the fibre of `u` over `z`;
* the points of `Ω` over a compact subset of the strip form a compact subset of `Ω`;
* `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`;
* `v` meets the diagonal of `Sym² ℂ` only at `u b`, where its value is the double point `{b, b}`.

The conformal double cover of the strip by a Jordan rectangle has these properties
(`TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier`). -/
theorem exists_contMDiffOn_sym_two_of_mapsTo_strip {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω)
    (hx₂ : x₂ ∈ frontier Ω) (hy₁ : y₁ ∈ frontier Ω) (hy₂ : y₂ ∈ frontier Ω) (hx : x₁ ≠ x₂)
    (hy : y₁ ≠ y₂) {u : ℂ → ℂ} (hud : DifferentiableOn ℂ u Ω)
    (huc : ContinuousOn u (closure Ω \ {x₁, y₁, x₂, y₂})) (huΩ : MapsTo u Ω {z | z.im ∈ Ioo 0 1})
    (hufr : MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im = 0 ∨ z.im = 1})
    (hx₁u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₁) (comap re atBot))
    (hx₂u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₂) (comap re atBot))
    (hy₁u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₁) (comap re atTop))
    (hy₂u : Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₂) (comap re atTop)) {b : ℂ} (hb : b ∈ Ω)
    (hcard : ∀ ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1},
      (Ω ∩ u ⁻¹' {ζ}).ncard = if ζ = u b then 1 else 2) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
    ∃ v : ℂ → Sym ℂ 2, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) ∧
      (∀ K ⊆ {z : ℂ | z.im ∈ Ioo 0 1}, IsCompact K → IsCompact (Ω ∩ u ⁻¹' K)) ∧
      Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (x₁ ::ₛ x₂ ::ₛ .nil)) ∧
      Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (y₁ ::ₛ y₂ ::ₛ .nil)) ∧
      v (u b) = Sym.replicate 2 b ∧
      ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, z ≠ u b → (v z : Multiset ℂ).Nodup := by
  set S : Set ℂ := {z | z.im ∈ Ioo 0 1}
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
  -- `u` is proper from `Ω` to the strip
  obtain ⟨hΩC, hfrS, hCu⟩ := disjoint_and_mapsTo_compl_and_tendsto_cocompact hΩo hx₁ hx₂ hy₁
    hy₂ hufr hx₁u hx₂u hy₁u hy₂u
  have hp := isProperMap_restrict_of_mapsTo_frontier hΩo hΩb.isCompact_closure hΩC huc huΩ hfrS hCu
  -- one fibre is a single point, and the others are pairs
  have hcard₁ : Ω ∩ u ⁻¹' {u b} = {b} := by
    obtain ⟨a, ha⟩ := ncard_eq_one.1 ((hcard (u b) (huΩ hb)).trans (ite_eq_left rfl))
    have hba : b ∈ ({a} : Set ℂ) := ha ▸ ⟨hb, rfl⟩
    rw [ha, mem_singleton_iff.1 hba]
  have hcard₂ (z : ℂ) (hz : z ∈ S) (hzb : z ≠ u b) : (Ω ∩ u ⁻¹' {z}).ncard = 2 :=
    (hcard z hz).trans (ite_eq_right hzb)
  obtain ⟨v, hvc, hvu⟩ := exists_contMDiffOn_sym_mem_iff hΩo (isOpen_Ioo.preimage continuous_im)
    ⟨⟨I / 2, by norm_num [S]⟩, ((convex_Ioo 0 1).linear_preimage imLm).isPreconnected⟩ hud huΩ
    hp hb hcard₁ two_pos hcard₂
  refine ⟨v, hvc, hvu, fun K hKS hK => isCompact_inter_preimage_of_mapsTo_frontier hΩo
      hΩb.isCompact_closure hΩC huc hfrS hCu hK hKS,
    tendsto_comap_re_atBot_of_mem_iff hΩb (frontier_subset_closure hx₁)
      (frontier_subset_closure hx₂) hΩC hx huc huΩ hx₁u hx₂u hy₁u hy₂u hvc.continuousOn hvu,
    tendsto_comap_re_atTop_of_mem_iff hΩb (frontier_subset_closure hy₁)
      (frontier_subset_closure hy₂) hΩC hy huc huΩ hx₁u hx₂u hy₁u hy₂u hvc.continuousOn hvu,
    ?_, fun z hz hzb => ?_⟩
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

/-- **The holomorphic map to `Sym² ℂ` with a Jordan rectangle as domain.** Let `Ω` be a bounded
domain whose frontier is a Jordan curve, with frontier points `x₁`, `y₁`, `x₂`, `y₂` in cyclic
order: `x₁` and `x₂` separate `y₁` from `y₂` on the frontier. The conformal double cover `u` of the
strip `0 < Im z < 1` by `Ω`, with the properties of
`TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier`, has a branch point
`b`, and its unordered fibres form a map `v` from the strip to the symmetric square `Sym² ℂ`,
holomorphic for its elementary-symmetric complex structure, such that

* `v z` is the fibre of `u` over `z`, so every point of `Ω` lies in `v z` for exactly one `z`;
* the points of `Ω` over a compact subset of the strip form a compact subset of `Ω`;
* `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`;
* `v` meets the diagonal of `Sym² ℂ` only at `u b`, where its value is the double point `{b, b}`.

This is the interior of the holomorphic disc in `Sym² ℂ` with the rectangle `Ω` as domain; its
boundary behaviour is not addressed here. -/
theorem exists_contMDiffOn_sym_two_of_isJordanCurve_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    (hy₁ : y₁ ∈ frontier Ω \ {x₁, x₂}) (hy₂ : y₂ ∈ frontier Ω \ {x₁, x₂})
    (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ ContinuousOn u (closure Ω \ {x₁, y₁, x₂, y₂}) ∧
      MapsTo u Ω {z | z.im ∈ Ioo 0 1} ∧
      MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im = 0 ∨ z.im = 1} ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₁) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] x₂) (comap re atBot) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₁) (comap re atTop) ∧
      Tendsto u (𝓝[closure Ω \ {x₁, y₁, x₂, y₂}] y₂) (comap re atTop) ∧ ∃ b ∈ Ω,
      ∃ v : ℂ → Sym ℂ 2, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
        (∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) ∧
        (∀ K ⊆ {z : ℂ | z.im ∈ Ioo 0 1}, IsCompact K → IsCompact (Ω ∩ u ⁻¹' K)) ∧
        Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (x₁ ::ₛ x₂ ::ₛ .nil)) ∧
        Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 (y₁ ::ₛ y₂ ::ₛ .nil)) ∧
        v (u b) = Sym.replicate 2 b ∧
        ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, z ≠ u b → (v z : Multiset ℂ).Nodup := by
  obtain ⟨u, hud, huc, huΩ, hufr, hx₁u, hx₂u, hy₁u, hy₂u, b, hb, hcard⟩ :=
    exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hx₁ hx₂
      hy₁ hy₂ hsep
  -- the corners `x₁` and `x₂` are distinct, since they separate the frontier
  have hx₁₂ : x₁ ≠ x₂ := by
    rintro rfl
    refine hsep (IsPreconnected.subset_connectedComponentIn ?_ hy₁ subset_rfl hy₂)
    simpa using (hΩJ.isPathConnected_sdiff_singleton x₁).isConnected.isPreconnected
  exact ⟨u, hud, huc, huΩ, hufr, hx₁u, hx₂u, hy₁u, hy₂u, b, hb,
    exists_contMDiffOn_sym_two_of_mapsTo_strip hΩo hΩb hx₁ hx₂ hy₁.1 hy₂.1 hx₁₂
      (fun h => hsep (h ▸ mem_connectedComponentIn hy₁)) hud huc huΩ hufr hx₁u hx₂u hy₁u hy₂u hb
      hcard⟩

end TauCeti
