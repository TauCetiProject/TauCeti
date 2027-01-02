/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Rectangle
public import TauCeti.Data.Sym.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Fiber
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Polynomial
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Strip.End
import TauCeti.Data.Sym.Pair
import TauCeti.Geometry.Manifold.SymmetricPower.ConstantCoordinates
import TauCeti.Geometry.Manifold.SymmetricPower.Strip
import TauCeti.Topology.JordanCurve.Separation
import TauCeti.Topology.Maps.Proper.Frontier

/-!
# The holomorphic disc in the symmetric square of `ℂ` with a Jordan rectangle as domain

Let `Ω` be a bounded domain of `ℂ` whose frontier is a Jordan curve, with four distinct frontier
points `x₁`, `y₁`, `x₂`, `y₂` in cyclic order, so that `Ω` is a *rectangle* with these corners. In
Heegaard Floer homology such a rectangle, with two sides on `α`-curves and two on `β`-curves, is
the domain of a holomorphic disc in the symmetric square `Sym²(Σ)` from the generator
`{x₁, x₂}` to the generator `{y₁, y₂}`, counted by the differential of the hat complex of a nice
diagram. In the local model `Σ = ℂ`, this file constructs that disc: a map from the closed strip
`0 ≤ Im z ≤ 1` to `Sym² ℂ`, holomorphic inside, with its asymptotics at the ends of the strip and
its boundary on the tori of the curves.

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
`TauCeti.RiemannSurface.FiniteHolomorphicMap.fiberSym`). Over each point of a boundary line the
closure of `Ω` away from the corners has exactly two points, one on a side ending at `x₁` and one
on a side ending at `x₂`, so the unordered fibres extend to the closed strip, continuously
(`TauCeti.continuousOn_of_mem_iff_of_nodup`), and converge at the ends of the closed strip to the
pairs of corners (`TauCeti.tendsto_comap_re_atBot_of_mem_iff` and
`TauCeti.tendsto_comap_re_atTop_of_mem_iff`). When the sides of the rectangle lie on two pairs of
disjoint closed sets `Tα` and `Tβ`, such as two `α`-curves and two `β`-curves, the two points over
a boundary line lie one on each member of the pair carrying the sides sent to that line, so the
boundary lines are mapped to the tori `Sym.pi Tα` and `Sym.pi Tβ`.

The domain of `v` is the rectangle: for every point `p` of `ℂ`, such as a basepoint of the diagram,
the multiplicity `n_p(v)` with which `v` meets the basepoint divisor `V_p` on the open strip is `1`
if `p ∈ Ω` and `0` otherwise. This holds for the unordered fibres of every proper holomorphic map
from `Ω` to a connected open set with one fibre a single point and all other fibres of the same
size (`TauCeti.basepointIntersectionNumber_eq_indicator_of_forall_mem_iff`): the only parameter at
which `v` meets `V_p` is `u p`, transversally, also when `p` is the branch point `b` and `v (u p)`
is the double point `{b, b}`. The multiplicity of `u` at `p` does not enter.

## Main results

* `TauCeti.exists_contMDiffOn_sym_two_of_mapsTo_strip`: for a holomorphic double cover `u` of the
  strip `0 < Im z < 1` by a bounded open set `Ω`, branched at one point `b`, sending the frontier
  away from four corners to the boundary lines of the strip, with two points of the closure of `Ω`
  away from the corners over each point of these lines, and the corners `x₁`, `x₂` and `y₁`, `y₂`
  to its two ends, there is a map `v` from the closed strip to `Sym² ℂ`, holomorphic on the open
  strip for its elementary-symmetric complex structure and continuous on the closed strip, with
  `v z` the fibre of `u` over `z` in the closure of `Ω` away from the corners, such that these
  points over a compact set form a compact set, `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to
  `{y₁, y₂}` as `Re z → ∞`, `v` meets the diagonal of `Sym² ℂ` only at `u b`, where it is the
  double point `{b, b}`, and `v` has domain `Ω`: it meets the basepoint divisor `V_p` on the open
  strip with multiplicity `1` if `p ∈ Ω` and `0` otherwise.
* `TauCeti.exists_contMDiffOn_sym_two_of_isJordanCurve_frontier`: for a Jordan rectangle `Ω`, the
  conformal double cover `u` of the strip by `Ω` and such a map `v`.
* `TauCeti.exists_contMDiffOn_sym_two_mapsTo_symPi_of_isJordanCurve_frontier`: when the sides of
  the rectangle lie alternately on closed sets `A` and `B`, those on `A` covered by disjoint closed
  sets `Tα 0 ∋ x₁` and `Tα 1 ∋ x₂` and those on `B` by `Tβ 0 ∋ x₁` and `Tβ 1 ∋ x₂`, such a map `v`
  sending one boundary line of the strip into `Sym.pi Tα` and the other into `Sym.pi Tβ`.
* `TauCeti.exists_eqOn_add_sym_two_of_basepointIntersectionNumber_eq_indicator`: two holomorphic
  strips in `Sym² ℂ` with the same ends, boundary lines on `Sym.pi Tα` and `Sym.pi Tβ` and domain
  `Ω` differ by a real translation.
* `TauCeti.exists_contMDiffOn_append_mapsTo_symPi_of_isJordanCurve_frontier`: the same disc with
  constant coordinates `s`, in `Sym ℂ (n + 2)`.
* `TauCeti.exists_eqOn_add_append_of_basepointIntersectionNumber_eq_indicator`: two holomorphic
  strips in `Sym ℂ (n + 2)` with ends `s.append a` and `s.append b`, boundary lines on the
  products of all the `α`- and all the `β`-curves, the curves through `s` disjoint from those
  through the sides, and domain `Ω` differ by a real translation.

Which two sides of the rectangle carry the two boundary lines of the strip is settled for the
double cover `u` in `TauCeti.exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier`.
The double cover `u` is unique up to translation among strip maps of `Ω` with the same side
labelling and the same negative corner (`TauCeti.exists_eqOn_add_of_mapsTo_frontier_diff`).

**Uniqueness.** When `interior (closure Ω) = Ω` and the curves `Tα i`, `Tβ i` have empty
interior together and meet on the frontier of `Ω` at finitely many points, the disc `v` is unique
up to translation among all holomorphic discs in `Sym² ℂ` with its ends, its boundary conditions
and its domain (`TauCeti.exists_eqOn_add_sym_two_of_basepointIntersectionNumber_eq_indicator`).
Conversely to the construction, each such disc `w` defines a holomorphic map `T` from `Ω` to the
strip with `q ∈ w t ↔ T q = t`, since `w` meets each `V_q`, `q ∈ Ω`, exactly once and with order
one (`TauCeti.exists_differentiableOn_of_basepointIntersectionNumber_eq_one`). The points of the
tuples of `w` lie in `Ω` (`TauCeti.mem_of_forall_basepointIntersectionNumber_eq_zero`), so the
imaginary part of `T` tends to `0` along the sides on the curves of the lower line and to `1` along
the others
(`TauCeti.exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator`). Two
such maps differ by a real constant by the maximum principle
(`Complex.exists_eqOn_add_ofReal_of_tendsto_im_sub_im`), and an unordered pair is determined by its
points (`Sym.eq_iff_forall_mem_iff`).

**Constant coordinates.** In a Heegaard diagram of genus `n + 2` the rectangle disc moves the two
points of the generator at the corners and keeps the other `n` at fixed intersection points `s` of
the remaining attaching curves. Adjoining `s` is holomorphic (`Sym.contMDiff_append_right`) and
does not change the basepoint multiplicities at points `p ∉ s`
(`TauCeti.basepointIntersectionNumber_append_right`), so `z ↦ s.append (v z)` is the rectangle
disc in `Sym ℂ (n + 2)` from `s.append {x₁, x₂}` to `s.append {y₁, y₂}`, with boundary on the
products of the curves through the sides and through `s`, and with domain `Ω`
(`TauCeti.exists_contMDiffOn_append_mapsTo_symPi_of_isJordanCurve_frontier`). Conversely, when
the points of `s` lie outside the closure of `Ω` and the union of all the attaching curves has
empty interior, every holomorphic disc in `Sym ℂ (n + 2)` with these ends, boundary conditions and
domain keeps `n` of its points at `s`. Its moving part is a holomorphic disc in `Sym² ℂ` with the
ends and domain of `v`, whose boundary points lie on the union of the `α`-curves, respectively of
the `β`-curves, those through `s` included
(`TauCeti.exists_eqOn_append_of_basepointIntersectionNumber_eq_indicator` with two moving
points). When the `α`-curves through `s` are disjoint from those through the sides of the
rectangle, as are the `β`-curves, and `s` has one point on each curve not through a side, the two
moving points lie one on each curve through a side (`Sym.append_mem_pi_iff`). So the moving part
has the boundary conditions `Sym.pi Tα` and `Sym.pi Tβ` of `v`, and by the uniqueness above two
holomorphic discs in the class of the rectangle with constant coordinates differ by a real
translation (`TauCeti.exists_eqOn_add_append_of_basepointIntersectionNumber_eq_indicator`). The
surjectivity of the linearized operator at `v` is not addressed here. For maps to `Sym² ℂ` which are
holomorphic on a neighbourhood of the closed strip, meet the diagonal at a single interior
parameter, are transverse to the divisors `V_x`, and have the asymptotics of convex corners at the
ends (`TauCeti.StripSobolev.IsHolomorphicRectangle`), it is
`TauCeti.StripSobolev.IsHolomorphicRectangle.surjective_movingCauchyRiemann`. For a rectangle with
analytic sides and analytic corners of openings in `(0, π)` `v` extends to such a map, by
`TauCeti.StripSobolev.exists_isHolomorphicRectangle_of_isJordanCurve_frontier`.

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

/-- The holomorphic map to `Sym² ℂ` on the open strip given by the unordered fibres of the double
cover `u`, with its double point at `u b`, distinct points elsewhere, and domain `Ω`. -/
private theorem exists_contMDiffOn_sym_two_mem_iff {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x₁ y₁ x₂ y₂ : ℂ} (hx₁ : x₁ ∈ frontier Ω)
    (hx₂ : x₂ ∈ frontier Ω) (hy₁ : y₁ ∈ frontier Ω) (hy₂ : y₂ ∈ frontier Ω) {u : ℂ → ℂ}
    (hud : DifferentiableOn ℂ u Ω) (huc : ContinuousOn u (closure Ω \ {x₁, y₁, x₂, y₂}))
    (huΩ : MapsTo u Ω {z | z.im ∈ Ioo 0 1})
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
      v (u b) = Sym.replicate 2 b ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, z ≠ u b → (v z : Multiset ℂ).Nodup) ∧
      ∀ p, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p := by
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
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  have hSc : IsConnected S :=
    ⟨⟨I / 2, by norm_num [S]⟩, ((convex_Ioo 0 1).linear_preimage imLm).isPreconnected⟩
  obtain ⟨v, hvc, hvu⟩ :=
    exists_contMDiffOn_sym_mem_iff hΩo hSo hSc hud huΩ hp hb hcard₁ two_pos hcard₂
  -- the double point, and elsewhere the two points are distinct
  refine ⟨v, hvc, hvu, Sym.eq_replicate_iff.2 fun a ha => hcard₁.subset ((hvu _ (huΩ hb) a).1 ha),
    fun z hz hzb => Sym.nodup_of_forall_mem_iff (hvu z hz) (hcard₂ z hz hzb), fun p => ?_⟩
  -- the domain: every point of `Ω` lies over the strip
  rw [basepointIntersectionNumber_eq_indicator_of_forall_mem_iff hΩo hSo hSc hud huΩ hp hb
    hcard₁ two_pos hcard₂ hvu subset_rfl, inter_eq_left.2 huΩ]

/-- Over the boundary lines of the strip, where the points of `closure Ω \ C` over each point form
a pair, the unordered fibres of `u` extend a map `v` given on the open strip by the fibres of `u` on
`Ω`: the extension takes as values the fibres of `u` on `closure Ω \ C` over the whole closed strip,
and these are pairs of distinct points over the boundary lines. -/
private theorem exists_eqOn_mem_iff_of_eq_pair {Ω C : Set ℂ} (hΩo : IsOpen Ω)
    (hΩC : Disjoint Ω C) {u : ℂ → ℂ} (hfrS : MapsTo u (frontier Ω \ C) {z | z.im ∈ Ioo 0 1}ᶜ)
    (hbd : ∀ ζ : ℂ, ζ.im = 0 ∨ ζ.im = 1 → ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      (closure Ω \ C) ∩ u ⁻¹' {ζ} = {w₁, w₂})
    {v : ℂ → Sym ℂ 2} (hvu : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w, w ∈ v z ↔ w ∈ Ω ∧ u w = z) :
    ∃ V : ℂ → Sym ℂ 2, EqOn V v {z | z.im ∈ Ioo 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w, w ∈ V z ↔ w ∈ closure Ω \ C ∧ u w = z) ∧
      ∀ z : ℂ, z.im = 0 ∨ z.im = 1 → (V z : Multiset ℂ).Nodup := by
  classical
  -- the pairs over the boundary lines
  have hpair (z : ℂ) : ∃ s : Sym ℂ 2, (z.im = 0 ∨ z.im = 1) →
      (s : Multiset ℂ).Nodup ∧ ∀ w, w ∈ s ↔ w ∈ closure Ω \ C ∧ u w = z := by
    by_cases hz : z.im = 0 ∨ z.im = 1
    · obtain ⟨w₁, w₂, hne, h⟩ := hbd z hz
      refine ⟨w₁ ::ₛ w₂ ::ₛ .nil, fun _ => ⟨by simp [Sym.coe_cons, hne], fun w => ?_⟩⟩
      have := Set.ext_iff.1 h w
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_insert_iff] at this
      rw [this]
      simp
    · exact ⟨Sym.replicate 2 0, fun h => absurd h hz⟩
  choose P hP using hpair
  refine ⟨fun z => if z.im ∈ Ioo 0 1 then v z else P z, fun z hz => ite_eq_left hz,
    fun z hz w => ?_, fun z hz => ?_⟩
  · by_cases hzS : z.im ∈ Ioo 0 1
    · -- over the open strip the points of `closure Ω \ C` lie in `Ω`
      simp only [ite_eq_left hzS, hvu z hzS]
      constructor
      · rintro ⟨hw, rfl⟩
        exact ⟨⟨subset_closure hw, hΩC.notMem_of_mem_left hw⟩, rfl⟩
      · rintro ⟨⟨hwcl, hwC⟩, rfl⟩
        exact ⟨by_contra fun hwΩ => hfrS ⟨⟨hwcl, by rwa [hΩo.interior_eq]⟩, hwC⟩ hzS, rfl⟩
    · simp only [ite_eq_right hzS]
      exact (hP z (im_mem_Icc_sdiff_Ioo_iff.1 ⟨hz, hzS⟩)).2 w
  · simp only [ite_eq_right (im_mem_Icc_sdiff_Ioo_iff.2 hz).2]
    exact (hP z hz).1

/-- **The holomorphic map to `Sym² ℂ` given by a double cover of the strip.** Let `Ω` be a bounded
open set with frontier points `x₁ ≠ x₂` and `y₁ ≠ y₂`, and let `u` be a holomorphic map from `Ω` to
the strip `0 < Im z < 1`, continuous on the closure of `Ω` away from these four points, sending the
rest of the frontier to the boundary lines of the strip, with `Re u → -∞` at `x₁` and `x₂` and
`Re u → ∞` at `y₁` and `y₂`, whose fibres in `Ω` are pairs except for the single point `b`, and
whose fibres over the boundary lines in the closure of `Ω` away from the four points are pairs.
There is a map `v` from the closed strip `0 ≤ Im z ≤ 1` to the symmetric square `Sym² ℂ`,
holomorphic on the open strip for its elementary-symmetric complex structure and continuous on the
closed strip, such that

* `v z` is the fibre of `u` over `z` in the closure of `Ω` away from the four points;
* the points of the closure of `Ω` away from the four points over a compact set form a compact set;
* `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`;
* `v` meets the diagonal of `Sym² ℂ` only at `u b`, where its value is the double point `{b, b}`;
* `v` has domain `Ω`: for every point `p`, it meets the basepoint divisor `V_p` on the open strip
  with multiplicity `1` if `p ∈ Ω` and `0` otherwise.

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
      (Ω ∩ u ⁻¹' {ζ}).ncard = if ζ = u b then 1 else 2)
    (hbd : ∀ ζ : ℂ, ζ.im = 0 ∨ ζ.im = 1 → ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      (closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' {ζ} = {w₁, w₂}) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
    ∃ v : ℂ → Sym ℂ 2, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
      ContinuousOn v {z | z.im ∈ Icc 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w,
        w ∈ v z ↔ w ∈ closure Ω \ {x₁, y₁, x₂, y₂} ∧ u w = z) ∧
      (∀ K, IsCompact K → IsCompact ((closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' K)) ∧
      Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x₁ ::ₛ x₂ ::ₛ .nil)) ∧
      Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y₁ ::ₛ y₂ ::ₛ .nil)) ∧
      v (u b) = Sym.replicate 2 b ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, z ≠ u b → (v z : Multiset ℂ).Nodup) ∧
      ∀ p, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p := by
  set C : Set ℂ := {x₁, y₁, x₂, y₂}
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
  obtain ⟨hΩC, hfrS, hCu⟩ := disjoint_and_mapsTo_compl_and_tendsto_cocompact hΩo hx₁ hx₂ hy₁
    hy₂ hufr hx₁u hx₂u hy₁u hy₂u
  obtain ⟨v₀, hv₀c, hv₀u, hv₀b, hv₀nd, hv₀n⟩ := exists_contMDiffOn_sym_two_mem_iff hΩo hΩb hx₁ hx₂
    hy₁ hy₂ hud huc huΩ hufr hx₁u hx₂u hy₁u hy₂u hb hcard
  -- extend `v₀` to the boundary lines by the pairs over them
  obtain ⟨v, hvv₀, hvu, hvnd⟩ := exists_eqOn_mem_iff_of_eq_pair hΩo hΩC hfrS hbd hv₀u
  have hΩK : Ω ⊆ closure Ω \ C := fun w hw => ⟨subset_closure hw, hΩC.notMem_of_mem_left hw⟩
  have hKcl : closure (closure Ω \ C) \ C ⊆ closure Ω \ C :=
    fun w hw => ⟨closure_minimal sdiff_subset isClosed_closure hw.1, hw.2⟩
  have hK (K : Set ℂ) (hK : IsCompact K) : IsCompact ((closure Ω \ C) ∩ u ⁻¹' K) :=
    isCompact_closure_sdiff_inter_preimage hΩb.isCompact_closure huc hCu hK
  have hvc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω v {z | z.im ∈ Ioo 0 1} := hv₀c.congr hvv₀
  have hΩS : Ω ⊆ (closure Ω \ C) ∩ u ⁻¹' {z | z.im ∈ Ioo 0 1} := fun w hw => ⟨hΩK hw, huΩ hw⟩
  have hKS' : closure Ω \ C ⊆ closure ((closure Ω \ C) ∩ u ⁻¹' {z | z.im ∈ Ioo 0 1}) :=
    fun w hw => closure_mono hΩS hw.1
  have hcont : ContinuousOn v {z | z.im ∈ Icc 0 1} :=
    continuousOn_of_mem_iff_of_nodup huc hK hKS' hvc.continuousOn hvu hvnd
  have hKS : MapsTo u (closure Ω \ C) {z | z.im ∈ Icc 0 1} := fun w hw => by
    by_cases hwΩ : w ∈ Ω
    · exact Ioo_subset_Icc_self (huΩ hwΩ)
    · rcases hufr ⟨⟨hw.1, by rwa [hΩo.interior_eq]⟩, hw.2⟩ with h | h <;> simp [h]
  have hcl {p : ℂ} (hp : p ∈ frontier Ω) : p ∈ closure (closure Ω \ C) :=
    closure_mono hΩK (frontier_subset_closure hp)
  have hlim {p : ℂ} {l : Filter ℝ} (h : Tendsto u (𝓝[closure Ω \ C] p) (comap re l)) :
      Tendsto u (𝓝[closure (closure Ω \ C) \ C] p) (comap re l) :=
    h.mono_left (nhdsWithin_mono _ hKcl)
  refine ⟨v, hvc, hcont, hvu, hK,
    tendsto_comap_re_atBot_of_mem_iff (hΩb.closure.subset sdiff_subset) (hcl hx₁) (hcl hx₂)
      disjoint_sdiff_left hx (huc.mono hKcl) (convex_Icc 0 1) hKS (hlim hx₁u) (hlim hx₂u)
      (hlim hy₁u) (hlim hy₂u) hcont hvu,
    tendsto_comap_re_atTop_of_mem_iff (hΩb.closure.subset sdiff_subset) (hcl hy₁) (hcl hy₂)
      disjoint_sdiff_left hy (huc.mono hKcl) (convex_Icc 0 1) hKS (hlim hx₁u) (hlim hx₂u)
      (hlim hy₁u) (hlim hy₂u) hcont hvu,
    (hvv₀ (huΩ hb)).trans hv₀b, fun z hz hzb => ?_, fun p => ?_⟩
  · by_cases hzS : z.im ∈ Ioo 0 1
    · rw [hvv₀ hzS]
      exact hv₀nd z hzS hzb
    · exact hvnd z (im_mem_Icc_sdiff_Ioo_iff.1 ⟨hz, hzS⟩)
  · -- on the open strip `v` is the map of unordered fibres in `Ω`
    exact (basepointIntersectionNumber_congr (isOpen_Ioo.preimage continuous_im) subset_rfl
      hvv₀).trans (hv₀n p)

/-- **The holomorphic map to `Sym² ℂ` with a Jordan rectangle as domain.** Let `Ω` be a bounded
domain whose frontier is a Jordan curve, with frontier points `x₁`, `y₁`, `x₂`, `y₂` in cyclic
order: `x₁` and `x₂` separate `y₁` from `y₂` on the frontier. The conformal double cover `u` of the
strip `0 < Im z < 1` by `Ω`, with the properties of
`TauCeti.exists_mapsTo_strip_ncard_inter_preimage_of_isJordanCurve_frontier`, has a branch point
`b`, and its unordered fibres form a map `v` from the closed strip `0 ≤ Im z ≤ 1` to the symmetric
square `Sym² ℂ`, holomorphic on the open strip for its elementary-symmetric complex structure and
continuous on the closed strip, such that

* `v z` is the fibre of `u` over `z` in the closure of `Ω` away from the corners, so every such
  point lies in `v z` for exactly one `z`;
* the points of the closure of `Ω` away from the corners over a compact set form a compact set;
* `v z` tends to `{x₁, x₂}` as `Re z → -∞` and to `{y₁, y₂}` as `Re z → ∞`;
* `v` meets the diagonal of `Sym² ℂ` only at `u b`, where it is the double point `{b, b}`;
* `v` has domain `Ω`: for every point `p`, it meets the basepoint divisor `V_p` on the open strip
  with multiplicity `1` if `p ∈ Ω` and `0` otherwise.

This is the holomorphic disc in `Sym² ℂ` with the rectangle `Ω` as domain. Its boundary lies on the
products of the curves through the sides of the rectangle
(`TauCeti.exists_contMDiffOn_sym_two_mapsTo_symPi_of_isJordanCurve_frontier`). -/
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
        ContinuousOn v {z | z.im ∈ Icc 0 1} ∧
        (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w,
          w ∈ v z ↔ w ∈ closure Ω \ {x₁, y₁, x₂, y₂} ∧ u w = z) ∧
        (∀ K, IsCompact K → IsCompact ((closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' K)) ∧
        Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x₁ ::ₛ x₂ ::ₛ .nil)) ∧
        Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y₁ ::ₛ y₂ ::ₛ .nil)) ∧
        v (u b) = Sym.replicate 2 b ∧
        (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, z ≠ u b → (v z : Multiset ℂ).Nodup) ∧
        ∀ p, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p := by
  obtain ⟨u, hud, huc, huΩ, hufr, hx₁u, hx₂u, hy₁u, hy₂u, ⟨b, hb, hcard⟩, hbd⟩ :=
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
      hcard fun ζ hζ => by
        obtain ⟨w₁, w₂, hne, h, -⟩ := hbd ζ hζ
        exact ⟨w₁, w₂, hne, h⟩⟩

/-- Over a boundary line `Im z = c` of the strip, the fibre `v ζ` of the disc of a rectangle
consists of a point on a side ending at `x₁` and a point on a side ending at `x₂`. If the sides
mapped to that line lie on the closed set `S`, the frontier being covered by `S` and `S'` which meet
on it only at the corners, and those sides are covered by disjoint closed sets `T 0 ∋ x₁` and
`T 1 ∋ x₂`, then the first point lies on `T 0` and the second on `T 1`: the line is mapped into
`Sym.pi T`. -/
private theorem mapsTo_symPi {Ω S S' : Set ℂ} (hΩo : IsOpen Ω) (hS : IsClosed S)
    (hS' : IsClosed S') (hSS' : frontier Ω ⊆ S ∪ S') {x₁ y₁ x₂ y₂ : ℂ}
    (hcorners : frontier Ω ∩ (S ∩ S') = {x₁, y₁, x₂, y₂}) {u : ℂ → ℂ}
    (huΩ : MapsTo u Ω {z | z.im ∈ Ioo 0 1}) {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hline : ∀ w ∈ frontier Ω \ S, (u w).im ≠ c)
    (hbd : ∀ ζ : ℂ, ζ.im = c → ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧
      (closure Ω \ {x₁, y₁, x₂, y₂}) ∩ u ⁻¹' {ζ} = {w₁, w₂} ∧
      x₁ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₁) ∧
      x₂ ∈ closure (connectedComponentIn (frontier Ω \ {x₁, y₁, x₂, y₂}) w₂))
    {v : ℂ → Sym ℂ 2}
    (hvu : ∀ z : ℂ, z.im = c → ∀ w, w ∈ v z ↔ w ∈ closure Ω \ {x₁, y₁, x₂, y₂} ∧ u w = z)
    {T : Fin 2 → Set ℂ} (hT : ∀ i, IsClosed (T i)) (hT₀₁ : Disjoint (T 0) (T 1))
    (hST : frontier Ω \ S' ⊆ T 0 ∪ T 1) (hx₁ : x₁ ∈ T 0) (hx₂ : x₂ ∈ T 1) :
    MapsTo v {z | z.im = c} (Sym.pi T) := by
  set C : Set ℂ := {x₁, y₁, x₂, y₂}
  intro ζ hζ
  obtain ⟨w₁, w₂, hne, hfib, h₁, h₂⟩ := hbd ζ hζ
  -- a point `w` of the fibre, on a side whose closure contains a corner on `T i`, lies on `T i`
  have hside {w x : ℂ} {i j : Fin 2} (hij : Disjoint (T i) (T j)) (hTij : T 0 ∪ T 1 ⊆ T i ∪ T j)
      (hw : w ∈ (closure Ω \ C) ∩ u ⁻¹' {ζ}) (hx : x ∈ T i)
      (hxw : x ∈ closure (connectedComponentIn (frontier Ω \ C) w)) : w ∈ T i := by
    set Q := connectedComponentIn (frontier Ω \ C) w
    have hQ : IsPreconnected Q := isPreconnected_connectedComponentIn
    have hQF : Q ⊆ frontier Ω \ C := connectedComponentIn_subset _ _
    have hwu : (u w).im = c := by rw [show u w = ζ from hw.2]; exact hζ
    -- `w` is on the frontier, since `Ω` is sent into the open strip
    have hwF : w ∈ frontier Ω \ C := ⟨⟨hw.1.1, fun hwΩ => by
      have := huΩ (hΩo.interior_eq ▸ hwΩ)
      rcases hc with h | h <;> simp [hwu, h] at this⟩, hw.1.2⟩
    have hwQ : w ∈ Q := mem_connectedComponentIn hwF
    have hnot {q : ℂ} (hq : q ∈ Q) : q ∉ S ∩ S' := fun h => (hQF hq).2 (hcorners ▸ ⟨(hQF hq).1, h⟩)
    -- the side `Q` of `w` lies on `S`, since `w` does, hence off `S'` and on `T 0 ∪ T 1`
    have hwS : w ∈ S := by_contra fun h => hline w ⟨hwF.1, h⟩ hwu
    have hQS : Q ⊆ S := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hQ S S' hS hS'
        (fun q hq => hSS' (hQF hq).1) (eq_empty_of_forall_notMem fun q hq => hnot hq.1 hq.2)
        with h | h
      exacts [h, absurd ⟨hwS, h hwQ⟩ (hnot hwQ)]
    have hQT : Q ⊆ T i ∪ T j := fun q hq => hTij (hST ⟨(hQF hq).1, fun h => hnot hq ⟨hQS hq, h⟩⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hQ (T i) (T j) (hT i) (hT j) hQT
      (by rw [hij.inter_eq, inter_empty]) with h | h
    · exact h hwQ
    · exact absurd (closure_minimal h (hT j) hxw) (hij.notMem_of_mem_left hx)
  have hw₁ : w₁ ∈ (closure Ω \ C) ∩ u ⁻¹' {ζ} := hfib ▸ by simp
  have hw₂ : w₂ ∈ (closure Ω \ C) ∩ u ⁻¹' {ζ} := hfib ▸ by simp
  -- `v ζ` is the pair `{w₁, w₂}`
  rw [(Sym.mem_and_mem_iff hne).1 ⟨(hvu ζ hζ w₁).2 hw₁, (hvu ζ hζ w₂).2 hw₂⟩]
  exact Sym.cons_mem_pi (hside hT₀₁ subset_rfl hw₁ hx₁ h₁)
    (Sym.cons_mem_pi (hside hT₀₁.symm (union_comm _ _).subset hw₂ hx₂ h₂)
      (Sym.mem_pi_iff.2 ⟨![], finZeroElim, Subsingleton.elim _ _⟩))

/-- **The holomorphic disc of a rectangle, with boundary on the tori.** Let `Ω` be a bounded domain
whose frontier is a Jordan curve, with corners `x₁`, `y₁`, `x₂`, `y₂` in cyclic order, its frontier
covered by closed sets `A` and `B` meeting on it exactly at the corners, with a side on `A` and a
side on `B` at each of `x₁`, `y₁`, `x₂`: a rectangle of a Heegaard diagram with two sides on
`α`-curves and two on `β`-curves. Let `Tα` and `Tβ` be pairs of disjoint closed sets, such as the
two `α`-curves and the two `β`-curves through the corners, with the sides on `A` covered by
`Tα 0 ∪ Tα 1`, the sides on `B` covered by `Tβ 0 ∪ Tβ 1`, `x₁ ∈ Tα 0 ∩ Tβ 0` and
`x₂ ∈ Tα 1 ∩ Tβ 1`. Then the unordered fibres of a conformal double cover `u` of the strip by `Ω`
form a map `v` from the closed strip `0 ≤ Im z ≤ 1` to `Sym² ℂ`, as in
`TauCeti.exists_contMDiffOn_sym_two_of_isJordanCurve_frontier`, with domain `Ω`, which maps one
boundary line of the strip into `Sym.pi Tα` and the other into `Sym.pi Tβ`. This is the holomorphic
disc in `Sym² ℂ` from the generator `{x₁, x₂}` to the generator `{y₁, y₂}` with boundary on the tori
`T_α` and `T_β`, whose domain is the rectangle. -/
theorem exists_contMDiffOn_sym_two_mapsTo_symPi_of_isJordanCurve_frontier {Ω A B : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩJ : IsJordanCurve (frontier Ω)) {x₁ y₁ x₂ y₂ : ℂ} (hy₁ : y₁ ∉ ({x₁, x₂} : Set ℂ))
    (hy₂ : y₂ ∉ ({x₁, x₂} : Set ℂ)) (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : frontier Ω ⊆ A ∪ B)
    (hcorners : frontier Ω ∩ (A ∩ B) = {x₁, y₁, x₂, y₂})
    (halt : ∀ q ∈ ({x₁, y₁, x₂} : Set ℂ), q ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B))
    {Tα Tβ : Fin 2 → Set ℂ} (hTα : ∀ i, IsClosed (Tα i)) (hTβ : ∀ i, IsClosed (Tβ i))
    (hTα₀₁ : Disjoint (Tα 0) (Tα 1)) (hTβ₀₁ : Disjoint (Tβ 0) (Tβ 1))
    (hα : frontier Ω \ B ⊆ Tα 0 ∪ Tα 1) (hβ : frontier Ω \ A ⊆ Tβ 0 ∪ Tβ 1)
    (hx₁ : x₁ ∈ Tα 0 ∩ Tβ 0) (hx₂ : x₂ ∈ Tα 1 ∩ Tβ 1) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ ∃ b ∈ Ω, ∃ v : ℂ → Sym ℂ 2,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
      ContinuousOn v {z | z.im ∈ Icc 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∀ w,
        w ∈ v z ↔ w ∈ closure Ω \ {x₁, y₁, x₂, y₂} ∧ u w = z) ∧
      Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x₁ ::ₛ x₂ ::ₛ .nil)) ∧
      Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y₁ ::ₛ y₂ ::ₛ .nil)) ∧
      v (u b) = Sym.replicate 2 b ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, z ≠ u b → (v z : Multiset ℂ).Nodup) ∧
      (∀ p, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) ∧
      ((MapsTo v {z | z.im = 0} (Sym.pi Tα) ∧ MapsTo v {z | z.im = 1} (Sym.pi Tβ)) ∨
        (MapsTo v {z | z.im = 0} (Sym.pi Tβ) ∧ MapsTo v {z | z.im = 1} (Sym.pi Tα))) := by
  obtain ⟨u, hud, huc, huΩ, hx₁u, hx₂u, hy₁u, hy₂u, ⟨b, hb, hcard⟩, hbd, hlines⟩ :=
    exists_mapsTo_frontier_diff_setOf_im_eq_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hy₁ hy₂
      hsep hA hB hAB hcorners halt
  have hfr (q : ℂ) (hq : q ∈ ({x₁, y₁, x₂, y₂} : Set ℂ)) : q ∈ frontier Ω :=
    (hcorners.symm ▸ hq : q ∈ frontier Ω ∩ (A ∩ B)).1
  -- the frontier away from the corners is sent to the two boundary lines
  have hufr : MapsTo u (frontier Ω \ {x₁, y₁, x₂, y₂}) {z | z.im = 0 ∨ z.im = 1} := by
    intro w ⟨hwF, hwC⟩
    have hwAB : w ∉ A ∨ w ∉ B := not_and_or.1 fun h => hwC (hcorners ▸ ⟨hwF, h⟩)
    rcases hlines with ⟨hB₀, hA₁⟩ | ⟨hB₁, hA₀⟩ <;> rcases hwAB with h | h
    exacts [.inr (hA₁ ⟨hwF, h⟩), .inl (hB₀ ⟨hwF, h⟩), .inl (hA₀ ⟨hwF, h⟩), .inr (hB₁ ⟨hwF, h⟩)]
  obtain ⟨v, hvc, hcont, hvu, -, hend₁, hend₂, hvb, hvnd, hvn⟩ :=
    exists_contMDiffOn_sym_two_of_mapsTo_strip hΩo hΩb (hfr x₁ (by simp)) (hfr x₂ (by simp))
      (hfr y₁ (by simp)) (hfr y₂ (by simp)) (fun h => hTα₀₁.notMem_of_mem_left hx₁.1 (h ▸ hx₂.1))
      (fun h => hsep (h ▸ mem_connectedComponentIn ⟨hfr y₁ (by simp), hy₁⟩)) hud huc huΩ hufr
      hx₁u hx₂u hy₁u hy₂u hb hcard fun ζ hζ => by
        obtain ⟨w₁, w₂, hne, h, -⟩ := hbd ζ hζ
        exact ⟨w₁, w₂, hne, h⟩
  refine ⟨u, hud, b, hb, v, hvc, hcont, hvu, hend₁, hend₂, hvb, hvnd, hvn, ?_⟩
  -- each boundary line goes to the torus of the curves carrying the sides sent to it
  have hline {c : ℝ} (hc : c = 0 ∨ c = 1) {S S' : Set ℂ} (hS : IsClosed S) (hS' : IsClosed S')
      (hSS' : frontier Ω ⊆ S ∪ S') (hcS : frontier Ω ∩ (S ∩ S') = {x₁, y₁, x₂, y₂})
      (hl : ∀ w ∈ frontier Ω \ S, (u w).im ≠ c) {T : Fin 2 → Set ℂ} (hT : ∀ i, IsClosed (T i))
      (hT₀₁ : Disjoint (T 0) (T 1)) (hST : frontier Ω \ S' ⊆ T 0 ∪ T 1) (hx₁ : x₁ ∈ T 0)
      (hx₂ : x₂ ∈ T 1) : MapsTo v {z | z.im = c} (Sym.pi T) :=
    mapsTo_symPi hΩo hS hS' hSS' hcS huΩ hc hl (fun ζ hζ => hbd ζ (hζ ▸ hc))
      (fun z hz => hvu z (by rcases hc with rfl | rfl <;> simp [hz])) hT hT₀₁ hST hx₁ hx₂
  have hBA : frontier Ω ∩ (B ∩ A) = {x₁, y₁, x₂, y₂} := by rw [inter_comm B, hcorners]
  have hBA' : frontier Ω ⊆ B ∪ A := union_comm A B ▸ hAB
  rcases hlines with ⟨hB₀, hA₁⟩ | ⟨hB₁, hA₀⟩
  · exact .inl ⟨hline (.inl rfl) hA hB hAB hcorners
      (fun w hw h => one_ne_zero ((hA₁ hw : (u w).im = 1).symm.trans h)) hTα hTα₀₁ hα hx₁.1 hx₂.1,
      hline (.inr rfl) hB hA hBA' hBA
      (fun w hw h => zero_ne_one ((hB₀ hw : (u w).im = 0).symm.trans h)) hTβ hTβ₀₁ hβ hx₁.2 hx₂.2⟩
  · exact .inr ⟨hline (.inl rfl) hB hA hBA' hBA
      (fun w hw h => one_ne_zero ((hB₁ hw : (u w).im = 1).symm.trans h)) hTβ hTβ₀₁ hβ hx₁.2 hx₂.2,
      hline (.inr rfl) hA hB hAB hcorners
      (fun w hw h => zero_ne_one ((hA₀ hw : (u w).im = 0).symm.trans h)) hTα hTα₀₁ hα hx₁.1 hx₂.1⟩

/-- **The holomorphic disc of a rectangle with constant coordinates.** Under the hypotheses of
`TauCeti.exists_contMDiffOn_sym_two_mapsTo_symPi_of_isJordanCurve_frontier`, let `s` be an
unordered `n`-tuple of points with one point on each member of the families `Sα` and `Sβ`, such as
the intersection points of the remaining `α`- and `β`-curves of a Heegaard diagram. Then the
conformal double cover `u` of the strip by `Ω` gives a map `v` from the closed strip
`0 ≤ Im z ≤ 1` to `Sym ℂ (n + 2)` which

* is holomorphic on the open strip and continuous on the closed strip;
* keeps `n` of its points at `s`: each `v z` is `s.append r`, where the points of `r` are those of
  the closure of `Ω` away from the corners lying over `z`;
* tends to `s.append {x₁, x₂}` as `Re z → -∞` and to `s.append {y₁, y₂}` as `Re z → ∞`;
* has domain `Ω`: for every point `p ∉ s` it meets the basepoint divisor `V_p` on the open strip
  with multiplicity `1` if `p ∈ Ω` and `0` otherwise;
* maps one boundary line of the strip into `Sym.pi (Fin.append Sα Tα)` and the other into
  `Sym.pi (Fin.append Sβ Tβ)`.

This is the holomorphic disc from the generator `s.append {x₁, x₂}` to the generator
`s.append {y₁, y₂}` whose domain is the rectangle. -/
theorem exists_contMDiffOn_append_mapsTo_symPi_of_isJordanCurve_frontier {Ω A B : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩJ : IsJordanCurve (frontier Ω)) {x₁ y₁ x₂ y₂ : ℂ} (hy₁ : y₁ ∉ ({x₁, x₂} : Set ℂ))
    (hy₂ : y₂ ∉ ({x₁, x₂} : Set ℂ)) (hsep : y₂ ∉ connectedComponentIn (frontier Ω \ {x₁, x₂}) y₁)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : frontier Ω ⊆ A ∪ B)
    (hcorners : frontier Ω ∩ (A ∩ B) = {x₁, y₁, x₂, y₂})
    (halt : ∀ q ∈ ({x₁, y₁, x₂} : Set ℂ), q ∈ closure (frontier Ω \ A) ∩ closure (frontier Ω \ B))
    {Tα Tβ : Fin 2 → Set ℂ} (hTα : ∀ i, IsClosed (Tα i)) (hTβ : ∀ i, IsClosed (Tβ i))
    (hTα₀₁ : Disjoint (Tα 0) (Tα 1)) (hTβ₀₁ : Disjoint (Tβ 0) (Tβ 1))
    (hα : frontier Ω \ B ⊆ Tα 0 ∪ Tα 1) (hβ : frontier Ω \ A ⊆ Tβ 0 ∪ Tβ 1)
    (hx₁ : x₁ ∈ Tα 0 ∩ Tβ 0) (hx₂ : x₂ ∈ Tα 1 ∩ Tβ 1) {n : ℕ} (s : Sym ℂ n)
    {Sα Sβ : Fin n → Set ℂ} (hsα : s ∈ Sym.pi Sα) (hsβ : s ∈ Sym.pi Sβ) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 2)
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ ∃ v : ℂ → Sym ℂ (n + 2),
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 2) → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
      ContinuousOn v {z | z.im ∈ Icc 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Icc 0 1}, ∃ r : Sym ℂ 2, v z = s.append r ∧
        ∀ w, w ∈ r ↔ w ∈ closure Ω \ {x₁, y₁, x₂, y₂} ∧ u w = z) ∧
      Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1})
        (𝓝 (s.append (x₁ ::ₛ x₂ ::ₛ .nil))) ∧
      Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1})
        (𝓝 (s.append (y₁ ::ₛ y₂ ::ₛ .nil))) ∧
      (∀ p ∉ s, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) ∧
      ((MapsTo v {z | z.im = 0} (Sym.pi (Fin.append Sα Tα)) ∧
          MapsTo v {z | z.im = 1} (Sym.pi (Fin.append Sβ Tβ))) ∨
        (MapsTo v {z | z.im = 0} (Sym.pi (Fin.append Sβ Tβ)) ∧
          MapsTo v {z | z.im = 1} (Sym.pi (Fin.append Sα Tα)))) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 2)
  obtain ⟨u, hud, -, -, v, hvd, hvc, hvu, hv₁, hv₂, -, -, hvn, hlines⟩ :=
    exists_contMDiffOn_sym_two_mapsTo_symPi_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hy₁ hy₂
      hsep hA hB hAB hcorners halt hTα hTβ hTα₀₁ hTβ₀₁ hα hβ hx₁ hx₂
  -- Adjoining the constant coordinates `s` is holomorphic.
  have hf := Sym.contMDiff_append_right (n := 2) s
  have hS : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  refine ⟨u, hud, fun z => s.append (v z), hf.comp_contMDiffOn hvd,
    hf.continuous.comp_continuousOn hvc, fun z hz => ⟨v z, rfl, hvu z hz⟩,
    (hf.continuous.tendsto _).comp hv₁, (hf.continuous.tendsto _).comp hv₂,
    fun p hp => (basepointIntersectionNumber_append_right hS (hvd.mdifferentiableOn (by simp))
      hp).trans (hvn p), ?_⟩
  rcases hlines with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact .inl ⟨fun z hz => Sym.append_mem_pi hsα (h₀ hz),
      fun z hz => Sym.append_mem_pi hsβ (h₁ hz)⟩
  · exact .inr ⟨fun z hz => Sym.append_mem_pi hsβ (h₀ hz),
      fun z hz => Sym.append_mem_pi hsα (h₁ hz)⟩

/-! ### Uniqueness up to translation -/

/-- Two strips in `Sym² ℂ` whose tuples on the open strip consist of points of `Ω`, with parameter
maps `T₁` and `T₂` differing by a real constant `c`, `T₁ = T₂ + c` on `Ω`, agree up to the
translation by `-c` on the open strip: `v₁ t` and `v₂ (t - c)` have the same points, and an
unordered pair is determined by its points. -/
private theorem eq_add_of_eqOn_add {Ω : Set ℂ} {v₁ v₂ : ℂ → Sym ℂ 2} {T₁ T₂ : ℂ → ℂ} {c : ℝ}
    (hc : EqOn T₁ (fun z => T₂ z + c) Ω)
    (hT₁v : ∀ q ∈ Ω, ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, q ∈ v₁ t ↔ T₁ q = t)
    (hT₂v : ∀ q ∈ Ω, ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, q ∈ v₂ t ↔ T₂ q = t)
    (hv₁Ω : ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w ∈ v₁ t, w ∈ Ω)
    (hv₂Ω : ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w ∈ v₂ t, w ∈ Ω) {t : ℂ}
    (ht : t ∈ {z : ℂ | z.im ∈ Ioo 0 1}) : v₁ t = v₂ (t + ↑(-c)) := by
  have ht' : t + ↑(-c) ∈ {z : ℂ | z.im ∈ Ioo 0 1} := by simpa using ht
  refine Sym.eq_iff_forall_mem_iff.2 fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · have hwΩ := hv₁Ω t ht w hw
    refine (hT₂v w hwΩ _ ht').2 ?_
    have h₂ : T₁ w = T₂ w + c := hc hwΩ
    rw [(hT₁v w hwΩ t ht).1 hw] at h₂
    rw [h₂]
    push_cast
    ring
  · have hwΩ := hv₂Ω _ ht' w hw
    refine (hT₁v w hwΩ t ht).2 ?_
    have h₂ : T₁ w = T₂ w + c := hc hwΩ
    rw [h₂, (hT₂v w hwΩ _ ht').1 hw]
    push_cast
    ring

/-- **The holomorphic disc of a rectangle is unique up to translation.** Let `Ω` be a bounded,
preconnected open set with `interior (closure Ω) = Ω`, such as a Jordan rectangle, and `Tα`, `Tβ`
pairs of sets, such as the `α`- and `β`-curves along the sides of the rectangle, whose union has
empty interior and which meet on the frontier of `Ω` at finitely many points, the corners. Let `a`
and `b` be unordered pairs with no common point. Let `v₁` and `v₂` be strips in `Sym² ℂ`,
continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with lower line on
`Sym.pi Tα`, upper line on `Sym.pi Tβ`, and limits `a` and `b` at the negative and the positive
end. If both meet the basepoint divisor `V_p` of each point `p` with multiplicity `1` if `p ∈ Ω`
and `0` otherwise, then they differ by a real translation on the closed strip.

This applies to the disc of
`TauCeti.exists_contMDiffOn_sym_two_mapsTo_symPi_of_isJordanCurve_frontier` when, in addition to
the hypotheses of that theorem, `interior (closure Ω) = Ω` and the curves `Tα i`, `Tβ i` have
empty interior together and meet on the frontier of `Ω` at finitely many points: then every
holomorphic disc in its class, with its ends, boundary conditions and domain, is a translate of it.
Following Lipshitz's tautological correspondence, each `vᵢ` has a holomorphic parameter map
`Tᵢ : Ω → {0 < Im z < 1}` with `q ∈ vᵢ t ↔ Tᵢ q = t`, whose imaginary part tends to `0` along the
sides on the `α`-curves and to `1` along those on the `β`-curves
(`TauCeti.exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator`). By the
maximum principle `T₁ - T₂` is a real constant `c`
(`Complex.exists_eqOn_add_ofReal_of_tendsto_im_sub_im`), so `v₁ t` and `v₂ (t - c)` have the same
points, which determine an unordered pair. -/
theorem exists_eqOn_add_sym_two_of_basepointIntersectionNumber_eq_indicator {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩ : interior (closure Ω) = Ω) {Tα Tβ : Fin 2 → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅)
    (hαβ : (frontier Ω ∩ (⋃ i, Tα i) ∩ ⋃ i, Tβ i).Finite) {a b : Sym ℂ 2}
    (hab : ∀ p ∈ a, p ∉ b) {v₁ v₂ : ℂ → Sym ℂ 2}
    (hv₁c : ContinuousOn v₁ {z | z.im ∈ Icc 0 1})
    (hv₁d : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) v₁ {z | z.im ∈ Ioo 0 1})
    (hv₁α : MapsTo v₁ {z | z.im = 0} (Sym.pi Tα)) (hv₁β : MapsTo v₁ {z | z.im = 1} (Sym.pi Tβ))
    (hv₁a : Tendsto v₁ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hv₁b : Tendsto v₁ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hv₁ : ∀ p, basepointIntersectionNumber p v₁ {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p)
    (hv₂c : ContinuousOn v₂ {z | z.im ∈ Icc 0 1})
    (hv₂d : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := 2)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) v₂ {z | z.im ∈ Ioo 0 1})
    (hv₂α : MapsTo v₂ {z | z.im = 0} (Sym.pi Tα)) (hv₂β : MapsTo v₂ {z | z.im = 1} (Sym.pi Tβ))
    (hv₂a : Tendsto v₂ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hv₂b : Tendsto v₂ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hv₂ : ∀ p, basepointIntersectionNumber p v₂ {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    ∃ c : ℝ, EqOn v₁ (fun z => v₂ (z + c)) {z | z.im ∈ Icc 0 1} := by
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  obtain ⟨T₁, hT₁d, hT₁S, hT₁v, hT₁0, hT₁1⟩ :=
    exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator hΩo hΩ hT
      hv₁c hv₁d hv₁α hv₁β hv₁a hv₁b hv₁
  obtain ⟨T₂, hT₂d, hT₂S, hT₂v, hT₂0, hT₂1⟩ :=
    exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator hΩo hΩ hT
      hv₂c hv₂d hv₂α hv₂β hv₂a hv₂b hv₂
  -- The tuples of both strips on the open strip consist of points of `Ω`.
  have hv₁Ω (t : ℂ) (ht : t ∈ S) (w : ℂ) (hw : w ∈ v₁ t) : w ∈ Ω :=
    mem_of_forall_basepointIntersectionNumber_eq_zero hΩ hab hT hv₁c hv₁d hv₁α hv₁β hv₁a hv₁b
      (fun p hp => by rw [hv₁ p, indicator_of_notMem fun h => hp (subset_closure h)]) ht hw
  have hv₂Ω (t : ℂ) (ht : t ∈ S) (w : ℂ) (hw : w ∈ v₂ t) : w ∈ Ω :=
    mem_of_forall_basepointIntersectionNumber_eq_zero hΩ hab hT hv₂c hv₂d hv₂α hv₂β hv₂a hv₂b
      (fun p hp => by rw [hv₂ p, indicator_of_notMem fun h => hp (subset_closure h)]) ht hw
  -- The parameter maps have the same boundary values away from the corners and the ends.
  set F : Set ℂ := (frontier Ω ∩ (⋃ i, Tα i) ∩ ⋃ i, Tβ i) ∪ ({p | p ∈ a} ∪ {p | p ∈ b})
  have hF : F.Finite := hαβ.union ((Multiset.finite_toSet (a : Multiset ℂ)).union
    (Multiset.finite_toSet (b : Multiset ℂ)))
  have hlim (p : ℂ) (hp : p ∈ frontier Ω \ F) :
      Tendsto (fun q => (T₁ q).im - (T₂ q).im) (𝓝[Ω] p) (𝓝 0) := by
    obtain ⟨hpfr, hpF⟩ := hp
    simp only [F, mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and] at hpF
    obtain ⟨hpαβ, hpa, hpb⟩ := hpF
    by_cases hpβ : p ∈ ⋃ i, Tβ i
    · have hpα : ∀ i, p ∉ Tα i := fun i hi => hpαβ ⟨hpfr, mem_iUnion.2 ⟨i, hi⟩⟩ hpβ
      simpa using (hT₁1 p hpfr hpa hpb hpα).sub (hT₂1 p hpfr hpa hpb hpα)
    · have hpβ' : ∀ i, p ∉ Tβ i := fun i hi => hpβ (mem_iUnion.2 ⟨i, hi⟩)
      simpa using (hT₁0 p hpfr hpa hpb hpβ').sub (hT₂0 p hpfr hpa hpb hpβ')
  have hbdd : Bornology.IsBounded ((fun q => (T₁ q).im - (T₂ q).im) '' Ω) :=
    (Metric.isBounded_Ioo (-1 : ℝ) 1).subset <| by
      rintro _ ⟨q, hq, rfl⟩
      have h₁ := hT₁S hq
      have h₂ := hT₂S hq
      simp only [mem_ofPred_eq, mem_Ioo] at h₁ h₂
      exact ⟨by linarith, by linarith⟩
  -- By the maximum principle `T₁ = T₂ + c`, so `v₁ t = v₂ (t - c)` on the open strip.
  obtain ⟨c, hc⟩ := Complex.exists_eqOn_add_ofReal_of_tendsto_im_sub_im hΩo hΩc hΩb hF hT₁d hT₂d
    hbdd hlim
  have heq : EqOn v₁ (fun z => v₂ (z + ↑(-c))) S := fun t ht =>
    eq_add_of_eqOn_add hc hT₁v hT₂v hv₁Ω hv₂Ω ht
  -- The identity extends from the open strip to the closed strip by continuity.
  refine ⟨-c, EqOn.of_subset_closure heq hv₁c
    (hv₂c.comp (continuous_id.add continuous_const).continuousOn fun z hz => by simpa using hz)
    (fun z hz => Ioo_subset_Icc_self hz) ?_⟩
  simp only [S, ← mem_preimage, ofPred_mem_eq]
  rw [closure_preimage_im, closure_Ioo zero_ne_one]

/-! ### Uniqueness up to translation with constant coordinates -/

/-- If `v = s.append w` on the closed strip and `v` maps the line `Im z = c` into
`Sym.pi (Fin.append S T)`, where every `S i` is disjoint from every `T j` and `s ∈ Sym.pi S`, then
`w` maps that line into `Sym.pi T`. -/
private theorem mapsTo_symPi_of_eqOn_append {n k : ℕ} {s : Sym ℂ n} {S : Fin n → Set ℂ}
    {T : Fin k → Set ℂ} (hST : ∀ i j, Disjoint (S i) (T j))
    (hs : s ∈ Sym.pi S) {v : ℂ → Sym ℂ (n + k)} {w : ℂ → Sym ℂ k}
    (hvw : EqOn v (fun t => s.append (w t)) {z | z.im ∈ Icc 0 1}) {c : ℝ} (hc : c ∈ Icc 0 1)
    (hv : MapsTo v {z | z.im = c} (Sym.pi (Fin.append S T))) :
    MapsTo w {z | z.im = c} (Sym.pi T) := fun z hz => by
  have hzC : z ∈ {z : ℂ | z.im ∈ Icc 0 1} := by
    simp only [mem_ofPred_eq] at hz ⊢
    rw [hz]
    exact hc
  have hvz : v z = s.append (w z) := hvw hzC
  rw [← Sym.append_mem_pi_iff hST hs, ← hvz]
  exact hv hz

/-- **The holomorphic disc of a rectangle with constant coordinates is unique up to
translation.** Let `Ω` be a bounded, preconnected open set with `interior (closure Ω) = Ω`, such
as a Jordan rectangle, and `s` an unordered `n`-tuple of points outside the closure of `Ω`, with
one point on each of the sets `Sα i` and one on each of the sets `Sβ i`. Let `Tα` and `Tβ` be
pairs of sets, such as the `α`- and `β`-curves along the sides of the rectangle, meeting on the
frontier of `Ω` at finitely many points, the corners. Suppose that every `Sα i` is disjoint from
every `Tα j` and every `Sβ i` from every `Tβ j`, and that the union of the families
`Fin.append Sα Tα` and `Fin.append Sβ Tβ` of all the `α`- and all the `β`-curves has empty
interior. Let `a` be an unordered pair of points of the closure of `Ω` and `b` an unordered pair
with no point in common with `a`. Let `v₁` and `v₂` be strips in
`Sym ℂ (n + 2)`, continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip,
with lower line on `Sym.pi (Fin.append Sα Tα)`, upper line on `Sym.pi (Fin.append Sβ Tβ)`, and
limits `s.append a` and `s.append b` at the negative and the positive end. If both meet the
basepoint divisor `V_p` of each point `p ∉ s` with multiplicity `1` if `p ∈ Ω` and `0`
otherwise, then they differ by a real translation on the closed strip.

This applies to the disc of
`TauCeti.exists_contMDiffOn_append_mapsTo_symPi_of_isJordanCurve_frontier` when its lower line
lies on the `α`-curves and, in addition, `interior (closure Ω) = Ω`, the curves `Tα i` and `Tβ i`
meet on the frontier of `Ω` at finitely many points, the points of `s` lie outside the closure of
`Ω`, and the curves are as above: every
holomorphic disc in its class, with its ends, boundary conditions and domain, is a translate of
it. The discs are not assumed to keep `n` of their points at `s`. -/
theorem exists_eqOn_add_append_of_basepointIntersectionNumber_eq_indicator {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩ : interior (closure Ω) = Ω) {n : ℕ} {s : Sym ℂ n} (hsΩ : ∀ p ∈ s, p ∉ closure Ω)
    {Sα Sβ : Fin n → Set ℂ} (hsα : s ∈ Sym.pi Sα) (hsβ : s ∈ Sym.pi Sβ)
    {Tα Tβ : Fin 2 → Set ℂ} (hα : ∀ i j, Disjoint (Sα i) (Tα j))
    (hβ : ∀ i j, Disjoint (Sβ i) (Tβ j))
    (hT : interior ((⋃ i, Fin.append Sα Tα i) ∪ ⋃ i, Fin.append Sβ Tβ i) = ∅)
    (hαβ : (frontier Ω ∩ (⋃ i, Tα i) ∩ ⋃ i, Tβ i).Finite) {a b : Sym ℂ 2}
    (ha : ∀ p ∈ a, p ∈ closure Ω) (hab : ∀ p ∈ a, p ∉ b) {v₁ v₂ : ℂ → Sym ℂ (n + 2)}
    (hv₁c : ContinuousOn v₁ {z | z.im ∈ Icc 0 1})
    (hv₁d : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 2)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 2) → ℂ) v₁ {z | z.im ∈ Ioo 0 1})
    (hv₁α : MapsTo v₁ {z | z.im = 0} (Sym.pi (Fin.append Sα Tα)))
    (hv₁β : MapsTo v₁ {z | z.im = 1} (Sym.pi (Fin.append Sβ Tβ)))
    (hv₁a : Tendsto v₁ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hv₁b : Tendsto v₁ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append b)))
    (hv₁ : ∀ p ∉ s, basepointIntersectionNumber p v₁ {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p)
    (hv₂c : ContinuousOn v₂ {z | z.im ∈ Icc 0 1})
    (hv₂d : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 2)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 2) → ℂ) v₂ {z | z.im ∈ Ioo 0 1})
    (hv₂α : MapsTo v₂ {z | z.im = 0} (Sym.pi (Fin.append Sα Tα)))
    (hv₂β : MapsTo v₂ {z | z.im = 1} (Sym.pi (Fin.append Sβ Tβ)))
    (hv₂a : Tendsto v₂ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hv₂b : Tendsto v₂ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append b)))
    (hv₂ : ∀ p ∉ s, basepointIntersectionNumber p v₂ {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    ∃ c : ℝ, EqOn v₁ (fun z => v₂ (z + c)) {z | z.im ∈ Icc 0 1} := by
  -- Both discs keep `n` of their points at `s`; their moving parts `wᵢ` are discs in `Sym² ℂ`.
  obtain ⟨w₁, hw₁c, hw₁d, -, -, hw₁a, hw₁b, hw₁, hvw₁⟩ :=
    exists_eqOn_append_of_basepointIntersectionNumber_eq_indicator hsΩ hT hv₁c hv₁d hv₁α hv₁β ha
      hv₁a hv₁b hv₁
  obtain ⟨w₂, hw₂c, hw₂d, -, -, hw₂a, hw₂b, hw₂, hvw₂⟩ :=
    exists_eqOn_append_of_basepointIntersectionNumber_eq_indicator hsΩ hT hv₂c hv₂d hv₂α hv₂β ha
      hv₂a hv₂b hv₂
  -- The curves through the sides of the rectangle are among all the curves.
  have hT₂ : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅ := by
    refine eq_empty_of_subset (interior_mono (union_subset_union ?_ ?_)) hT <;>
      exact iUnion_subset fun i =>
        (Fin.append_right _ _ i).symm.subset.trans (subset_iUnion _ (Fin.natAdd n i))
  -- The moving parts differ by a real translation, and so do the discs.
  obtain ⟨c, hc⟩ := exists_eqOn_add_sym_two_of_basepointIntersectionNumber_eq_indicator hΩo hΩc
    hΩb hΩ hT₂ hαβ hab hw₁c hw₁d
    (mapsTo_symPi_of_eqOn_append hα hsα hvw₁ ⟨le_rfl, zero_le_one⟩ hv₁α)
    (mapsTo_symPi_of_eqOn_append hβ hsβ hvw₁ ⟨zero_le_one, le_rfl⟩ hv₁β) hw₁a hw₁b hw₁ hw₂c
    hw₂d (mapsTo_symPi_of_eqOn_append hα hsα hvw₂ ⟨le_rfl, zero_le_one⟩ hv₂α)
    (mapsTo_symPi_of_eqOn_append hβ hsβ hvw₂ ⟨zero_le_one, le_rfl⟩ hv₂β) hw₂a hw₂b hw₂
  refine ⟨c, fun z hz => ?_⟩
  have hz' : z + (c : ℂ) ∈ {z : ℂ | z.im ∈ Icc 0 1} := by simpa using hz
  simp only [hvw₁ hz, hvw₂ hz', hc hz]

end TauCeti
