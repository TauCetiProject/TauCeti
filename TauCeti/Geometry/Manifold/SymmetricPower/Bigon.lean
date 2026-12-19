/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Strip
public import TauCeti.Data.Sym.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Cons
public import TauCeti.Geometry.Manifold.SymmetricPower.Quotient
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Strip.Automorphism
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# The holomorphic disc of a bigon in a symmetric power

In a Heegaard diagram, a Whitney disc whose domain is an embedded bigon `Ω` with corners `x` and
`y`, bounded by an arc of the curve `α₀` and an arc of the curve `β₀`, moves only one point of the
generator: its other `n` points stay at fixed intersection points `s` of the remaining curves. Its
holomorphic representative in the symmetric power is the strip

`v z = u z ::ₛ s`,

where `u` is a conformal map of the strip `0 ≤ Im z ≤ 1` onto the bigon with the lower line on
`α₀` and the upper line on `β₀`. This is the bigon local model of the identification, on a nice
diagram, of the Heegaard Floer differential with the count of empty embedded bigons and rectangles
(Sarkar–Wang, §3).

The model here lives in `Sym^(n + 1) ℂ`, with `Ω ⊆ ℂ` a Jordan domain whose frontier is covered by
two closed sets `A` and `B`, such as the curves `α₀` and `β₀`, which meet on it exactly at the
corners. The strip map comes from
`TauCeti.exists_continuousOn_bijOn_strip_image_setOf_im_eq_zero_eq_frontier_diff`, which puts the
lower line on the arc of `A`; it runs from `x` to `y` or from `y` to `x`, and which of the two
happens depends on `Ω`, `A` and `B` alone (`TauCeti.image_setOf_im_eq_zero_ne_of_tendsto`).
Adjoining the fixed tuple `s` is holomorphic, also where the moving point meets `s`
(`Sym.contMDiff_cons_left`), so `v` is holomorphic for the elementary-symmetric complex structure
of the symmetric power. The strip map `u` with given ends is unique up to a real translation
(`TauCeti.exists_eqOn_add_of_bijOn_of_notMem_image`).

The domain of `v` is the bigon: for every point `p` outside `s`, such as a basepoint of the
diagram, the multiplicity `n_p(v)` with which `v` meets the basepoint divisor `V_p` on the open
strip is `1` if `p ∈ Ω` and `0` otherwise. This is
`TauCeti.basepointIntersectionNumber_cons_left_eq_one` and
`TauCeti.basepointIntersectionNumber_cons_left_eq_zero` applied to the injective map `u`.

Conversely, the domain determines such a disc up to translation. Let `g` be continuous on the
closed strip and holomorphic on the open strip, with limits at the two ends, and with its lower
and upper boundary lines in sets `A` and `B`, such as the curves `α₀` and `β₀`, whose union has
empty interior. Suppose the bigon is empty: no point of `s` lies in `Ω`. If the disc
`t ↦ g t ::ₛ s` meets `V_p` with multiplicity `1` for `p ∈ Ω` and `0` for `p ∉ Ω`, for every
`p ∉ s`, then `g` maps the open strip bijectively onto `Ω`. Every point of `Ω` is a value of `g`,
as its multiplicity is not zero. Away from the finitely many exceptional values, namely the ends
and the points of `s`, and from `A ∪ B`, a value of `g` is taken only finitely often, as the
limits at the ends confine its preimages to a compact subset of the open strip. There `n_p`
counts the preimages of `p` with multiplicity, so by the open mapping theorem the values of `g`
lie in the closure of `Ω` and are taken at most once. The Jordan domain `Ω` is the interior of its
closure, so `g` maps into `Ω`. Two such maps with the same ends are therefore both strip
parametrizations of `Ω`, and these differ by a real translation.

That every holomorphic disc in the class of the bigon keeps its other coordinates at `s`, and the
surjectivity of the linearized operator at `v`, are not proved here.

## Main results

* `TauCeti.exists_contMDiffOn_bijOn_cons_image_strip`: the bigon disc in `Sym^(n + 1) ℂ` with
  constant coordinates `s`: it is holomorphic on the open strip, maps it bijectively onto the
  tuples `w ::ₛ s` with `w ∈ Ω`, has its lower and upper boundary lines on the products
  `Sym.pi Tα` and `Sym.pi Tβ` of curves through the arcs and through `s`, and runs between the
  generators `x ::ₛ s` and `y ::ₛ s`, and meets the basepoint divisor of each point `p ∉ s` with
  multiplicity `1` if `p ∈ Ω` and `0` otherwise.
* `TauCeti.bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator`: a holomorphic strip
  `t ↦ g t ::ₛ s` with limits at its ends, boundary in `A` and `B`, and domain the empty bigon `Ω`
  moves its first point bijectively over `Ω`.
* `TauCeti.exists_eqOn_add_of_basepointIntersectionNumber_cons_left_eq_indicator`: two such
  strips with the same ends at the corners of `Ω` differ by a real translation.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §2.
* S. Sarkar and J. Wang, *An algorithmic way to compute Heegaard Floer homologies*,
  Ann. of Math. **171** (2010), 1213–1236, §3.
-/

public section

open Bornology Complex Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- **The holomorphic disc of a bigon with constant coordinates.** Let `Ω` be a bounded domain
of `ℂ` whose frontier is a Jordan curve, covered by closed sets `A` and `B` which meet on it
exactly at the two points `x ≠ y` and neither of which contains it, and let `s` be an unordered
`n`-tuple of points. Let `Tα` and `Tβ` be families of `n + 1` sets, such as the `α`- and
`β`-curves of a Heegaard diagram, whose first members contain the arcs `frontier Ω \ B` and
`frontier Ω \ A` and whose other members contain the points of `s`, one each. Then there is a map
`v` from the closed strip `0 ≤ Im z ≤ 1` to `Sym^(n + 1) ℂ` which

* is holomorphic on the open strip and continuous on the closed strip;
* maps the open strip bijectively onto the tuples `w ::ₛ s` with `w ∈ Ω`, and the closed strip
  bijectively onto those with `w ∈ closure Ω \ {x, y}`;
* maps the lower line onto the tuples `w ::ₛ s` with `w` in the arc `frontier Ω \ B`, which lie in
  `Sym.pi Tα`, and the upper line onto those with `w` in the arc `frontier Ω \ A`, which lie in
  `Sym.pi Tβ`;
* tends to `x ::ₛ s` at the negative end and to `y ::ₛ s` at the positive end of the strip, or
  to `y ::ₛ s` and `x ::ₛ s`;
* has domain `Ω`: for every point `p ∉ s`, its basepoint intersection number with `V_p` on the
  open strip is `1` if `p ∈ Ω` and `0` otherwise. -/
theorem exists_contMDiffOn_bijOn_cons_image_strip {Ω A B : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω)) {x y : ℂ}
    (hne : x ≠ y) (hA : IsClosed A) (hB : IsClosed B) (hAB : frontier Ω ⊆ A ∪ B)
    (hxy : frontier Ω ∩ (A ∩ B) = {x, y}) (hFA : ¬frontier Ω ⊆ A) (hFB : ¬frontier Ω ⊆ B)
    {n : ℕ} (s : Sym ℂ n) {Tα Tβ : Fin (n + 1) → Set ℂ} (hα : frontier Ω \ B ⊆ Tα 0)
    (hβ : frontier Ω \ A ⊆ Tβ 0) (hsα : s ∈ Sym.pi fun i => Tα i.succ)
    (hsβ : s ∈ Sym.pi fun i => Tβ i.succ) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
    ∃ v : ℂ → Sym ℂ (n + 1),
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω v {z | z.im ∈ Ioo 0 1} ∧
      ContinuousOn v {z | z.im ∈ Icc 0 1} ∧
      BijOn v {z | z.im ∈ Ioo 0 1} ((· ::ₛ s) '' Ω) ∧
      BijOn v {z | z.im ∈ Icc 0 1} ((· ::ₛ s) '' (closure Ω \ {x, y})) ∧
      v '' {z | z.im = 0} = (· ::ₛ s) '' (frontier Ω \ B) ∧
      v '' {z | z.im = 1} = (· ::ₛ s) '' (frontier Ω \ A) ∧
      MapsTo v {z | z.im = 0} (Sym.pi Tα) ∧ MapsTo v {z | z.im = 1} (Sym.pi Tβ) ∧
      ((Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)) ∧
          Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s))) ∨
        (Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s)) ∧
          Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))) ∧
      ∀ p ∉ s, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
  obtain ⟨u, huc, hud, huΩ, hucl, hu₀, hu₁, hdir⟩ :=
    exists_continuousOn_bijOn_strip_image_setOf_im_eq_zero_eq_frontier_diff hΩo hΩc hΩb hΩJ hne hA
      hB hAB hxy hFA hFB
  -- Adjoining `s` is a holomorphic injection `ℂ → Sym^(n + 1) ℂ`.
  have hf := Sym.contMDiff_cons_left ω s
  have hinj : Injective fun w : ℂ => w ::ₛ s := fun a b h => (Sym.cons_inj_left a b s).1 h
  have hS : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  have hline {c : ℝ} {P : Set ℂ} {T : Fin (n + 1) → Set ℂ} (hu : u '' {z | z.im = c} = P)
      (hPT : P ⊆ T 0) (hs : s ∈ Sym.pi fun i => T i.succ) :
      MapsTo ((· ::ₛ s) ∘ u) {z | z.im = c} (Sym.pi T) := fun z hz =>
    Sym.cons_mem_pi (hPT (hu ▸ mem_image_of_mem u hz)) hs
  refine ⟨(· ::ₛ s) ∘ u,
    hf.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.mpr (hud.contDiffOn hS)),
    hf.continuous.comp_continuousOn huc, hinj.injOn.bijOn_image.comp huΩ,
    hinj.injOn.bijOn_image.comp hucl, by rw [image_comp, hu₀], by rw [image_comp, hu₁],
    hline hu₀ hα hsα, hline hu₁ hβ hsβ, ?_, fun p hp => ?_⟩
  · have hfc := hf.continuous
    rcases hdir with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact .inl ⟨(hfc.tendsto x).comp hx, (hfc.tendsto y).comp hy⟩
    · exact .inr ⟨(hfc.tendsto y).comp hy, (hfc.tendsto x).comp hx⟩
  -- the moving point `u` is an injective holomorphic map of the open strip onto `Ω`
  · by_cases hpΩ : p ∈ Ω
    · rw [indicator_of_mem hpΩ, Pi.one_apply]
      exact basepointIntersectionNumber_cons_left_eq_one hS hp
        (mdifferentiableOn_iff_differentiableOn.2 hud) huΩ.injOn (huΩ.image_eq.symm ▸ hpΩ)
    · rw [indicator_of_notMem hpΩ]
      exact basepointIntersectionNumber_cons_left_eq_zero hp (huΩ.image_eq.symm ▸ hpΩ)

/-! ### Uniqueness -/

/-- A strip `t ↦ g t ::ₛ s` with constant coordinates outside `Ω`, meeting `V_p` for each `p ∈ Ω`
with multiplicity `1`, takes every point of `Ω` as a value of `g` on the open strip. -/
private theorem surjOn_of_basepointIntersectionNumber_cons_left_eq_indicator {Ω : Set ℂ} {n : ℕ}
    {s : Sym ℂ n} (hsΩ : ∀ p ∈ s, p ∉ Ω) {g : ℂ → ℂ}
    (hdom : ∀ p ∉ s, basepointIntersectionNumber p (fun t => g t ::ₛ s) {z | z.im ∈ Ioo 0 1} =
      Ω.indicator 1 p) :
    SurjOn g {z | z.im ∈ Ioo 0 1} Ω := fun p hp => by
  by_contra hpg
  have h := hdom p fun hps => hsΩ p hps hp
  rw [basepointIntersectionNumber_cons_left_eq_zero (fun hps => hsΩ p hps hp) hpg,
    indicator_of_mem hp, Pi.one_apply] at h
  exact zero_ne_one h

/-- For a holomorphic strip `t ↦ g t ::ₛ s` with limits `x` and `y` at its ends and boundary lines
in `A` and `B`, a value `q` of `g` outside `A`, `B`, `{x, y}` and `s` is taken on the open strip
at most `n_q` times, if `g` is not constant there. -/
private theorem encard_strip_inter_preimage_le_basepointIntersectionNumber {A B : Set ℂ} {n : ℕ}
    {s : Sym ℂ n} {g : ℂ → ℂ} (hgc : ContinuousOn g {z | z.im ∈ Icc 0 1})
    (hgd : DifferentiableOn ℂ g {z | z.im ∈ Ioo 0 1}) (hgA : MapsTo g {z | z.im = 0} A)
    (hgB : MapsTo g {z | z.im = 1} B) {x y : ℂ}
    (hgx : Tendsto g (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
    (hgy : Tendsto g (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y)) {q : ℂ} (hqA : q ∉ A)
    (hqB : q ∉ B) (hqx : q ≠ x) (hqy : q ≠ y) (hqs : q ∉ s) {t₀ : ℂ} (ht₀ : t₀.im ∈ Ioo 0 1)
    (hgt₀ : g t₀ ≠ q) :
    ({z | z.im ∈ Ioo 0 1} ∩ g ⁻¹' {q}).encard ≤
      basepointIntersectionNumber q (fun t => g t ::ₛ s) {z | z.im ∈ Ioo 0 1} := by
  have hSo : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  have hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (fun t => (g t ::ₛ s : Sym ℂ (n + 1)))
        {z | z.im ∈ Ioo 0 1} := by
    let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
    exact ((Sym.contMDiff_cons_left 1 s).mdifferentiable one_ne_zero).comp_mdifferentiableOn
      (mdifferentiableOn_iff_differentiableOn.2 hgd)
  -- The curve meets `V_q` exactly where `g` takes the value `q`, finitely often.
  have hset : {z | z.im ∈ Ioo 0 1} ∩ (fun t => g t ::ₛ s) ⁻¹' Sym.basepointDivisor q =
      {z | z.im ∈ Ioo 0 1} ∩ g ⁻¹' {q} := by
    ext t
    simp [Sym.mem_cons, hqs, eq_comm]
  have hfin := finite_strip_inter_preimage_singleton hgc hgd hgx hgy hqx hqy
    (fun z hz hzq => hqA (hzq ▸ hgA hz)) (fun z hz hzq => hqB (hzq ▸ hgB hz)) ht₀ hgt₀
  rw [← hset]
  exact encard_le_basepointIntersectionNumber (hset ▸ hfin) fun w hw _ =>
    analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw

/-- For a nonconstant holomorphic strip `t ↦ g t ::ₛ s` with limits at its ends, boundary lines in
`A` and `B` with `A ∪ B` of empty interior, and domain `Ω`, the values of `g` taken at most
`Ω.indicator 1 q` times on the open strip are dense: they include every value off `A ∪ B`, the two
limits and the points of `s`. -/
private theorem exists_dense_forall_encard_strip_inter_preimage_le_indicator {Ω A B : Set ℂ}
    (hAB : interior (A ∪ B) = ∅) {n : ℕ} {s : Sym ℂ n} {g : ℂ → ℂ}
    (hgc : ContinuousOn g {z | z.im ∈ Icc 0 1}) (hgd : DifferentiableOn ℂ g {z | z.im ∈ Ioo 0 1})
    (hgA : MapsTo g {z | z.im = 0} A) (hgB : MapsTo g {z | z.im = 1} B) {x y : ℂ}
    (hgx : Tendsto g (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
    (hgy : Tendsto g (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y))
    (hdom : ∀ p ∉ s, basepointIntersectionNumber p (fun t => g t ::ₛ s) {z | z.im ∈ Ioo 0 1} =
      Ω.indicator 1 p)
    (hncst : ¬∃ w, ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, g z = w) :
    ∃ D : Set ℂ, Dense D ∧
      ∀ q ∈ D, ({z | z.im ∈ Ioo 0 1} ∩ g ⁻¹' {q}).encard ≤ Ω.indicator 1 q := by
  refine ⟨(A ∪ B)ᶜ \ ({x, y} ∪ {p | p ∈ s}),
    (interior_eq_empty_iff_dense_compl.1 hAB).sdiff_finite ((toFinite {x, y}).union
      ((s : Multiset ℂ).toFinset.finite_toSet.subset fun p hp => Multiset.mem_toFinset.2 hp)),
    fun q hq => ?_⟩
  simp only [Set.mem_sdiff, mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff,
    mem_ofPred_eq, not_or] at hq
  obtain ⟨⟨hqA, hqB⟩, ⟨hqx, hqy⟩, hqs⟩ := hq
  obtain ⟨t₀, ht₀, hgt₀⟩ : ∃ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, g t ≠ q := by
    by_contra h
    push Not at h
    exact hncst ⟨q, h⟩
  rw [← hdom q hqs]
  exact encard_strip_inter_preimage_le_basepointIntersectionNumber hgc hgd hgA hgB hgx hgy hqA hqB
    hqx hqy hqs ht₀ hgt₀

/-- **The domain of a holomorphic bigon strip determines its image.** Let `Ω` be a bounded open set
whose frontier is a Jordan curve, `A` and `B` sets whose union has empty interior, such as the
curves `α₀` and `β₀` of a Heegaard diagram, and `s` an unordered tuple of points outside `Ω`. Let
`g` be continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, mapping its
lower line into `A` and its upper line into `B`, and with limits at both ends of the strip. If the
disc `t ↦ g t ::ₛ s` in `Sym^(n + 1) ℂ` meets the basepoint divisor `V_p` of each point `p ∉ s`
with multiplicity `1` if `p ∈ Ω` and `0` otherwise, then `g` maps the open strip bijectively onto
`Ω`. -/
theorem bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator {Ω A B : Set ℂ}
    (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    (hAB : interior (A ∪ B) = ∅) {n : ℕ} {s : Sym ℂ n} (hsΩ : ∀ p ∈ s, p ∉ Ω) {g : ℂ → ℂ}
    (hgc : ContinuousOn g {z | z.im ∈ Icc 0 1}) (hgd : DifferentiableOn ℂ g {z | z.im ∈ Ioo 0 1})
    (hgA : MapsTo g {z | z.im = 0} A) (hgB : MapsTo g {z | z.im = 1} B) {x y : ℂ}
    (hgx : Tendsto g (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
    (hgy : Tendsto g (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y))
    (hdom : ∀ p ∉ s, basepointIntersectionNumber p (fun t => g t ::ₛ s) {z | z.im ∈ Ioo 0 1} =
      Ω.indicator 1 p) :
    BijOn g {z | z.im ∈ Ioo 0 1} Ω := by
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  have hsurj := surjOn_of_basepointIntersectionNumber_cons_left_eq_indicator hsΩ hdom
  -- `g` is not constant, as its values fill the open set `Ω`, so it is an open map on `S`.
  have hncst : ¬∃ w, ∀ z ∈ S, g z = w := by
    rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ : Ω.Nonempty := by
      rw [hΩJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩo hΩb]
      exact hΩJ.nonempty_filledHull_sdiff
    have hΩw : Ω ⊆ {w} := fun q hq => by
      obtain ⟨z, hz, rfl⟩ := hsurj hq
      exact hw z hz
    simpa using interior_maximal hΩw hΩo hp
  have hopen : ∀ V ⊆ S, IsOpen V → IsOpen (g '' V) :=
    ((hgd.analyticOnNhd hSo).is_constant_or_isOpen
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected).resolve_left hncst
  -- Off a dense set `D`, each value of `g` is taken at most `n_q ≤ 1` times, and only if it lies
  -- in `Ω`.
  obtain ⟨D, hD, hcount⟩ := exists_dense_forall_encard_strip_inter_preimage_le_indicator hAB hgc
    hgd hgA hgB hgx hgy hdom hncst
  -- The values of `g` in `D` lie in `Ω`, so all its values lie in the closure of `Ω`, and, as they
  -- form an open set, in its interior, which is `Ω`.
  have hmaps : MapsTo g S Ω := by
    have hsub : g '' S ∩ D ⊆ Ω := by
      rintro q ⟨⟨t, ht, rfl⟩, hq⟩
      by_contra hqΩ
      have h := hcount _ hq
      rw [indicator_of_notMem hqΩ, nonpos_iff_eq_zero, encard_eq_zero] at h
      exact eq_empty_iff_forall_notMem.1 h t ⟨ht, mem_singleton _⟩
    have hreg : interior (closure Ω) = Ω := by
      rw [hΩJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩo hΩb, hΩJ.closure_filledHull_sdiff,
        hΩJ.interior_filledHull]
    intro t ht
    rw [← hreg]
    exact interior_maximal ((hD.open_subset_closure_inter (hopen S Subset.rfl hSo)).trans
      (closure_mono hsub)) (hopen S Subset.rfl hSo) (mem_image_of_mem g ht)
  -- Two preimages of one value would give two preimages of a nearby value in `D`.
  have hinj : InjOn g S := by
    intro t₁ ht₁ t₂ ht₂ h12
    by_contra hne
    obtain ⟨V₁, V₂, hV₁, hV₂, ht₁V, ht₂V, hV⟩ := t2_separation hne
    obtain ⟨q, ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, ha₁₂⟩⟩, hq⟩ := hD.inter_open_nonempty _
      ((hopen _ inter_subset_right (hV₁.inter hSo)).inter
        (hopen _ inter_subset_right (hV₂.inter hSo)))
      ⟨g t₁, ⟨t₁, ⟨ht₁V, ht₁⟩, rfl⟩, ⟨t₂, ⟨ht₂V, ht₂⟩, h12.symm⟩⟩
    have h2 : (2 : ℕ∞) ≤ (S ∩ g ⁻¹' {g a₁}).encard := by
      rw [← encard_pair fun h : a₁ = a₂ => disjoint_left.1 hV ha₁.1 (h ▸ ha₂.1)]
      exact encard_le_encard (insert_subset ⟨ha₁.2, mem_singleton _⟩
        (singleton_subset_iff.2 ⟨ha₂.2, ha₁₂⟩))
    have hle : Ω.indicator (1 : ℂ → ℕ∞) (g a₁) ≤ 1 := by by_cases h : g a₁ ∈ Ω <;> simp [h]
    exact absurd ((h2.trans (hcount _ hq)).trans hle) (by norm_num)
  exact ⟨hmaps, hinj, hsurj⟩

/-- **A holomorphic bigon strip is unique up to translation.** Let `Ω` be a bounded open set whose
frontier is a Jordan curve through the distinct points `x` and `y`, `A` and `B` sets whose union
has empty interior, and `s` an unordered tuple of points outside `Ω`. Let `g₁` and `g₂` be
continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, mapping its lower
line into `A` and its upper line into `B`, and tending to `x` as `Re z → -∞` and to `y` as
`Re z → ∞`. If both discs `t ↦ gᵢ t ::ₛ s` meet the basepoint divisor `V_p` of each point `p ∉ s`
with multiplicity `1` if `p ∈ Ω` and `0` otherwise, then `g₁` and `g₂`, and with them the two
discs, differ by a real translation on the closed strip. -/
theorem exists_eqOn_add_of_basepointIntersectionNumber_cons_left_eq_indicator {Ω A B : Set ℂ}
    (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    (hAB : interior (A ∪ B) = ∅) {n : ℕ} {s : Sym ℂ n} (hsΩ : ∀ p ∈ s, p ∉ Ω) {x y : ℂ}
    (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) (hxy : x ≠ y) {g₁ g₂ : ℂ → ℂ}
    (hg₁c : ContinuousOn g₁ {z | z.im ∈ Icc 0 1})
    (hg₁d : DifferentiableOn ℂ g₁ {z | z.im ∈ Ioo 0 1})
    (hg₁A : MapsTo g₁ {z | z.im = 0} A) (hg₁B : MapsTo g₁ {z | z.im = 1} B)
    (hg₁x : Tendsto g₁ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
    (hg₁y : Tendsto g₁ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y))
    (hg₁ : ∀ p ∉ s, basepointIntersectionNumber p (fun t => g₁ t ::ₛ s) {z | z.im ∈ Ioo 0 1} =
      Ω.indicator 1 p)
    (hg₂c : ContinuousOn g₂ {z | z.im ∈ Icc 0 1})
    (hg₂d : DifferentiableOn ℂ g₂ {z | z.im ∈ Ioo 0 1})
    (hg₂A : MapsTo g₂ {z | z.im = 0} A) (hg₂B : MapsTo g₂ {z | z.im = 1} B)
    (hg₂x : Tendsto g₂ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))
    (hg₂y : Tendsto g₂ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y))
    (hg₂ : ∀ p ∉ s, basepointIntersectionNumber p (fun t => g₂ t ::ₛ s) {z | z.im ∈ Ioo 0 1} =
      Ω.indicator 1 p) :
    ∃ c : ℝ, EqOn g₁ (fun z => g₂ (z + c)) {z | z.im ∈ Icc 0 1} := by
  set C := {z : ℂ | z.im ∈ Icc 0 1}
  -- Compare both maps with a strip parametrization `u` of `Ω` from `x` to `y`, which does not
  -- take the values `x` and `y` on the closed strip.
  have hΩc : IsConnected Ω := by
    rw [hΩJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hΩo hΩb]
    exact hΩJ.isConnected_filledHull_sdiff
  obtain ⟨u, huc, hud, huΩ, hucl, -, hux, huy⟩ :=
    exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hx hy hxy
  have hxu : x ∉ u '' C := fun h => (hucl.image_eq ▸ h).2 (mem_insert x {y})
  have hyu : y ∉ u '' C := fun h => (hucl.image_eq ▸ h).2 (mem_insert_of_mem x rfl)
  have hSC : comap re atBot ⊓ 𝓟 {z : ℂ | z.im ∈ Ioo 0 1} ≤ comap re atBot ⊓ 𝓟 C :=
    inf_le_inf_left _ (principal_mono.2 fun z hz => Ioo_subset_Icc_self hz)
  have hSC' : comap re atTop ⊓ 𝓟 {z : ℂ | z.im ∈ Ioo 0 1} ≤ comap re atTop ⊓ 𝓟 C :=
    inf_le_inf_left _ (principal_mono.2 fun z hz => Ioo_subset_Icc_self hz)
  obtain ⟨c₁, hc₁⟩ := exists_eqOn_add_of_bijOn_of_notMem_image hg₁c huc hg₁d hud
    (bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator hΩo hΩb hΩJ hAB hsΩ hg₁c hg₁d
      hg₁A hg₁B hg₁x hg₁y hg₁) huΩ hxy (hg₁x.mono_left hSC) (hg₁y.mono_left hSC') hux huy hxu hyu
  obtain ⟨c₂, hc₂⟩ := exists_eqOn_add_of_bijOn_of_notMem_image hg₂c huc hg₂d hud
    (bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator hΩo hΩb hΩJ hAB hsΩ hg₂c hg₂d
      hg₂A hg₂B hg₂x hg₂y hg₂) huΩ hxy (hg₂x.mono_left hSC) (hg₂y.mono_left hSC') hux huy hxu hyu
  refine ⟨c₁ - c₂, fun z hz => ?_⟩
  have hz' : z + ((c₁ - c₂ : ℝ) : ℂ) ∈ C := by simpa [C] using hz
  dsimp only
  rw [hc₁ hz, hc₂ hz']
  simp only [add_assoc, Complex.ofReal_sub, sub_add_cancel]

end TauCeti
