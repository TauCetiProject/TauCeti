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
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Strip.Automorphism
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Count
import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric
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
lie in the closure of `Ω` and are taken at most once. As `Ω` is the interior of its closure, `g`
maps into `Ω`; this and `Ω` being non-empty are all that is used of the Jordan domain `Ω` here.
Two such maps with the same ends are therefore both strip parametrizations of `Ω`, and these
differ by a real translation.

A holomorphic disc with the ends and the domain of an empty bigon keeps its other coordinates at
`s`: every holomorphic strip as below is `t ↦ g t ::ₛ s`. Let `v` be a strip in `Sym^(n + 1) ℂ`,
holomorphic on the open strip and continuous on the closed strip, with its lower and upper boundary
lines on `Sym.pi Tα` and `Sym.pi Tβ` for families of sets whose union has empty interior, and with
limits `x ::ₛ s` and `y ::ₛ s` at its ends. Suppose `n_p(v) = 0` for every point
`p` outside `s` and outside a closed set `K`, such as the closure of `Ω`, which contains `x` but no
point of `s`. Then `v t = g t ::ₛ s` on the closed strip
(`TauCeti.exists_eqOn_cons_of_basepointIntersectionNumber_eq_zero`). Read the points of `v t` as
the roots of the monic polynomial `P_t = ∏_{w ∈ v t} (X - w)`, whose coefficients are holomorphic
in `t`. For a point `q ≠ y` outside `K`, `s` and the sets `Tα i`, `Tβ i`, the function `t ↦ P_t(q)`
does not vanish near the ends or on the boundary lines, so it has finitely many zeros on the open
strip, each counted in `n_q(v) = 0`: it has none. Every point outside `K` and `s` is a limit of
such points `q`, so by Hurwitz's theorem `P_t` does not vanish there either. Hence the points of
`v t` lie in `K` or in `s`. The number of them at a point of `s`, counted with multiplicity, is
then constant in `t` by the continuity of roots, and is read off from `x ::ₛ s` at the negative
end.

Combining the two, the holomorphic disc of an empty bigon is unique up to translation among all
holomorphic strips in `Sym^(n + 1) ℂ` with its ends, its boundary conditions and its domain,
when the points of `s` lie outside the closure of the bigon
(`TauCeti.exists_eqOn_add_of_basepointIntersectionNumber_eq_indicator`). Such a strip is
`t ↦ g t ::ₛ s`; the moving point `g` has its boundary lines on the curves, its limits at the
ends are read off from the sums of the points of `v t`, and its domain is that of `v`, as the
basepoint intersection number only depends on the values of `v` on the open strip
(`TauCeti.basepointIntersectionNumber_congr`). The surjectivity of the linearized operator at
`v` is not derived here.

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
* `TauCeti.exists_eqOn_cons_of_basepointIntersectionNumber_eq_zero`: a holomorphic strip in
  `Sym^(n + 1) ℂ` running between `x ::ₛ s` and `y ::ₛ s`, with domain in a closed set `K`
  containing `x` but no point of `s`, keeps its last `n` points at `s`.
* `TauCeti.exists_eqOn_add_of_basepointIntersectionNumber_eq_indicator`: two holomorphic strips
  in `Sym^(n + 1) ℂ` with the ends, the boundary conditions and the domain of an empty bigon
  differ by a real translation.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §2.
* S. Sarkar and J. Wang, *An algorithmic way to compute Heegaard Floer homologies*,
  Ann. of Math. **171** (2010), 1213–1236, §3.
* L. Ahlfors, *Complex Analysis*, Ch. 5 (Hurwitz's theorem).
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

/-- **The domain of a holomorphic bigon strip determines its image.** Let `Ω` be a non-empty set
that is the interior of its closure, such as a bounded open set whose frontier is a Jordan curve,
`A` and `B` sets whose union has empty interior, such as the curves `α₀` and `β₀` of a Heegaard
diagram, and `s` an unordered tuple of points outside `Ω`. Let
`g` be continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, mapping its
lower line into `A` and its upper line into `B`, and with limits at both ends of the strip. If the
disc `t ↦ g t ::ₛ s` in `Sym^(n + 1) ℂ` meets the basepoint divisor `V_p` of each point `p ∉ s`
with multiplicity `1` if `p ∈ Ω` and `0` otherwise, then `g` maps the open strip bijectively onto
`Ω`. -/
theorem bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator {Ω A B : Set ℂ}
    (hΩ : interior (closure Ω) = Ω) (hΩne : Ω.Nonempty)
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
    obtain ⟨p, hp⟩ := hΩne
    have hΩw : Ω ⊆ {w} := fun q hq => by
      obtain ⟨z, hz, rfl⟩ := hsurj hq
      exact hw z hz
    simpa using interior_maximal hΩw (hΩ ▸ isOpen_interior) hp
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
    intro t ht
    rw [← hΩ]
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
  have hΩc : IsConnected Ω := hΩJ.isConnected_of_isOpen_of_isBounded hΩo hΩb
  have hΩ := hΩJ.interior_closure_eq_of_isOpen_of_isBounded hΩo hΩb
  obtain ⟨u, huc, hud, huΩ, hucl, -, hux, huy⟩ :=
    exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hx hy hxy
  have hxu : x ∉ u '' C := fun h => (hucl.image_eq ▸ h).2 (mem_insert x {y})
  have hyu : y ∉ u '' C := fun h => (hucl.image_eq ▸ h).2 (mem_insert_of_mem x rfl)
  have hSC : comap re atBot ⊓ 𝓟 {z : ℂ | z.im ∈ Ioo 0 1} ≤ comap re atBot ⊓ 𝓟 C :=
    inf_le_inf_left _ (principal_mono.2 fun z hz => Ioo_subset_Icc_self hz)
  have hSC' : comap re atTop ⊓ 𝓟 {z : ℂ | z.im ∈ Ioo 0 1} ≤ comap re atTop ⊓ 𝓟 C :=
    inf_le_inf_left _ (principal_mono.2 fun z hz => Ioo_subset_Icc_self hz)
  obtain ⟨c₁, hc₁⟩ := exists_eqOn_add_of_bijOn_of_notMem_image hg₁c huc hg₁d hud
    (bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator hΩ hΩc.nonempty hAB hsΩ hg₁c
      hg₁d hg₁A hg₁B hg₁x hg₁y hg₁) huΩ hxy (hg₁x.mono_left hSC) (hg₁y.mono_left hSC') hux huy hxu
    hyu
  obtain ⟨c₂, hc₂⟩ := exists_eqOn_add_of_bijOn_of_notMem_image hg₂c huc hg₂d hud
    (bijOn_of_basepointIntersectionNumber_cons_left_eq_indicator hΩ hΩc.nonempty hAB hsΩ hg₂c
      hg₂d hg₂A hg₂B hg₂x hg₂y hg₂) huΩ hxy (hg₂x.mono_left hSC) (hg₂y.mono_left hSC') hux huy hxu
    hyu
  refine ⟨c₁ - c₂, fun z hz => ?_⟩
  have hz' : z + ((c₁ - c₂ : ℝ) : ℂ) ∈ C := by simpa [C] using hz
  dsimp only
  rw [hc₁ hz, hc₂ hz']
  simp only [add_assoc, Complex.ofReal_sub, sub_add_cancel]

/-! ### Every holomorphic disc in the class of the bigon -/

section Constant

variable {n : ℕ} {v : ℂ → Sym ℂ (n + 1)}

/-- The monic polynomial `∏_{a ∈ w ::ₛ s} (X - a)` does not vanish at a point `q` other than `w`
and outside `s`. -/
private theorem eval_toMonic_cons_ne_zero {s : Sym ℂ n} {q w : ℂ} (hw : q ≠ w) (hqs : q ∉ s) :
    (Sym.toMonic (w ::ₛ s) : Polynomial ℂ).eval q ≠ 0 := fun h0 =>
  (Sym.mem_cons.1 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))).elim hw hqs

/-- A holomorphic strip `v` in `Sym^(n + 1) ℂ`, with boundary lines on `Sym.pi Tα` and on
`Sym.pi Tβ` and limits `x ::ₛ s` and `y ::ₛ s` at its ends, does not pass, on the open strip,
through a point `q` outside `{x, y}`, `s` and all the sets `Tα i` and `Tβ i` at which its basepoint
intersection number vanishes: its intersections with `V_q` are finitely many, as the values of
`t ↦ ∏_{w ∈ v t} (q - w)` near the ends and on the boundary lines are not zero, so each of them
counts. -/
private theorem notMem_of_basepointIntersectionNumber_eq_zero {s : Sym ℂ n}
    {Tα Tβ : Fin (n + 1) → Set ℂ} (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {x y : ℂ} (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s))) {q : ℂ}
    (hqx : q ≠ x) (hqy : q ≠ y) (hqs : q ∉ s) (hqα : ∀ i, q ∉ Tα i) (hqβ : ∀ i, q ∉ Tβ i)
    (hq : basepointIntersectionNumber q v {z | z.im ∈ Ioo 0 1} = 0) {z : ℂ}
    (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) : q ∉ v z := by
  have hSo : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  set h : ℂ → ℂ := fun t => (Sym.toMonic (v t) : Polynomial ℂ).eval q
  have hΦ := Sym.continuous_eval_toMonic_const (n := n + 1) q
  have hline {c : ℝ} {T : Fin (n + 1) → Set ℂ} (hqT : ∀ i, q ∉ T i)
      (hvT : MapsTo v {z | z.im = c} (Sym.pi T)) (t : ℂ) (ht : t.im = c) : h t ≠ 0 := fun h0 =>
    Set.disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hqT)
      (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))) (hvT ht)
  obtain ⟨t₀, ht₀, hht₀⟩ := exists_mem_strip_of_eventually
    (((hΦ.tendsto _).comp hvx).eventually_ne (eval_toMonic_cons_ne_zero hqx hqs))
  have hfin := finite_strip_inter_preimage_singleton (hΦ.comp_continuousOn hvc)
    (Sym.differentiableOn_eval_toMonic hvd q) ((hΦ.tendsto _).comp hvx) ((hΦ.tendsto _).comp hvy)
    (eval_toMonic_cons_ne_zero hqx hqs).symm (eval_toMonic_cons_ne_zero hqy hqs).symm
    (hline hqα hvα) (hline hqβ hvβ) ht₀ hht₀
  have hset : {z : ℂ | z.im ∈ Ioo 0 1} ∩ v ⁻¹' Sym.basepointDivisor q =
      {z : ℂ | z.im ∈ Ioo 0 1} ∩ h ⁻¹' {0} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, Sym.mem_basepointDivisor, mem_singleton_iff,
      ← Sym.mem_coe, Sym.mem_iff_isRoot, Polynomial.IsRoot.def, h]
  exact fun hqz => (basepointIntersectionNumber_eq_zero_iff (hset ▸ hfin) fun w hw _ =>
    analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw).1 hq z hz
      (Sym.mem_basepointDivisor.2 hqz)

/-- Under the hypotheses of `TauCeti.exists_eqOn_cons_of_basepointIntersectionNumber_eq_zero`,
each tuple `v z` on the open strip consists of points of `K` and of `s`. This is Hurwitz's
theorem: a point `p₀` of `v z₀` outside `K` and `s` is a limit of points `q` outside the sets
`Tα i` and `Tβ i`, which `v` misses, so the functions `z ↦ ∏_{w ∈ v z} (q - w)`, which have no
zeros, converge to one that vanishes at `z₀` without vanishing identically. -/
private theorem mem_or_mem_of_basepointIntersectionNumber_eq_zero {K : Set ℂ} (hK : IsClosed K)
    {s : Sym ℂ n} {Tα Tβ : Fin (n + 1) → Set ℂ} (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅)
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {x y : ℂ} (hx : x ∈ K)
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s)))
    (hdom : ∀ p ∉ K, p ∉ s → basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) {p₀ : ℂ} (hp₀ : p₀ ∈ v z₀) :
    p₀ ∈ K ∨ p₀ ∈ s := by
  by_contra hcon
  obtain ⟨hp₀K, hp₀s⟩ := not_or.1 hcon
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  set H : ℂ → ℂ → ℂ := fun q z => (Sym.toMonic (v z) : Polynomial ℂ).eval q
  -- The points outside `K`, `s`, the curves and `{y}`, at none of which `v` passes.
  set D : Set ℂ := (K ∪ {p | p ∈ s})ᶜ ∩ (((⋃ i, Tα i) ∪ ⋃ i, Tβ i)ᶜ \ {y})
  have hD : ∀ q ∈ D, ∀ z ∈ S, H q z ≠ 0 := by
    intro q hq z hz
    simp only [D, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_ofPred_eq, mem_singleton_iff] at hq
    obtain ⟨⟨hqK, hqs⟩, ⟨hqα, hqβ⟩, hqy⟩ := hq
    rw [Ne, ← Polynomial.IsRoot.def, ← Sym.mem_iff_isRoot, Sym.mem_coe]
    exact notMem_of_basepointIntersectionNumber_eq_zero hvc hvd hvα hvβ hvx hvy
      (fun h : q = x => hqK (h ▸ hx)) hqy hqs hqα hqβ (hdom q hqK hqs) hz
  -- As the curves have empty interior, `p₀` is a limit of points of `D`.
  have hcl : p₀ ∈ closure D :=
    ((interior_eq_empty_iff_dense_compl.1 hT).sdiff_singleton y).open_subset_closure_inter
      (hK.union (Multiset.finite_toSet (s : Multiset ℂ)).isClosed).isOpen_compl
      (show p₀ ∈ (K ∪ {p | p ∈ s})ᶜ from fun h => h.elim hp₀K hp₀s)
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  -- `H p₀` does not vanish identically, as it does not vanish near the negative end.
  have hnc : ¬∀ z ∈ S, H p₀ z = 0 := fun h0 => by
    obtain ⟨z, hz, hne⟩ := exists_mem_strip_of_eventually
      (((Sym.continuous_eval_toMonic_const p₀).tendsto (x ::ₛ s)).comp hvx |>.eventually_ne
        (eval_toMonic_cons_ne_zero (fun h : p₀ = x => hp₀K (h ▸ hx)) hp₀s))
    exact hne (h0 z hz)
  exact hurwitz_forall_ne hSo ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected
    (.of_forall fun q => Sym.differentiableOn_eval_toMonic hvd q)
    (Sym.tendstoLocallyUniformlyOn_eval_toMonic hSo (hvc.mono fun _ ht => Ioo_subset_Icc_self ht)
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hD).frequently hnc z₀ hz₀
    (Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hp₀)).eq_zero

/-- If each tuple `v z` on the open strip consists of points of a closed set `K` and of `s`, with
`s` outside `K`, and `v` tends to `x ::ₛ s` at the negative end for some `x ∈ K`, then `v z`
contains each point `q` of `s` exactly as often as `s` does. The number of points of `v z` at `q`,
counted with multiplicity, is locally constant in `z`, as the other points of `v z` stay in a
closed set away from `q`, and near the negative end it is that of `x ::ₛ s`. -/
private theorem count_eq_of_forall_mem_or_mem {K : Set ℂ} (hK : IsClosed K) {s : Sym ℂ n}
    (hsK : ∀ p ∈ s, p ∉ K) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1}) {x : ℂ} (hx : x ∈ K)
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hroots : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w ∈ v z, w ∈ K ∨ w ∈ s) {q : ℂ} (hq : q ∈ s)
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :
    (v z : Multiset ℂ).count q = (s : Multiset ℂ).count q := by
  classical
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  -- The tuples of the open strip, with the tuple at its negative end, form a connected set.
  set P := insert (x ::ₛ s) (v '' S)
  have hP : IsPreconnected P := by
    have hS : IsPreconnected (v '' S) :=
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected.image v
        (hvc.mono fun t ht => Ioo_subset_Icc_self ht)
    refine hS.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨?_, subset_closure⟩)
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨t, ht, htN⟩ := exists_mem_strip_of_eventually (hvx hN)
    exact ⟨v t, htN, mem_image_of_mem v ht⟩
  -- Their points lie in `{q}` or in the closed set `K ∪ (s \ {q})`, which does not contain `q`.
  set V : Set ℂ := K ∪ ({p | p ∈ s} \ {q})
  have hV : IsClosed V := hK.union (Multiset.finite_toSet (s : Multiset ℂ)).sdiff.isClosed
  have hUV : SeparatedNhds {q} V := normal_separation isClosed_singleton hV
    (disjoint_singleton_left.2 fun h => h.elim (hsK q hq) fun h => h.2 rfl)
  have hroots' : ∀ m ∈ P, ∀ w ∈ (Sym.toMonic m : Polynomial ℂ).roots, w ∈ {q} ∪ V := by
    rintro m hm w hw
    rw [Sym.roots_toMonic, Sym.mem_coe] at hw
    have hKs : w ∈ K ∨ w ∈ s := by
      rcases hm with rfl | ⟨t, ht, rfl⟩
      · exact (Sym.mem_cons.1 hw).imp (fun h : w = x => h ▸ hx) id
      · exact hroots t ht w hw
    by_cases hwq : w = q
    · exact .inl hwq
    · exact .inr (hKs.imp id fun hws => ⟨hws, hwq⟩)
  have h := Polynomial.countP_roots_eq_of_isPreconnected
    (F := fun m : Sym ℂ (n + 1) => (Sym.toMonic m : Polynomial ℂ)) hP (n := n + 1)
    (fun _ _ i hi => ((continuous_const.mul (Sym.continuous_esymm (n + 1 - i))).congr
      fun m' => (Sym.coeff_toMonic m' hi).symm).continuousAt)
    (fun _ _ => .of_forall fun m' => by
      rw [Polynomial.degree_eq_natDegree (Sym.monic_toMonic m').ne_zero, Sym.natDegree_toMonic])
    hUV hroots' (mem_insert_of_mem _ (mem_image_of_mem v hz)) (mem_insert _ _)
  have hcount (m : Multiset ℂ) : m.countP (· ∈ ({q} : Set ℂ)) = m.count q := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
    exact congrArg _ (Multiset.filter_congr fun w _ => by simp [eq_comm])
  simp only [Sym.roots_toMonic, Sym.coe_cons] at h
  rw [← hcount, ← hcount, h,
    Multiset.countP_cons_of_neg _ fun h => hsK q hq (by rwa [← mem_singleton_iff.1 h])]

/-- An unordered `(n + 1)`-tuple `m` of points of `ℂ` which contains each point of the `n`-tuple
`s` exactly as often as `s` does, and otherwise only points of a set `K`, is `w ::ₛ s` for the point
`w = ∑ m - ∑ s`, which lies in `K`. -/
private theorem eq_cons_and_mem_of_count_eq {K : Set ℂ} {s : Sym ℂ n} {m : Sym ℂ (n + 1)}
    (hm : ∀ w ∈ m, w ∈ K ∨ w ∈ s)
    (hcount : ∀ q ∈ s, (m : Multiset ℂ).count q = (s : Multiset ℂ).count q) :
    m = ((m : Multiset ℂ).sum - (s : Multiset ℂ).sum) ::ₛ s ∧
      (m : Multiset ℂ).sum - (s : Multiset ℂ).sum ∈ K := by
  have hle : (s : Multiset ℂ) ≤ m := Multiset.le_iff_count.2 fun a => by
    by_cases ha : a ∈ s
    · exact (hcount a ha).ge
    · simp [Multiset.count_eq_zero_of_notMem (Sym.mem_coe.not.2 ha)]
  obtain ⟨w, rfl⟩ := Sym.exists_eq_cons_of_coe_le hle
  have hw : ((w ::ₛ s : Sym ℂ (n + 1)) : Multiset ℂ).sum - (s : Multiset ℂ).sum = w := by
    rw [Sym.coe_cons, Multiset.sum_cons, add_sub_cancel_right]
  rw [hw]
  refine ⟨rfl, (hm w (Sym.mem_cons_self w s)).resolve_right fun hws => ?_⟩
  have h := hcount w hws
  rw [Sym.coe_cons, Multiset.count_cons_self] at h
  omega

/-- **A holomorphic strip with domain off its constant coordinates keeps them fixed.** Let `K` be
a closed subset of `ℂ`, such as the closure of a bigon, `s` an unordered `n`-tuple of points
outside `K`, and `Tα` and `Tβ` families of `n + 1` sets, such as the `α`- and `β`-curves of a
Heegaard diagram, whose union has empty interior. Let `v` be a strip in `Sym^(n + 1) ℂ`,
continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with lower line on
`Sym.pi Tα`, upper line on `Sym.pi Tβ`, and limits `x ::ₛ s` and `y ::ₛ s` at its ends, where
`x ∈ K`. If `v` meets the basepoint divisor `V_p` with multiplicity `0` for each point `p`
outside `K` and `s`, then `v` moves only one point, inside `K`, and keeps the others at `s`:
`v t = g t ::ₛ s` on the closed strip, with `g` continuous on the closed strip and holomorphic on
the open strip. -/
theorem exists_eqOn_cons_of_basepointIntersectionNumber_eq_zero {K : Set ℂ} (hK : IsClosed K)
    {s : Sym ℂ n} (hsK : ∀ p ∈ s, p ∉ K) {Tα Tβ : Fin (n + 1) → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {x y : ℂ} (hx : x ∈ K)
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s)))
    (hdom : ∀ p ∉ K, p ∉ s → basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ g {z | z.im ∈ Ioo 0 1} ∧ MapsTo g {z | z.im ∈ Ioo 0 1} K ∧
      EqOn v (fun t => g t ::ₛ s) {z | z.im ∈ Icc 0 1} := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
  have hroots (z) (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) (w) (hw : w ∈ v z) :=
    mem_or_mem_of_basepointIntersectionNumber_eq_zero hK hT hvc hvd hvα hvβ hx hvx hvy hdom hz hw
  -- The moving point is the sum of the points of `v z` minus that of `s`.
  set g : ℂ → ℂ := fun z => (v z : Multiset ℂ).sum - (s : Multiset ℂ).sum
  have hcons : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, v z = g z ::ₛ s ∧ g z ∈ K := fun z hz =>
    eq_cons_and_mem_of_count_eq (hroots z hz) fun _ hq =>
      count_eq_of_forall_mem_or_mem hK hsK hvc hx hvx hroots hq hz
  -- `g` is continuous, and holomorphic as the sum of the points of `v z` is minus the coefficient
  -- of `X ^ n` in their monic polynomial.
  have hgc : ContinuousOn g {z | z.im ∈ Icc 0 1} := by
    have h := (Sym.continuous_sum_map (n := n + 1) continuous_id).comp_continuousOn hvc
    simp only [Function.comp_def, Multiset.map_id] at h
    exact h.sub continuousOn_const
  have hgd : DifferentiableOn ℂ g {z | z.im ∈ Ioo 0 1} := by
    have hc := Sym.mdifferentiableOn_iff_differentiableOn_coeffEquiv.1 hvd
    exact ((differentiableOn_pi.1 hc (Fin.last n)).neg.sub_const (s : Multiset ℂ).sum).congr
      fun z _ => by simp only [g, Sym.coeffEquiv_apply_last, Pi.neg_apply, neg_neg]
  refine ⟨g, hgc, hgd, fun z hz => (hcons z hz).2, ?_⟩
  -- The identity `v = g ::ₛ s` extends from the open strip to the closed strip by continuity.
  have hclosure : {z : ℂ | z.im ∈ Icc 0 1} ⊆ closure {z : ℂ | z.im ∈ Ioo 0 1} := by
    simp only [← mem_preimage, ofPred_mem_eq]
    rw [closure_preimage_im, closure_Ioo zero_ne_one]
  exact EqOn.of_subset_closure (fun z hz => (hcons z hz).1) hvc
    ((Sym.contMDiff_cons_left 1 s).continuous.comp_continuousOn hgc)
    (fun z hz => Ioo_subset_Icc_self hz) hclosure

/-- A holomorphic strip in `Sym^(n + 1) ℂ` in the class of an empty bigon `Ω`, with points `s`
outside the closure of `Ω`, is `t ↦ g t ::ₛ s` for a strip `g` in `ℂ` which satisfies the
hypotheses of `TauCeti.exists_eqOn_add_of_basepointIntersectionNumber_cons_left_eq_indicator`
for the sets `⋃ i, Tα i` and `⋃ i, Tβ i`. -/
private theorem exists_eqOn_cons_of_basepointIntersectionNumber_eq_indicator {Ω : Set ℂ}
    {s : Sym ℂ n} (hsΩ : ∀ p ∈ s, p ∉ closure Ω) {Tα Tβ : Fin (n + 1) → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {x y : ℂ} (hx : x ∈ closure Ω)
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s)))
    (hdom : ∀ p ∉ s, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    ∃ g : ℂ → ℂ, ContinuousOn g {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ g {z | z.im ∈ Ioo 0 1} ∧
      MapsTo g {z | z.im = 0} (⋃ i, Tα i) ∧ MapsTo g {z | z.im = 1} (⋃ i, Tβ i) ∧
      Tendsto g (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x) ∧
      Tendsto g (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y) ∧
      (∀ p ∉ s, basepointIntersectionNumber p (fun t => g t ::ₛ s) {z | z.im ∈ Ioo 0 1} =
        Ω.indicator 1 p) ∧
      EqOn v (fun t => g t ::ₛ s) {z | z.im ∈ Icc 0 1} := by
  set C := {z : ℂ | z.im ∈ Icc 0 1}
  obtain ⟨g, hgc, hgd, -, hvg⟩ := exists_eqOn_cons_of_basepointIntersectionNumber_eq_zero
    isClosed_closure hsΩ hT hvc hvd hvα hvβ hx hvx hvy fun p hp hps => by
      rw [hdom p hps, indicator_of_notMem fun h => hp (subset_closure h)]
  -- On a boundary line, the moving point `g t` of `v t ∈ Sym.pi T` lies in some `T i`.
  have hline {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {T : Fin (n + 1) → Set ℂ}
      (hvT : MapsTo v {z | z.im = c} (Sym.pi T)) : MapsTo g {z | z.im = c} (⋃ i, T i) := by
    intro t ht
    have htC : t ∈ C := by
      simp only [C, mem_ofPred_eq]
      rw [show t.im = c from ht]
      exact hc
    have hmem := hvT ht
    rw [hvg htC] at hmem
    by_contra hgT
    simp only [mem_iUnion, not_exists] at hgT
    exact disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hgT)
      (Sym.mem_basepointDivisor.2 (Sym.mem_cons_self _ _)) hmem
  -- At an end, `g t` is the sum of the points of `v t` minus that of `s`, and so has a limit.
  have hend (a : ℂ) {l : Filter ℂ} (hl : C ∈ l) (hv : Tendsto v l (𝓝 (a ::ₛ s))) :
      Tendsto g l (𝓝 a) := by
    have h := ((((Sym.continuous_sum_map (n := n + 1) continuous_id).tendsto _).comp hv).sub_const
      (s : Multiset ℂ).sum)
    simp only [Function.comp_def, Multiset.map_id, Sym.coe_cons, Multiset.sum_cons,
      add_sub_cancel_right] at h
    refine h.congr' (eventually_of_mem hl fun t ht => ?_)
    rw [hvg ht, Sym.coe_cons, Multiset.sum_cons, add_sub_cancel_right]
  refine ⟨g, hgc, hgd, hline ⟨le_rfl, zero_le_one⟩ hvα, hline ⟨zero_le_one, le_rfl⟩ hvβ,
    hend x (mem_inf_of_right (mem_principal_self C)) hvx,
    hend y (mem_inf_of_right (mem_principal_self C)) hvy, fun p hp => ?_, hvg⟩
  exact (basepointIntersectionNumber_congr (isOpen_Ioo.preimage continuous_im) subset_rfl
    fun t ht => hvg (Ioo_subset_Icc_self ht)).symm.trans (hdom p hp)

/-- **The holomorphic disc of an empty bigon is unique up to translation.** Let `Ω` be a bounded
open set whose frontier is a Jordan curve through the distinct points `x` and `y`, `s` an
unordered `n`-tuple of points outside the closure of `Ω`, and `Tα` and `Tβ` families of `n + 1`
sets, such as the `α`- and `β`-curves of a Heegaard diagram, whose union has empty interior. Let
`v₁` and `v₂` be strips in `Sym^(n + 1) ℂ`, continuous on the closed strip `0 ≤ Im z ≤ 1` and
holomorphic on the open strip, with lower line on `Sym.pi Tα`, upper line on `Sym.pi Tβ`, and
limits `x ::ₛ s` and `y ::ₛ s` at the negative and the positive end. If both meet the basepoint
divisor `V_p` of each point `p ∉ s` with multiplicity `1` if `p ∈ Ω` and `0` otherwise, then they
differ by a real translation on the closed strip.

Unlike `TauCeti.exists_eqOn_add_of_basepointIntersectionNumber_cons_left_eq_indicator`, the discs
are not assumed to keep their last `n` points at `s`. -/
theorem exists_eqOn_add_of_basepointIntersectionNumber_eq_indicator {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω)) {s : Sym ℂ n}
    (hsΩ : ∀ p ∈ s, p ∉ closure Ω) {Tα Tβ : Fin (n + 1) → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) {x y : ℂ} (hx : x ∈ frontier Ω)
    (hy : y ∈ frontier Ω) (hxy : x ≠ y) {v₁ v₂ : ℂ → Sym ℂ (n + 1)}
    (hv₁c : ContinuousOn v₁ {z | z.im ∈ Icc 0 1})
    (hv₁d : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v₁ {z | z.im ∈ Ioo 0 1})
    (hv₁α : MapsTo v₁ {z | z.im = 0} (Sym.pi Tα)) (hv₁β : MapsTo v₁ {z | z.im = 1} (Sym.pi Tβ))
    (hv₁x : Tendsto v₁ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hv₁y : Tendsto v₁ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s)))
    (hv₁ : ∀ p ∉ s, basepointIntersectionNumber p v₁ {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p)
    (hv₂c : ContinuousOn v₂ {z | z.im ∈ Icc 0 1})
    (hv₂d : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + 1)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v₂ {z | z.im ∈ Ioo 0 1})
    (hv₂α : MapsTo v₂ {z | z.im = 0} (Sym.pi Tα)) (hv₂β : MapsTo v₂ {z | z.im = 1} (Sym.pi Tβ))
    (hv₂x : Tendsto v₂ (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (x ::ₛ s)))
    (hv₂y : Tendsto v₂ (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (y ::ₛ s)))
    (hv₂ : ∀ p ∉ s, basepointIntersectionNumber p v₂ {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    ∃ c : ℝ, EqOn v₁ (fun z => v₂ (z + c)) {z | z.im ∈ Icc 0 1} := by
  have hxΩ := frontier_subset_closure hx
  -- Both discs move one point `gᵢ t` and keep the others at `s`; the moving points are
  -- strip parametrizations of the bigon, which differ by a translation.
  obtain ⟨g₁, hg₁c, hg₁d, hg₁α, hg₁β, hg₁x, hg₁y, hg₁, hvg₁⟩ :=
    exists_eqOn_cons_of_basepointIntersectionNumber_eq_indicator hsΩ hT hv₁c hv₁d hv₁α hv₁β hxΩ
      hv₁x hv₁y hv₁
  obtain ⟨g₂, hg₂c, hg₂d, hg₂α, hg₂β, hg₂x, hg₂y, hg₂, hvg₂⟩ :=
    exists_eqOn_cons_of_basepointIntersectionNumber_eq_indicator hsΩ hT hv₂c hv₂d hv₂α hv₂β hxΩ
      hv₂x hv₂y hv₂
  obtain ⟨c, hc⟩ := exists_eqOn_add_of_basepointIntersectionNumber_cons_left_eq_indicator hΩo hΩb
    hΩJ hT (fun p hp hpΩ => hsΩ p hp (subset_closure hpΩ)) hx hy hxy hg₁c hg₁d hg₁α hg₁β hg₁x
    hg₁y hg₁ hg₂c hg₂d hg₂α hg₂β hg₂x hg₂y hg₂
  refine ⟨c, fun z hz => ?_⟩
  have hz' : z + (c : ℂ) ∈ {z : ℂ | z.im ∈ Icc 0 1} := by simpa using hz
  simp only [hvg₁ hz, hvg₂ hz', hc hz]

end Constant

end TauCeti
