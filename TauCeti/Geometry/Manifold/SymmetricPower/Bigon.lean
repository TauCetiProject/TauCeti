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
Uniqueness of `v` among all holomorphic discs in its homotopy class, and the surjectivity of its
linearized operator, are not proved here.

## Main results

* `TauCeti.exists_contMDiffOn_bijOn_cons_image_strip`: the bigon disc in `Sym^(n + 1) ℂ` with
  constant coordinates `s`: it is holomorphic on the open strip, maps it bijectively onto the
  tuples `w ::ₛ s` with `w ∈ Ω`, has its lower and upper boundary lines on the products
  `Sym.pi Tα` and `Sym.pi Tβ` of curves through the arcs and through `s`, and runs between the
  generators `x ::ₛ s` and `y ::ₛ s`, and meets the basepoint divisor of each point `p ∉ s` with
  multiplicity `1` if `p ∈ Ω` and `0` otherwise.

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

end TauCeti
