/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction

/-!
# Convergence of maps given by local smooth families

A family of `C^n` maps `M → F` which is jointly `C^n` in the point of `M` and in a parameter in a
manifold `P` is continuous for the weak Whitney topology
(`ContMDiff.continuous_manifoldWeakWhitney`).
This file proves a local form of that statement for maps to a normed space
(`ContMDiffMap.tendsto_manifoldWeakWhitney_of_eventually_contMDiffAt`). Let `s` be a family of maps
indexed by a set `X` with a filter `l`, and let `c : X → P` tend to `p₀` along `l`. If near every
point of `M` the map `s a` is, for `a` far along `l`, the member `f (c a)` of a family `f` defined
and jointly `C^n` only near `p₀` and that point, and `s₀` is the member `f p₀`, then `s a` tends to
`s₀`.

The local families need not agree with each other for parameters outside the range of `c`, so that
the range of `c` may be a singular subset of `P`. For instance, connection forms parametrized by the
representations of a finitely generated group are given by local formulas which are smooth in the
values of the representation at the generators, for arbitrary tuples of such values.

## Main results

* `ContMDiffMap.tendsto_manifoldWeakWhitney_of_eventually_contMDiffAt`: convergence in the weak
  Whitney topology for maps given near every point by a jointly `C^n` family.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, for the weak topology.
-/

public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} [IsManifold I n M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' n P]

/-- **Convergence of maps given by local smooth families.** Let `c : X → P` tend to `p₀` along `l`.
Suppose that every point `x₀` of `M` has a neighbourhood `W` on which the maps `s a`, for `a`
eventually along `l`, are the members `f (c a)`, and `s₀` is the member `f p₀`, of a family `f`
which is jointly `C^n` near `(p₀, x₀)`. Then `s a` tends to `s₀` along `l` in the weak Whitney
topology. -/
theorem tendsto_manifoldWeakWhitney_of_eventually_contMDiffAt
    {X : Type*} {l : Filter X} {s : X → C^n⟮I, M; 𝓘(𝕜, F), F⟯} {s₀ : C^n⟮I, M; 𝓘(𝕜, F), F⟯}
    {c : X → P} {p₀ : P} (hc : Tendsto c l (𝓝 p₀))
    (h : ∀ x₀ : M, ∃ f : P → M → F,
      (∀ᶠ z in 𝓝 (p₀, x₀), ContMDiffAt (I'.prod I) 𝓘(𝕜, F) n (Function.uncurry f) z) ∧
      ∃ W ∈ 𝓝 x₀, (∀ x ∈ W, s₀ x = f p₀ x) ∧ ∀ᶠ a in l, ∀ x ∈ W, s a x = f (c a) x) :
    Tendsto s l (𝓝 s₀) := by
  choose f hf W hW hW₀ hWl using h
  -- Shrink the domains of the local families to products `Q m × R m` of open sets.
  have key (m : M) : ∃ (Q : Opens P) (R : Opens M), p₀ ∈ Q ∧ m ∈ R ∧ (R : Set M) ⊆ W m ∧
      ∀ z ∈ (Q : Set P) ×ˢ (R : Set M),
        ContMDiffAt (I'.prod I) 𝓘(𝕜, F) n (Function.uncurry (f m)) z := by
    obtain ⟨Q, hQ, R, hR, hQR⟩ := mem_nhds_prod_iff.1 (hf m)
    obtain ⟨Q', hQ', hQo, hpQ⟩ := mem_nhds_iff.1 hQ
    obtain ⟨R', hR', hRo, hmR⟩ := mem_nhds_iff.1 (inter_mem hR (hW m))
    exact ⟨⟨Q', hQo⟩, ⟨R', hRo⟩, hpQ, hmR, fun x hx ↦ (hR' hx).2,
      fun z hz ↦ hQR ⟨hQ' hz.1, (hR' hz.2).1⟩⟩
  choose Q R hpQ hmR hRW hQR using key
  rw [(isInducing_restrict R fun m ↦ ⟨m, hmR m⟩).tendsto_nhds_iff, tendsto_pi_nhds]
  intro m
  have hsm : ContMDiff (I'.prod I) 𝓘(𝕜, F) n fun z : Q m × R m ↦ f m z.1 z.2 := fun z ↦
    (hQR m (z.1, z.2) ⟨z.1.property, z.2.property⟩).comp z
      ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk
        (contMDiff_subtypeVal.comp contMDiff_snd)).contMDiffAt
  let g : Q m → C^n⟮I, R m; 𝓘(𝕜, F), F⟯ := fun q ↦
    ⟨fun x ↦ f m q x, hsm.comp (contMDiff_const.prodMk contMDiff_id)⟩
  -- The family at `m` depends continuously on the parameter in `Q m`.
  have hg : Continuous g := ContMDiff.continuous_manifoldWeakWhitney (I' := I') hsm
  have hcQ : ∀ᶠ a in l, c a ∈ Q m := hc ((Q m).isOpen.mem_nhds (hpQ m))
  classical
  let c' : X → Q m := fun a ↦ if h : c a ∈ Q m then ⟨c a, h⟩ else ⟨p₀, hpQ m⟩
  have hc' : Tendsto c' l (𝓝 ⟨p₀, hpQ m⟩) := tendsto_subtype_rng.2 <| hc.congr' <|
    hcQ.mono fun a ha ↦ by simp [c', ha]
  have hs₀ : s₀.restrict (R m) = g ⟨p₀, hpQ m⟩ :=
    ContMDiffMap.ext fun x ↦
      (s₀.restrict_apply (R m) x).trans (hW₀ m x (hRW m x.property))
  simp only [Function.comp_def, hs₀]
  refine ((hg.tendsto _).comp hc').congr' ?_
  filter_upwards [hcQ, hWl m] with a ha haW
  have hca : c' a = ⟨c a, ha⟩ := dite_eq_left ha
  rw [Function.comp_apply, hca]
  exact ContMDiffMap.ext fun x ↦
    ((restrict_apply _ (R m) x).trans (haW x (hRW m x.property))).symm

end ContMDiffMap
