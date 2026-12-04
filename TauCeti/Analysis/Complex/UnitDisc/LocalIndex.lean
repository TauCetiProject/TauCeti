/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Analysis.Complex.UnitDisc.Subdisc
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Ball.Radial.ProperExtension
import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# Local indices of self-maps of the open unit disc

The open unit disc `𝔻` is a connected manifold of dimension `2`, so for any of its homological
orientations `o` a self-map `φ : 𝔻 → 𝔻` has a local index `o.localIndex o φ x` at every point `x`
isolated in its fibre (`TauCeti.HomologicalOrientation.localIndex`), and a proper self-map has a
degree. This file relates the two, for the reparametrizations of discs that occur in positive
cohomology assignments (`TauCeti.PositiveCohomologyAssignment`).

**Round subdiscs.** The round subdisc maps `z ↦ c + r z`, `r > 0`
(`TauCeti.Complex.UnitDisc.subdisc`), preserve every orientation of `𝔻`
(`TauCeti.HomologicalOrientation.comap_subdisc`), since they preserve the complex orientation and
every orientation of the connected `𝔻` is that one or its reversal. So they have local index `1`
everywhere (`TauCeti.HomologicalOrientation.localIndex_subdisc`).

**Proper extensions.** A self-map `φ` of `𝔻` for which `x` is isolated in its fibre `φ⁻¹(φ x)`
agrees near `x` with a proper self-map `θ` of `𝔻` whose fibre over `φ x` is `{x}`
(`TauCeti.Complex.UnitDisc.exists_isProperMap_eventuallyEq_preimage_eq`). Through a homeomorphism
`𝔻 ≃ ℂ`, this is the proper radial extension of a map of `ℂ` from a closed ball isolating the point
(`ContinuousMap.exists_isProperMap_eventuallyEq_preimage_eq`). The degree of `θ` is then the
local index of `φ` at `x`, for every orientation of `𝔻`. This is how the local index of a
reparametrization, which need not be proper, enters the degree law of a positive cohomology
assignment, which is stated for proper reparametrizations of the whole disc.

## Main results

* `TauCeti.HomologicalOrientation.localIndex_subdisc`: round subdisc maps have local index `1`.
* `TauCeti.Complex.UnitDisc.exists_isProperMap_eventuallyEq_preimage_eq`: a self-map of `𝔻` with `x`
  isolated in its fibre agrees near `x` with a proper self-map with fibre `{x}`, whose degree is
  the local index at `x`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Complex.UnitDisc
open Complex.UnitDisc TauCeti.Complex.UnitDisc

namespace TauCeti.HomologicalOrientation

variable {c : ℂ} {r : ℝ} {hc : ‖c‖ + r ≤ 1} {hr : 0 < r}

/-- **Round subdiscs preserve orientations.** Pulling an orientation of `𝔻` back along a round
subdisc map `z ↦ c + r z`, `r > 0`, gives it back: the map preserves the complex orientation, and
every orientation of the connected disc is the complex one or its reversal. -/
@[simp]
theorem comap_subdisc (o : HomologicalOrientation 𝔻 ℂ 2) :
    o.comap (isOpenEmbedding_subdisc (hc := hc) (hr := hr)) = o := by
  set O := (complexHomologicalOrientation ℂ).comap isOpenEmbedding_coe
  have hO : O.comap (isOpenEmbedding_subdisc (hc := hc) (hr := hr)) = O := by
    rw [comap_comap]
    exact comap_coe_comp_subdisc_complexHomologicalOrientation
  rcases eq_or_eq_neg Complex.finrank_real_complex O o with rfl | rfl
  · exact hO
  · rw [comap_neg, hO]

/-- **Round subdiscs have local index one.** For any orientation `o` of `𝔻`, used on both sides,
a round subdisc map `z ↦ c + r z`, `r > 0`, has local index `1` at every point. -/
@[simp]
theorem localIndex_subdisc (o : HomologicalOrientation 𝔻 ℂ 2) (z : 𝔻) :
    o.localIndex o (subdisc c r hc hr) z = 1 :=
  o.localIndex_eq_one_of_comap_eq Complex.finrank_real_complex isOpenEmbedding_subdisc
    (comap_subdisc o) z

end TauCeti.HomologicalOrientation

namespace TauCeti.Complex.UnitDisc

/-- **Proper extension of a disc map near an isolated point of its fibre.** If `x` is isolated in
its fibre `φ⁻¹(φ x)` under a self-map `φ` of the unit disc, then `φ` agrees near `x` with a proper
self-map `θ` of the disc whose fibre over `φ x` is `{x}`. For every orientation `o` of `𝔻`, the
degree of `θ` is the local index of `φ` at `x`. -/
theorem exists_isProperMap_eventuallyEq_preimage_eq {φ : C(𝔻, 𝔻)} {x : 𝔻}
    (hx : ∀ᶠ z in 𝓝[≠] x, φ z ≠ φ x) :
    ∃ θ : C(𝔻, 𝔻), IsProperMap θ ∧ θ =ᶠ[𝓝 x] φ ∧ θ ⁻¹' {φ x} = {x} ∧
      ∀ o : HomologicalOrientation 𝔻 ℂ 2,
        o.degree o Complex.finrank_real_complex θ = o.localIndex o φ x := by
  -- Transport `φ` to a self-map `f` of `ℂ` through a homeomorphism `k : 𝔻 ≃ ℂ`, and extend `f`
  -- near `k x` to a proper map `g`.
  let k : 𝔻 ≃ₜ ℂ := homeomorphBall.trans Homeomorph.unitBall.symm
  let f : C(ℂ, ℂ) := ⟨k ∘ φ ∘ k.symm, by fun_prop⟩
  have hfk (z : 𝔻) : f (k z) = k (φ z) := by simp [f]
  have hf : ∀ᶠ z in 𝓝[≠] k x, f z ≠ f (k x) := by
    rw [← k.map_punctured_nhds_eq x, eventually_map]
    filter_upwards [hx] with z hz
    rw [hfk, hfk]
    exact fun h ↦ hz (k.injective h)
  obtain ⟨g, hgp, hgf, hgfib⟩ := f.exists_isProperMap_eventuallyEq_preimage_eq hf
  -- The proper map `θ = k⁻¹ ∘ g ∘ k`.
  let θ : C(𝔻, 𝔻) := ⟨k.symm ∘ g ∘ k, by fun_prop⟩
  have hθp : IsProperMap θ := k.symm.isProperMap.comp (hgp.comp k.isProperMap)
  have hθφ : θ =ᶠ[𝓝 x] φ := by
    filter_upwards [hgf.comp_tendsto k.continuous.continuousAt] with z hz
    have hz' : g (k z) = f (k z) := hz
    simp only [θ, ContinuousMap.coe_mk, Function.comp_apply, hz', hfk,
      Homeomorph.symm_apply_apply]
  have hfib : θ ⁻¹' {φ x} = {x} := by
    ext z
    have hg : g (k z) = f (k x) ↔ k z = k x := by
      simpa using Set.ext_iff.1 hgfib (k z)
    simp only [mem_preimage, mem_singleton_iff, θ, ContinuousMap.coe_mk, Function.comp_apply,
      Homeomorph.symm_apply_eq, ← hfk, hg, k.injective.eq_iff]
  refine ⟨θ, hθp, hθφ, hfib, fun o ↦ ?_⟩
  have hθfin : (θ ⁻¹' {φ x}).Finite := hfib ▸ finite_singleton x
  have hθfin' : hθfin.toFinset = {x} := by
    ext
    simp [hfib]
  rw [o.degree_eq_sum_localIndex o Complex.finrank_real_complex Complex.finrank_real_complex hθp
    hθfin, hθfin', Finset.sum_singleton]
  exact o.localIndex_congr o Complex.finrank_real_complex hθφ

end TauCeti.Complex.UnitDisc
