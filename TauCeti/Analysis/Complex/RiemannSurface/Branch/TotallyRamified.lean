/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree

/-!
# The degree of a proper map near a totally ramified point

Let `f` be a proper finite holomorphic map to a connected Riemann surface, and let `b` be a point
whose fibre `f⁻¹(f b)` is `{b}`, so that `f` is totally ramified at `b` and its degree is the
local multiplicity of `f` at `b`. Ramification points are isolated, so the points of the fibres
over values near `f b` that lie near `b` are unramified; since these points carry the whole
multiplicity of `b`, the degree is at most the number of points of such a fibre, and it is at
least that number because every local multiplicity is positive. Hence, if the fibres over a
punctured neighbourhood of `f b` all have `n` points, the degree of `f` is `n`
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_eq_of_preimage_eq_singleton_of_isProperMap`).

This computes the degree of a branched cover from point counts alone, with no compactness of the
source: for instance the conformal double cover of a strip by a Jordan rectangle, a proper map
whose fibres have two points except for one, a single branch point.
-/

public section

open Filter Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [PreconnectedSpace Y]

/-- **The degree from a fibre count near a totally ramified point.** Let `f` be a proper finite
holomorphic map to a connected Riemann surface, whose fibre over `f b` is the single point `b`.
If every fibre over a punctured neighbourhood of `f b` has `n` points, the degree of `f` is `n`. -/
theorem degree_eq_of_preimage_eq_singleton_of_isProperMap (f : FiniteHolomorphicMap X Y)
    (hp : IsProperMap f) {b : X} (hb : f ⁻¹' {f b} = {b}) {n : ℕ} [(𝓝[≠] (f b)).NeBot]
    (hn : ∀ᶠ y in 𝓝[≠] (f b), (f ⁻¹' {y}).ncard = n) : degree f = n := by
  have hdeg (y : Y) : fiberMultiplicitySum f y = degree f :=
    fiberMultiplicitySum_eq_degree_of_isProperMap f.holomorphic hp f.not_eventuallyConst y
  have hmb : degree f = localMultiplicity f b := by
    rw [← hdeg (f b), fiberMultiplicitySum_def, hb, finsum_mem_singleton]
  -- near `b`, every point other than `b` is unramified
  have hW : {x | x ≠ b → localMultiplicity f x = 1} ∈ 𝓝 b :=
    eventually_nhdsWithin_iff.1 (eventually_localMultiplicity_eq_one
      (.of_forall fun x => f.holomorphic x) (f.not_eventuallyConst b))
  obtain ⟨U, -, hUW, V, hV, -, hsum⟩ := exists_nhds_localMultiplicity_fiber_sum
    (.of_forall fun x => f.holomorphic x) (f.not_eventuallyConst b) hW
  obtain ⟨y, ⟨hyV, hyn⟩, hyb⟩ :=
    ((Eventually.and (mem_nhdsWithin_of_mem_nhds hV) hn).and self_mem_nhdsWithin).exists
  obtain ⟨-, hfinU, hsumU⟩ := hsum y hyV
  have hfin := f.finite_fiber y
  -- the points of the fibre near `b` are unramified, so they number `localMultiplicity f b`
  have hone : ∀ x ∈ hfinU.toFinset, localMultiplicity f x = 1 := fun x hx => by
    rw [Finite.mem_toFinset] at hx
    exact hUW hx.2 fun hxb => hyb (hxb ▸ hx.1).symm
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinU, Finset.sum_congr rfl hone, Finset.sum_const,
    smul_eq_mul, mul_one, ← ncard_eq_toFinset_card _ hfinU] at hsumU
  refine le_antisymm (hmb ▸ hsumU ▸ hyn ▸ ncard_le_ncard inter_subset_left hfin) ?_
  rw [← hyn, ← hdeg y, fiberMultiplicitySum_eq_sum hfin, ncard_eq_toFinset_card _ hfin]
  simpa using Finset.card_nsmul_le_sum hfin.toFinset (localMultiplicity f) 1
    fun x _ => localMultiplicity_pos f x

end TauCeti.RiemannSurface.FiniteHolomorphicMap
