/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Data.Set.Restrict
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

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
whose fibres have two points except for one, a single branch point. For a proper holomorphic map
`u` between open subsets `Ω` and `S` of `ℂ`, with one fibre a single point and the others of `n`
points, `TauCeti.exists_finiteHolomorphicMap_degree_eq` packages `u` as a finite holomorphic map
of degree `n`.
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
    (hp : IsProperMap f) {b : X} (hb : f ⁻¹' {f b} = {b}) {n : ℕ}
    (hn : ∀ᶠ y in 𝓝[≠] (f b), (f ⁻¹' {y}).ncard = n) : degree f = n := by
  -- no point of a Riemann surface is isolated
  have : PerfectSpace Y := ChartedSpace.perfectSpace (H := ℂ)
  have hmb : degree f = localMultiplicity f b :=
    degree_eq_localMultiplicity_of_preimage_eq_singleton_of_isProperMap f hp hb
  -- near `b`, every point other than `b` is unramified
  have hW : {x | x ≠ b → localMultiplicity f x = 1} ∈ 𝓝 b :=
    eventually_nhdsWithin_iff.1 (eventually_localMultiplicity_eq_one
      (.of_forall fun x => f.holomorphic x) (f.not_eventuallyConst b))
  obtain ⟨U, -, hUW, V, hV, -, hsum⟩ := exists_nhds_localMultiplicity_fiber_sum
    (.of_forall fun x => f.holomorphic x) (f.not_eventuallyConst b) hW
  obtain ⟨y, ⟨hyV, hyn⟩, hyb⟩ :=
    ((Eventually.and (mem_nhdsWithin_of_mem_nhds hV) hn).and self_mem_nhdsWithin).exists
  obtain ⟨-, -, hsumU⟩ := hsum y hyV
  have hfin := f.finite_fiber y
  -- the points of the fibre near `b` are unramified, so they number `localMultiplicity f b`
  rw [finsum_mem_congr rfl fun x (hx : x ∈ f ⁻¹' {y} ∩ U) =>
    hUW hx.2 fun hxb => hyb (hxb ▸ hx.1).symm, finsum_one] at hsumU
  refine le_antisymm ?_ ?_
  · rw [hmb, ← hsumU, ← hyn]
    exact ncard_le_ncard inter_subset_left hfin
  rw [← hyn, ← fiberMultiplicitySum_eq_degree_of_isProperMap f.holomorphic hp
    f.not_eventuallyConst y, fiberMultiplicitySum_eq_sum hfin, ncard_eq_toFinset_card _ hfin]
  simpa using Finset.card_nsmul_le_sum hfin.toFinset (localMultiplicity f) 1
    fun x _ => localMultiplicity_pos f x

end TauCeti.RiemannSurface.FiniteHolomorphicMap

/-! ### Proper holomorphic maps between open subsets of `ℂ` -/

open TopologicalSpace

namespace TauCeti

/-- A holomorphic map `u` from an open set `Ω` of `ℂ` to a connected open set `S`, proper as a
map from `Ω` to `S`, whose fibre over `u b` is `{b}` and whose other fibres have `n > 0` points,
is a finite holomorphic map of degree `n`. -/
theorem exists_finiteHolomorphicMap_degree_eq {Ω S : Set ℂ} (hΩo : IsOpen Ω)
    (hSo : IsOpen S) (hSc : IsConnected S) {u : ℂ → ℂ} (hud : DifferentiableOn ℂ u Ω)
    (huΩ : MapsTo u Ω S) (hp : IsProperMap (huΩ.restrict u Ω S)) {b : ℂ} (hb : b ∈ Ω)
    (hb₁ : Ω ∩ u ⁻¹' {u b} = {b}) {n : ℕ} (hn : 0 < n)
    (hn₂ : ∀ z ∈ S, z ≠ u b → (Ω ∩ u ⁻¹' {z}).ncard = n) :
    ∃ f : RiemannSurface.FiniteHolomorphicMap (⟨Ω, hΩo⟩ : Opens ℂ) (⟨S, hSo⟩ : Opens ℂ),
      ⇑f = huΩ.restrict u Ω S ∧ RiemannSurface.degree f = n := by
  let Ω' : Opens ℂ := ⟨Ω, hΩo⟩
  let S' : Opens ℂ := ⟨S, hSo⟩
  have : ConnectedSpace S' := isConnected_iff_connectedSpace.1 hSc
  -- `S` is a nonempty open subset of `ℂ`, so it has a second point
  obtain ⟨z₀, hz₀⟩ := hSc.nonempty
  have : Nontrivial S' :=
    nontrivial_coe_sort.2 (infinite_of_mem_nhds z₀ (hSo.mem_nhds hz₀)).nontrivial
  let f₀ : Ω' → S' := huΩ.restrict u Ω S
  have hfib (y : S') : ((↑) : Ω' → ℂ) '' (f₀ ⁻¹' {y}) = Ω ∩ u ⁻¹' {(y : ℂ)} :=
    (huΩ.image_val_preimage_restrict {y}).trans (by rw [image_singleton])
  have hncard (y : S') : (f₀ ⁻¹' {y}).ncard = (Ω ∩ u ⁻¹' {(y : ℂ)}).ncard := by
    rw [← hfib, ncard_image_of_injective _ Subtype.val_injective]
  have hncard' (y : S') : (f₀ ⁻¹' {y}).ncard = if (y : ℂ) = u b then 1 else n := by
    split_ifs with hy
    · rw [hncard, hy, hb₁, ncard_singleton]
    · exact (hncard y).trans (hn₂ y y.property hy)
  -- a fibre other than that over `u b` is nonempty, so `u` is not constant
  obtain ⟨y, hy⟩ := exists_ne (⟨u b, huΩ hb⟩ : S')
  have hyb : (y : ℂ) ≠ u b := fun h => hy (Subtype.ext h)
  obtain ⟨w, hw, hwy⟩ := nonempty_of_ncard_ne_zero ((hn₂ y y.property hyb).trans_ne hn.ne')
  have hcomp : ((↑) : S' → ℂ) ∘ f₀ = u ∘ ((↑) : Ω' → ℂ) := funext huΩ.val_restrict_apply
  let f : RiemannSurface.FiniteHolomorphicMap Ω' S' :=
    { toFun := f₀
      holomorphic := fun x => by
        rw [← Manifold.mdifferentiableAt_subtype_val_comp_iff, hcomp,
          Manifold.mdifferentiableAt_comp_subtype_val_iff, mdifferentiableAt_iff_differentiableAt]
        exact hud.differentiableAt (hΩo.mem_nhds x.property)
      nonconstant := ⟨⟨b, hb⟩, ⟨w, hw⟩, fun h => hyb ((mem_singleton_iff.1 hwy).symm.trans
        (congrArg Subtype.val h).symm)⟩
      finite_fiber := fun y => finite_of_ncard_pos (by rw [hncard' y]; split_ifs <;> omega) }
  refine ⟨f, rfl, f.degree_eq_of_preimage_eq_singleton_of_isProperMap hp (b := ⟨b, hb⟩) ?_
    (eventually_nhdsWithin_of_forall fun y hy => ?_)⟩
  · refine Subtype.val_injective.image_injective ?_
    rw [image_singleton]
    exact (hfib _).trans hb₁
  · rw [hncard' y]
    split_ifs with h
    · exact absurd (Subtype.ext h) hy
    · rfl

end TauCeti
