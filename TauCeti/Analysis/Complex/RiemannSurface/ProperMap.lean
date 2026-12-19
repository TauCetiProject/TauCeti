/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Covering.SimplyConnected

/-!
# Proper holomorphic maps between Riemann surfaces

A continuous map is *proper* (Mathlib's `IsProperMap`) when preimages of compact sets are compact.
For a holomorphic map `f : X → Y` between Riemann surfaces which is constant near no point, the
fibres of a proper map are finite and the number of preimages of a point counted with local
multiplicity is locally constant; over a connected `Y` it is the degree of `f`
(`TauCeti.RiemannSurface.fiberMultiplicitySum_eq_degree_of_isProperMap` in
`TauCeti.Analysis.Complex.RiemannSurface.Degree`).
The rest of that file develops the degree for a compact source. This file develops it for proper
maps with arbitrary source, which is the setting of a holomorphic map between two domains of the
Riemann sphere `f : U → V` with `U` not the whole sphere: such a source is never compact.

* **Nonconstancy.** A proper holomorphic map from a connected noncompact Riemann surface is
  constant near no point: a constant map would have the whole source as a compact fibre, and by
  the identity theorem a map constant near one point of a connected surface is constant.
* **Surjectivity and degree.** A proper holomorphic map which is constant near no point, from a
  nonempty surface to a connected one, is surjective (its range is open by the open mapping
  theorem and closed because a proper map is closed), and its degree is positive and bounds every
  local multiplicity.
* **Composition.** The degree of a composite of two such proper maps over connected surfaces is
  the product of the degrees.
* **Degree one.** Such a map has degree one exactly when it is injective, and it is then a
  biholomorphism (`TauCeti.RiemannSurface.biholomorphOfIsProperMap`).
* **Unbranched maps.** A proper holomorphic map all of whose local multiplicities are `1` is a
  local biholomorphism, hence a covering map, and over a connected target each fibre has exactly
  `degree f` points. If the source is connected and the target simply connected, the covering is
  trivial, so the degree is one.

## Main results

* `TauCeti.RiemannSurface.not_eventuallyConst_of_isProperMap`: nonconstancy for a connected
  noncompact source.
* `TauCeti.RiemannSurface.surjective_of_isProperMap`,
  `TauCeti.RiemannSurface.degree_pos_of_isProperMap`,
  `TauCeti.RiemannSurface.localMultiplicity_le_degree_of_isProperMap`.
* `TauCeti.RiemannSurface.fiberMultiplicitySum_comp_of_isProperMap`,
  `TauCeti.RiemannSurface.degree_comp_of_isProperMap`: multiplicativity of the degree.
* `TauCeti.RiemannSurface.degree_eq_one_iff_injective_of_isProperMap` and
  `TauCeti.RiemannSurface.biholomorphOfIsProperMap`.
* `TauCeti.RiemannSurface.isCoveringMap_of_isProperMap`,
  `TauCeti.RiemannSurface.ncard_preimage_singleton_eq_degree_of_isProperMap` and
  `TauCeti.RiemannSurface.degree_eq_one_of_isProperMap_of_simplyConnectedSpace`.

## References

* J. Milnor, *Dynamics in One Complex Variable*, third edition, Annals of Mathematics Studies 160,
  Princeton University Press, 2006, Appendix E.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §4.
-/

public noncomputable section

open Filter Function Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y}

/-! ### Nonconstancy and surjectivity -/

/-- **A proper map from a noncompact connected surface is nowhere constant.** A proper holomorphic
map from a connected noncompact Riemann surface is constant near no point: by the identity theorem
a map constant near one point is constant, and then the whole source is a fibre, which is compact
because the map is proper. -/
theorem not_eventuallyConst_of_isProperMap [PreconnectedSpace X] [NoncompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f) (x : X) :
    ¬ EventuallyConst f (𝓝 x) := fun hx ↦ by
  have huniv : f ⁻¹' {f x} = univ :=
    eq_univ_of_forall fun x' ↦ apply_eq_of_eventuallyConst hf hx x'
  exact noncompact_univ X (huniv ▸ hp.isCompact_preimage isCompact_singleton)

/-- **Surjectivity of proper maps.** A proper holomorphic map from a nonempty Riemann surface to a
connected Riemann surface which is constant near no point is surjective: its range is open by the
open mapping theorem, closed because a proper map is closed, and nonempty. -/
theorem surjective_of_isProperMap [PreconnectedSpace Y] [Nonempty X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) : Surjective f := by
  have hclopen : IsClopen (range f) :=
    ⟨hp.isClosedMap.isClosed_range, (isOpenMap_of_forall_not_eventuallyConst hf hne).isOpen_range⟩
  exact range_eq_univ.1 (hclopen.eq_univ (range_nonempty f))

/-! ### The degree of a proper map -/

section Degree

variable [T2Space X] [PreconnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
  (hp : IsProperMap f) (hne : ∀ x, ¬ EventuallyConst f (𝓝 x))
include hf hp hne

/-- Every local multiplicity of a proper holomorphic map to a connected Riemann surface which is
constant near no point is at most its degree. -/
theorem localMultiplicity_le_degree_of_isProperMap (x : X) : localMultiplicity f x ≤ degree f :=
  (localMultiplicity_le_fiberMultiplicitySum
    (finite_preimage_singleton_of_isProperMap hf hp hne (f x)) rfl).trans_eq
    (fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne (f x))

/-- **Positivity of the degree of a proper map.** A proper holomorphic map from a nonempty Riemann
surface to a connected Riemann surface which is constant near no point has positive degree. -/
theorem degree_pos_of_isProperMap [Nonempty X] : 0 < degree f :=
  ((localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).2 (hne (Classical.arbitrary X))).trans_le
    (localMultiplicity_le_degree_of_isProperMap hf hp hne _)

/-- **Degree one means injective.** A proper holomorphic map from a nonempty Riemann surface to a
connected Riemann surface which is constant near no point has degree one exactly when it is
injective: two points of one fibre each contribute a positive local multiplicity to the fibre
sum, while an injective holomorphic map has local multiplicity one everywhere and singleton
fibres. -/
theorem degree_eq_one_iff_injective_of_isProperMap [Nonempty X] : degree f = 1 ↔ Injective f := by
  have hpos (x : X) : 0 < localMultiplicity f x :=
    (localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).2 (hne x)
  refine ⟨fun hd x x' hxx' ↦ ?_, fun hinj ↦ ?_⟩
  · classical
    by_contra hne'
    have hfin := finite_preimage_singleton_of_isProperMap hf hp hne (f x)
    have hsum := fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne (f x)
    rw [hd, fiberMultiplicitySum_eq_sum hfin] at hsum
    -- The fibre of `f x` contains the two distinct points `x` and `x'`.
    have hpair : ({x, x'} : Finset X) ⊆ hfin.toFinset := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hxx']
    have hle := Finset.sum_le_sum_of_subset (f := localMultiplicity f) hpair
    rw [Finset.sum_pair hne', hsum] at hle
    have := hpos x
    have := hpos x'
    omega
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hfib : f ⁻¹' {f x} = {x} := ext fun x' ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
    rw [← fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne (f x), fiberMultiplicitySum_def,
      hfib, finsum_mem_singleton]
    exact (localMultiplicity_eq_one_iff (.of_forall fun z ↦ hf z)).2 ⟨univ, univ_mem, hinj.injOn⟩

/-- **A proper map of degree one is a biholomorphism.** The biholomorphism defined by a proper
holomorphic map of degree one to a connected Riemann surface which is constant near no point: the
map is injective (`TauCeti.RiemannSurface.degree_eq_one_iff_injective_of_isProperMap`),
surjective (`TauCeti.RiemannSurface.surjective_of_isProperMap`) and open, hence a homeomorphism,
and the inverse of a holomorphic homeomorphism is holomorphic. -/
def biholomorphOfIsProperMap (hd : degree f = 1) : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y :=
  have : Nonempty X := not_isEmpty_iff.1 fun _ ↦ by simp at hd
  have hhomeo : IsHomeomorph f :=
    ⟨hf.continuous, isOpenMap_of_forall_not_eventuallyConst hf hne,
      (degree_eq_one_iff_injective_of_isProperMap hf hp hne).1 hd,
      surjective_of_isProperMap hf hp hne⟩
  { toEquiv := (hhomeo.homeomorph f).toEquiv
    contMDiff_toFun := hf.contMDiff
    contMDiff_invFun := (hhomeo.mdifferentiable_symm hf).contMDiff }

@[simp]
theorem coe_biholomorphOfIsProperMap (hd : degree f = 1) :
    ⇑(biholomorphOfIsProperMap hf hp hne hd) = f :=
  (rfl)

end Degree

/-! ### Composition -/

section Composition

variable [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z] {g : Y → Z}

/-- The fibre sum of a composite `g ∘ f` over `z` is the fibre sum of `g` over `z` times the degree
of `f`, for `f` proper onto a connected surface and constant near no point, and `g` holomorphic
with a finite fibre over `z`: the fibre of `g ∘ f` over `z` is the disjoint union of the fibres of
`f` over the points of the fibre of `g`, each of which carries `degree f` points counted with
multiplicity, and the local multiplicities multiply. -/
theorem fiberMultiplicitySum_comp_of_isProperMap [T2Space X] [PreconnectedSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {z : Z}
    (hz : (g ⁻¹' {z}).Finite) :
    fiberMultiplicitySum (g ∘ f) z = fiberMultiplicitySum g z * degree f := by
  have hfib : (g ∘ f) ⁻¹' {z} = ⋃ y ∈ g ⁻¹' {z}, f ⁻¹' {y} := by
    rw [biUnion_preimage_singleton, preimage_comp]
  -- Over each point `y` of the fibre of `g`, the fibre of `f` contributes `e_g(y) * deg f`.
  have hpiece (y : Y) :
      ∑ᶠ x ∈ f ⁻¹' {y}, localMultiplicity (g ∘ f) x = localMultiplicity g y * degree f := by
    calc ∑ᶠ x ∈ f ⁻¹' {y}, localMultiplicity (g ∘ f) x
        = ∑ᶠ x ∈ f ⁻¹' {y}, localMultiplicity g y * localMultiplicity f x :=
          finsum_mem_congr rfl fun x hx ↦ by
            rw [localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall fun w ↦ hg w)
              (.of_forall fun w ↦ hf w), mem_singleton_iff.1 (mem_preimage.1 hx)]
      _ = localMultiplicity g y * degree f := by
          rw [← mul_finsum_mem, ← fiberMultiplicitySum_def,
            fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne y]
  rw [fiberMultiplicitySum_def, hfib, finsum_mem_biUnion (pairwiseDisjoint_fiber f (g ⁻¹' {z})) hz
    fun y _ ↦ finite_preimage_singleton_of_isProperMap hf hp hne y,
    finsum_mem_congr rfl fun y _ ↦ hpiece y, fiberMultiplicitySum_def, finsum_mem_mul]

/-- **Multiplicativity of the degree of proper maps.** For proper holomorphic maps `f : X → Y` and
`g : Y → Z` between Riemann surfaces, both constant near no point, with `Y` and `Z` connected, the
degree of `g ∘ f` is the product of the degrees. -/
theorem degree_comp_of_isProperMap [T2Space X] [T2Space Y] [PreconnectedSpace Y]
    [PreconnectedSpace Z] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
    (hne : ∀ x, ¬ EventuallyConst f (𝓝 x)) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hpg : IsProperMap g) (hneg : ∀ y, ¬ EventuallyConst g (𝓝 y)) :
    degree (g ∘ f) = degree g * degree f := by
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z⟩⟩
  · simp [degree_def]
  have hgf : ∀ x, ¬ EventuallyConst (g ∘ f) (𝓝 x) := fun x ↦
    not_eventuallyConst_comp (.of_forall fun w ↦ hf w) (hne x) (hneg (f x))
  rw [← fiberMultiplicitySum_eq_degree_of_isProperMap (hg.comp hf) (hpg.comp hp) hgf z,
    fiberMultiplicitySum_comp_of_isProperMap hf hp hne hg
      (finite_preimage_singleton_of_isProperMap hg hpg hneg z),
    fiberMultiplicitySum_eq_degree_of_isProperMap hg hpg hneg z]

end Composition

/-! ### Unbranched proper maps -/

section Unbranched

variable [T2Space X] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hp : IsProperMap f)
  (h1 : ∀ x, localMultiplicity f x = 1)
include hf hp h1

/-- **An unbranched proper map is a covering map.** A proper holomorphic map all of whose local
multiplicities are `1` is a local biholomorphism, so a proper local homeomorphism, hence a covering
map. -/
theorem isCoveringMap_of_isProperMap : IsCoveringMap f :=
  IsLocalHomeomorph.isCoveringMap_of_isProperMap
    (IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓘(ℂ)) (J := 𝓘(ℂ)) (n := 1) fun x ↦
      (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt (.of_forall fun z ↦ hf z)).1 (h1 x)) hp

/-- **The fibres of an unbranched proper map.** Every fibre of a proper holomorphic map to a
connected Riemann surface all of whose local multiplicities are `1` has exactly `degree f`
points. -/
theorem ncard_preimage_singleton_eq_degree_of_isProperMap [PreconnectedSpace Y] (y : Y) :
    (f ⁻¹' {y}).ncard = degree f := by
  have hne (x : X) : ¬ EventuallyConst f (𝓝 x) :=
    (localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).1 ((h1 x).symm ▸ one_pos)
  have hfin := finite_preimage_singleton_of_isProperMap hf hp hne y
  rw [← fiberMultiplicitySum_eq_degree_of_isProperMap hf hp hne y, fiberMultiplicitySum_eq_sum hfin,
    ncard_eq_toFinset_card _ hfin]
  simp [h1]

/-- **An unbranched proper map onto a simply connected surface has degree one.** A proper
holomorphic map from a connected Riemann surface to a simply connected one, all of whose local
multiplicities are `1`, is a covering map of a simply connected, locally path-connected space by a
connected one, hence injective, so its degree is one and it is a biholomorphism
(`TauCeti.RiemannSurface.biholomorphOfIsProperMap`). -/
theorem degree_eq_one_of_isProperMap_of_simplyConnectedSpace [ConnectedSpace X]
    [SimplyConnectedSpace Y] : degree f = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ Y
  have hne (x : X) : ¬ EventuallyConst f (𝓝 x) :=
    (localMultiplicity_pos_iff (.of_forall fun z ↦ hf z)).1 ((h1 x).symm ▸ one_pos)
  exact (degree_eq_one_iff_injective_of_isProperMap hf hp hne).2
    (isCoveringMap_of_isProperMap hf hp h1).isHomeomorph_of_connectedSpace.injective

end Unbranched

end TauCeti.RiemannSurface

end
