/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
public import TauCeti.Topology.Algebra.Equicontinuity

/-!
# `G`-bounded vectors of a continuous representation

Let `π` be a continuous representation of a monoid `G` on a topological vector space `E` over a
normed field `𝕜`. A vector `v` is *`G`-bounded* when its orbit `{π g v : g ∈ G}` is von Neumann
bounded (`Bornology.IsVonNBounded`). The `G`-bounded vectors form a `G`-stable subspace `E^b`, and
continuous intertwining maps carry `G`-bounded vectors to `G`-bounded vectors, so `π ↦ E^b` is a
functor to continuous representations.

These are the vectors through which Colmez, Dospinescu and Nizioł read the `p`-adic étale
cohomology of the Drinfeld tower inside its pro-étale cohomology, and the Banach dual of a unitary
Banach representation inside the strong dual of its locally analytic vectors.

When `E` is normed, `v` is `G`-bounded exactly when `‖π g v‖` is bounded in `g`
(`ContRepresentation.mem_boundedVectors_iff_exists_norm_le`), and when the topology of `E` is
given by a family of seminorms, exactly when each seminorm is bounded on the orbit
(`WithSeminorms.image_isVonNBounded_iff_seminorm_bounded`). If the operators `π g` form an
equicontinuous family, every vector is `G`-bounded; on a barrelled locally convex space the
converse is the Banach–Steinhaus theorem. In particular every vector of an isometric
representation on a normed space is `G`-bounded.

## Main definitions

* `ContRepresentation.boundedVectors`: the subspace `E^b` of `G`-bounded vectors.
* `ContRepresentation.boundedVectorsRepresentation`: the restriction of `π` to `E^b`.
* `ContRepresentation.boundedVectorsInclusion`: the inclusion of `E^b` into `E`, as a continuous
  intertwining map.
* `ContIntertwiningMap.mapBoundedVectors`: the intertwining map induced on `G`-bounded vectors.

## Main results

* `ContRepresentation.apply_mem_boundedVectors`: `E^b` is `G`-stable.
* `ContIntertwiningMap.map_mem_boundedVectors`: continuous intertwining maps preserve
  `G`-bounded vectors; `ContIntertwiningMap.mapBoundedVectors_id` and
  `ContIntertwiningMap.mapBoundedVectors_comp`: compatibly with identity and composition.
* `ContRepresentation.mem_boundedVectors_iff_exists_norm_le`: on a normed space, `v` is
  `G`-bounded exactly when `‖π g v‖` is bounded in `g`.
* `ContRepresentation.boundedVectors_eq_top_of_equicontinuousAt`: if the operators `π g` are
  equicontinuous at `0`, every vector is `G`-bounded.
* `ContRepresentation.boundedVectors_eq_top_iff_uniformEquicontinuous`: on a barrelled locally
  convex space, every vector is `G`-bounded exactly when the operators `π g` are equicontinuous.
* `ContRepresentation.boundedVectors_eq_top_of_norm_le` and
  `ContRepresentation.boundedVectors_eq_top_of_norm_apply_le`: on a normed space, uniformly
  bounded operators, in particular isometries, make every vector `G`-bounded.
* `ContRepresentation.boundedVectors_trivial`: every vector of the trivial representation is
  `G`-bounded.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Cohomologie `p`-adique de la tour de Drinfeld : le cas de
  la dimension 1*, J. Amer. Math. Soc. 33 (2020), §2.2.1.
* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale `p`-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), §5.1.
-/

public section

open Bornology Filter Set
open scoped ContRepresentation Topology

namespace ContRepresentation

section Basic

variable {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
  [ContinuousSMul 𝕜 V]
  (π : ContRepresentation 𝕜 G V)

/-- The *`G`-bounded vectors* of a continuous representation `π`: the vectors `v` whose orbit
`{π g v : g ∈ G}` is von Neumann bounded. They form the subspace written `E^b`. -/
def boundedVectors : Submodule 𝕜 V where
  carrier := {v | IsVonNBounded 𝕜 (range fun g ↦ π g v)}
  add_mem' {v w} hv hw := (hv.add hw).subset <| range_subset_iff.2 fun g ↦ by
    simpa only [map_add] using Set.add_mem_add (mem_range_self g) (mem_range_self g)
  zero_mem' := by
    simpa only [mem_ofPred_eq, map_zero, range_const] using isVonNBounded_singleton (0 : V)
  smul_mem' c v hv := by
    simpa only [mem_ofPred_eq, ← range_comp, Function.comp_def, smul_apply,
      ContinuousLinearMap.id_apply, map_smul] using hv.image (c • ContinuousLinearMap.id 𝕜 V)

variable {π}

/-- A vector is `G`-bounded exactly when its orbit is von Neumann bounded. -/
@[simp]
theorem mem_boundedVectors {v : V} :
    v ∈ π.boundedVectors ↔ IsVonNBounded 𝕜 (range fun g ↦ π g v) :=
  Iff.rfl

/-- The `G`-bounded vectors form a `G`-stable subspace. -/
theorem apply_mem_boundedVectors (h : G) {v : V} (hv : v ∈ π.boundedVectors) :
    π h v ∈ π.boundedVectors := by
  refine (mem_boundedVectors.1 hv).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g * h, by simp only [map_mul, mul_apply_eq_comp]⟩

variable (π)

/-- The restriction of a continuous representation to its `G`-bounded vectors. -/
def boundedVectorsRepresentation : ContRepresentation 𝕜 G π.boundedVectors :=
  π.subrepresentation π.boundedVectors fun g _ hv ↦ apply_mem_boundedVectors g hv

/-- The restriction to the `G`-bounded vectors acts as `π` on the underlying vectors. -/
@[simp]
theorem coe_boundedVectorsRepresentation_apply (g : G) (v : π.boundedVectors) :
    ((π.boundedVectorsRepresentation g v : π.boundedVectors) : V) = π g v :=
  coe_subrepresentation_apply g v

/-- The restriction to the `G`-bounded vectors is a subrepresentation, so the API of
`ContRepresentation.subrepresentation` applies to it. -/
theorem boundedVectorsRepresentation_eq_subrepresentation :
    π.boundedVectorsRepresentation =
      π.subrepresentation π.boundedVectors fun g _ hv ↦ apply_mem_boundedVectors g hv :=
  (rfl)

/-- The inclusion of the `G`-bounded vectors into the representation, as a continuous
intertwining map. -/
def boundedVectorsInclusion : π.boundedVectorsRepresentation →ⁱL π where
  toContinuousLinearMap := π.boundedVectors.subtypeL
  isIntertwining' _ := by
    ext v
    simp

/-- The inclusion sends a `G`-bounded vector to itself. -/
@[simp]
theorem boundedVectorsInclusion_apply (v : π.boundedVectors) :
    π.boundedVectorsInclusion v = (v : V) :=
  (rfl)

end Basic

end ContRepresentation

namespace ContIntertwiningMap

open ContRepresentation

variable {𝕜 G V W U : Type*} [NormedField 𝕜] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
  [ContinuousSMul 𝕜 V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module 𝕜 W]
  [ContinuousSMul 𝕜 W]
  [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U] [Module 𝕜 U]
  [ContinuousSMul 𝕜 U]
  {π : ContRepresentation 𝕜 G V} {π' : ContRepresentation 𝕜 G W}
  {π'' : ContRepresentation 𝕜 G U}

/-- A continuous intertwining map carries `G`-bounded vectors to `G`-bounded vectors. -/
theorem map_mem_boundedVectors (f : π →ⁱL π') {v : V} (hv : v ∈ π.boundedVectors) :
    f v ∈ π'.boundedVectors := by
  simpa only [mem_boundedVectors, ← range_comp, Function.comp_def,
    coe_toContinuousLinearMap, ← f.isIntertwining] using hv.image f.toContinuousLinearMap

/-- The continuous intertwining map induced by `f` on `G`-bounded vectors. -/
def mapBoundedVectors (f : π →ⁱL π') :
    π.boundedVectorsRepresentation →ⁱL π'.boundedVectorsRepresentation where
  toFun v := ⟨f v, f.map_mem_boundedVectors v.property⟩
  map_add' v w := Subtype.ext <| map_add f (v : V) w
  map_smul' c v := Subtype.ext <| map_smul f c (v : V)
  cont := (f.toContinuousLinearMap.continuous.comp continuous_subtypeVal).subtype_mk _
  isIntertwining' g := by
    ext v
    simpa using f.isIntertwining g v

/-- The induced map is `f` on the underlying vectors. -/
@[simp]
theorem coe_mapBoundedVectors_apply (f : π →ⁱL π') (v : π.boundedVectors) :
    (f.mapBoundedVectors v : W) = f v :=
  (rfl)

/-- The identity induces the identity on `G`-bounded vectors. -/
@[simp]
theorem mapBoundedVectors_id :
    (ContIntertwiningMap.id : π →ⁱL π).mapBoundedVectors = ContIntertwiningMap.id :=
  (rfl)

/-- Passing to `G`-bounded vectors respects composition. -/
@[simp]
theorem mapBoundedVectors_comp (f : π' →ⁱL π'') (f' : π →ⁱL π') :
    (f.comp f').mapBoundedVectors = f.mapBoundedVectors.comp f'.mapBoundedVectors :=
  (rfl)

/-- The inclusions of the `G`-bounded vectors are natural. -/
@[simp]
theorem boundedVectorsInclusion_comp_mapBoundedVectors (f : π →ⁱL π') :
    π'.boundedVectorsInclusion.comp f.mapBoundedVectors = f.comp π.boundedVectorsInclusion :=
  (rfl)

end ContIntertwiningMap

namespace ContRepresentation

section Equicontinuous

variable {𝕜 G E : Type*} [Monoid G] [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]

/-- If the operators `π g` are equicontinuous at `0`, every vector is `G`-bounded. -/
theorem boundedVectors_eq_top_of_equicontinuousAt [NormedField 𝕜] [Module 𝕜 E]
    [ContinuousSMul 𝕜 E] {π : ContRepresentation 𝕜 G E}
    (hπ : EquicontinuousAt (fun g ↦ ⇑(π g)) 0) : π.boundedVectors = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ mem_boundedVectors.2 <| (isVonNBounded_iff _).2 fun V hV ↦ ?_
  -- A neighbourhood `N` of `0` with `π g N ⊆ V` for all `g` absorbs `v`, so `V` absorbs the orbit.
  have hN : {x | ∀ g, π g x ∈ V} ∈ 𝓝 (0 : E) :=
    hπ.eventually_forall_apply_mem (φ := fun g ↦ π g) hV
  have hv : Absorbs 𝕜 {x | ∀ g, π g x ∈ V} {v} :=
    absorbent_iff_forall_absorbs_singleton.1 (absorbent_nhds_zero hN) v
  -- `Absorbs 𝕜 V t` means that `t ⊆ a • V` for every `a` outside a bounded set.
  refine hv.eventually.mono fun a ha ↦ range_subset_iff.2 fun g ↦ ?_
  obtain ⟨x, hx, hxv⟩ := mem_smul_set.1 (singleton_subset_iff.1 ha)
  exact mem_smul_set.2 ⟨π g x, hx g, by simp [← hxv]⟩

/-- **Banach–Steinhaus for `G`-bounded vectors.** On a barrelled locally convex space, every vector
is `G`-bounded exactly when the operators `π g` form an equicontinuous family. -/
theorem boundedVectors_eq_top_iff_uniformEquicontinuous [NontriviallyNormedField 𝕜]
    [Module 𝕜 E] [BarrelledSpace 𝕜 E] [PolynormableSpace 𝕜 E] {π : ContRepresentation 𝕜 G E} :
    π.boundedVectors = ⊤ ↔ UniformEquicontinuous fun g ↦ ⇑(π g) := by
  refine ⟨fun h ↦ PolynormableSpace.banach_steinhaus (𝓕 := fun g ↦ π g) fun v ↦ ?_,
    fun h ↦ boundedVectors_eq_top_of_equicontinuousAt (h.equicontinuous 0)⟩
  exact mem_boundedVectors.1 (h ▸ Submodule.mem_top)

end Equicontinuous

section Normed

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] {π : ContRepresentation 𝕜 G E}

/-- On a normed space, a vector is `G`-bounded exactly when the norms `‖π g v‖` are bounded. -/
theorem mem_boundedVectors_iff_exists_norm_le {v : E} :
    v ∈ π.boundedVectors ↔ ∃ C, ∀ g, ‖π g v‖ ≤ C := by
  simp only [mem_boundedVectors, NormedSpace.isVonNBounded_iff', forall_mem_range]

/-- On a normed space, if the operator norms `‖π g‖` are uniformly bounded, every vector is
`G`-bounded. -/
theorem boundedVectors_eq_top_of_norm_le {C : ℝ} (hC : ∀ g, ‖π g‖ ≤ C) :
    π.boundedVectors = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ mem_boundedVectors_iff_exists_norm_le.2 ?_
  exact ⟨C * ‖v‖, fun g ↦ (π g).le_of_opNorm_le (hC g) v⟩

/-- Every vector of a representation by norm-nonincreasing operators on a normed space, for
instance an isometric representation, is `G`-bounded. -/
theorem boundedVectors_eq_top_of_norm_apply_le (hπ : ∀ g v, ‖π g v‖ ≤ ‖v‖) :
    π.boundedVectors = ⊤ :=
  boundedVectors_eq_top_of_norm_le fun g ↦
    (π g).opNorm_le_bound zero_le_one fun v ↦ by rw [one_mul]; exact hπ g v

end Normed

/-- Every vector of the trivial representation is `G`-bounded. -/
@[simp]
theorem boundedVectors_trivial {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V] [ContinuousSMul 𝕜 V] :
    (trivial 𝕜 G V).boundedVectors = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  simpa only [mem_boundedVectors, trivial_apply, range_const] using isVonNBounded_singleton v

end ContRepresentation
