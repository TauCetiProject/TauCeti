/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.LieAlgebroid.Orbit.Topology
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Orbits of a Lie algebroid as immersed submanifolds

Let `A` be a smooth Lie algebroid of finite rank over a finite-dimensional Hausdorff manifold `M`
without boundary, with anchor `ρ`. The orbit `L` of `A` through `x`, with the topology induced by
the orbit topology (`TauCeti.LieAlgebroid.orbitTopology`), is a connected Hausdorff smooth manifold
of dimension the rank of `ρ` at `x`. The inclusion `L → M` is an injective immersion, and the
tangent space of `L` at each of its points `y` is `ρ(A_y)`. So `L` is an integral manifold of the
anchor distribution, and it is packaged as a `TauCeti.IntegralManifold`:
`TauCeti.LieAlgebroid.orbitManifold`. The rank of `ρ` is constant on each orbit, but may vary from
orbit to orbit.

The atlas is glued from the orbit charts, composite flows of anchors of sections, which are open
embeddings into the orbit topology and integral manifolds of the anchor distribution
(`TauCeti.LieAlgebroid.exists_isIntegralManifold_euclidean`). Since they are immersions into `M`,
the transition maps are smooth. The inclusion is in general not an embedding: orbits can be dense
lines in a torus.

Where the anchor is onto, the inclusion is a local diffeomorphism. So for the tangent algebroid the
orbit through `x` is the connected component of `x`, with its smooth structure as an open subset of
`M`. Where the anchor vanishes, the orbit is a point.

## Main definitions

* `TauCeti.LieAlgebroid.orbitManifold`: the orbit through a point, as a packaged integral manifold
  of the anchor distribution.

## Main results

* `TauCeti.LieAlgebroid.range_map_orbitManifold`, `TauCeti.LieAlgebroid.map_orbitManifold_injective`
  and `TauCeti.LieAlgebroid.isOpenEmbedding_toTopology_comp_map_orbitManifold`: the inclusion of the
  orbit is a bijection onto the orbit, and an open embedding for the orbit topology. Immersivity and
  the tangent spaces are the fields `TauCeti.IntegralManifold.isImmersion` and
  `TauCeti.IntegralManifold.range_mfderiv`.
* `TauCeti.LieAlgebroid.connectedSpace_orbitManifold`,
  `TauCeti.LieAlgebroid.t2Space_orbitManifold`: orbits are connected and Hausdorff.
* `TauCeti.LieAlgebroid.existsUnique_contMDiff_factor_orbitManifold`: a smooth map into `M` with
  values in an orbit, continuous for the orbit topology, is smooth into the orbit.
* `TauCeti.LieAlgebroid.exists_diffeomorph_orbitManifold_of_mem`: the smooth structure does not
  depend on the base point of the orbit.
* `TauCeti.LieAlgebroid.isLocalDiffeomorph_map_orbitManifold_of_anchorDistribution_eq_top` and
  `TauCeti.LieAlgebroid.exists_diffeomorph_orbitManifold_tangent`: where the anchor is onto, the
  inclusion is a local diffeomorphism, and the orbits of the tangent algebroid are the connected
  components as open submanifolds.
* `TauCeti.LieAlgebroid.subsingleton_orbitManifold_of_anchor_apply_eq_zero`: where the anchor
  vanishes, the orbit is a point.

## References

* H. J. Sussmann, *Orbits of families of vector fields and integrability of distributions*,
  Trans. Amer. Math. Soc. 180 (1973), 171–188.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 4.1 and Lemma 4.2 (for Poisson
  manifolds).
* R. L. Fernandes, *Lie algebroids, holonomy and characteristic classes*, Adv. Math. 170 (2002),
  119–179, Section 1.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set TopologicalSpace Topology
open scoped ContDiff

universe u

namespace TauCeti

namespace LieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (A : LieAlgebroid I F V)

/-- **Every point lies on a Euclidean plaque of its orbit.** If the anchor has rank `k` at `x`,
there is a parametrization `φ` of a part of the orbit of `x` containing `x` by an open subset of
`ℝᵏ`, which is an integral manifold of the anchor distribution and an open embedding into the orbit
topology. -/
theorem exists_isIntegralManifold_euclidean {k : ℕ} {x : M}
    (hk : finrank ℝ (A.anchorDistribution x) = k) :
    ∃ (U : Opens (EuclideanSpace ℝ (Fin k))) (t : U) (φ : U → M),
      φ t = x ∧ range φ ⊆ A.orbit x ∧
        IsOpenEmbedding (WithTopology.toTopology A.orbitTopology ∘ φ) ∧
        IsIntegralManifold (𝓡 k) ∞ A.anchorDistribution φ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hchart := A.exists_isOpenEmbedding_orbitChart x
  rw [hk] at hchart
  obtain ⟨a, U, hac, hU, hU0, himm, -, hemb⟩ := hchart
  have hc (i) := A.isCompleteVectorField_anchorField (hac i)
  let ψ : (Fin k → ℝ) → M := fun t ↦ orderedFlowOf (fun i ↦ A.anchorField (a i)) t x
  let U' : Opens (Fin k → ℝ) := ⟨U, hU⟩
  let d₀ := (EuclideanSpace.equiv (Fin k) ℝ).toContDiffDiffeomorph ∞
  let W : Opens (EuclideanSpace ℝ (Fin k)) := ⟨d₀ ⁻¹' U, hU.preimage d₀.contMDiff.continuous⟩
  let d : W ≃ₘ^∞⟮𝓡 k, 𝓘(ℝ, Fin k → ℝ)⟯ U' := Diffeomorph.subtype d₀ fun _ ↦ Iff.rfl
  let q : W → Fin k → ℝ := Subtype.val ∘ d
  have hq : IsLocalDiffeomorph (𝓡 k) 𝓘(ℝ, Fin k → ℝ) ∞ q :=
    fun z ↦ (d.isLocalDiffeomorph z).comp (hg := isLocalDiffeomorph_subtype_val (d z))
  have hinj (z : W) := (himm (q z) (d z).property).mfderiv_injective (by simp)
  refine ⟨W, d.symm ⟨0, hU0⟩, ψ ∘ q, ?_, ?_, hemb.comp d.toHomeomorph.isOpenEmbedding,
    isIntegralManifold_iff.2 ⟨⟨d.symm ⟨0, hU0⟩⟩, ?_, fun z ↦
      ((hq z).range_mfderiv_comp (by simp)).trans
        (A.range_mfderiv_orderedFlowOf_anchorField_eq hc hk (hinj z))⟩⟩
  · simp only [q, ψ, comp_apply, d.apply_symm_apply]
    exact congrFun (orderedFlowOf_zero _) x
  · rintro _ ⟨z, rfl⟩
    exact A.orderedFlowOf_mem_orbit a (q z) x
  · refine ((A.contMDiff_orderedFlowOf_anchorField hc x).comp hq.contMDiff
      ).isImmersion_of_injective_mfderiv (by simp) fun z ↦ ?_
    rw [(hq z).mfderiv_comp (by simp) ψ]
    exact (hinj z).comp ((hq z).isInvertible_mfderiv (by simp)).injective

/-! ### Construction -/

/-- The orbit through `x`, as an open subset of `M` with the orbit topology. -/
private def orbitOpens (x : M) : Opens (WithTopology M A.orbitTopology) :=
  ⟨WithTopology.ofTopology ⁻¹' A.orbit x,
    (WithTopology.isOpen_iff _).2 (A.isOpen_orbit_orbitTopology x)⟩

/-- A Euclidean plaque of the orbit through `x`: a parametrization of an open subset of the orbit
which is an integral manifold of the anchor distribution. -/
private structure OrbitPlaque (x : M) where
  dom : Opens (EuclideanSpace ℝ (Fin (finrank ℝ (A.anchorDistribution x))))
  map : dom → A.orbitOpens x
  isOpenEmbedding : IsOpenEmbedding map
  isIntegralManifold : IsIntegralManifold (𝓡 (finrank ℝ (A.anchorDistribution x))) ∞
    A.anchorDistribution ((WithTopology.ofTopology ∘ (Subtype.val : A.orbitOpens x → _)) ∘ map)

private theorem orbitPlaque_cover (x : M) (y : A.orbitOpens x) :
    ∃ (p : A.OrbitPlaque x) (t : p.dom), p.map t = y := by
  have hy : WithTopology.ofTopology y.val ∈ A.orbit x := y.property
  obtain ⟨U, t, φ, hφt, hφ, hemb, hint⟩ :=
    A.exists_isIntegralManifold_euclidean (A.finrank_anchorDistribution_of_mem_orbit hy)
  rw [A.orbit_eq_iff.2 hy] at hφ
  exact ⟨⟨U, fun s ↦ ⟨WithTopology.toTopology A.orbitTopology (φ s), hφ (mem_range_self s)⟩,
    (IsOpenEmbedding.of_comp_iff _ (A.orbitOpens x).isOpenEmbedding').1 hemb, hint⟩, t,
    Subtype.ext (congrArg (WithTopology.toTopology A.orbitTopology) hφt)⟩

/-- The charted space structure on an orbit, glued from its plaques. -/
@[instance_reducible]
private def orbitChartedSpace (x : M) :
    ChartedSpace (EuclideanSpace ℝ (Fin (finrank ℝ (A.anchorDistribution x)))) (A.orbitOpens x) :=
  chartedSpaceOfIsOpenEmbedding (fun p : A.OrbitPlaque x ↦ p.isOpenEmbedding)
    (A.orbitPlaque_cover x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
private theorem orbitPlaque_transition (x : M) (p q : A.OrbitPlaque x) (s : p.dom) (t : q.dom)
    (hst : p.map s = q.map t) :
    ∃ T : p.dom → q.dom, ContMDiffAt (𝓡 (finrank ℝ (A.anchorDistribution x)))
      (𝓡 (finrank ℝ (A.anchorDistribution x))) ∞ T s ∧ q.map ∘ T =ᶠ[𝓝 s] p.map :=
  exists_contMDiffAt_transition_of_isImmersion (fun p : A.OrbitPlaque x ↦ p.isOpenEmbedding)
    (fun p ↦ p.isIntegralManifold.isImmersion) p q s t hst

/-- **The orbit of a Lie algebroid through `x` as an immersed submanifold.** Its carrier is the
orbit with the topology induced by the orbit topology. It is a smooth manifold of dimension the rank
of the anchor at `x`, and its parametrization is the inclusion into `M`, an immersion with tangent
spaces the anchor distribution. -/
def orbitManifold (x : M) :
    IntegralManifold.{u, u} (I := I) ∞ A.anchorDistribution (finrank ℝ (A.anchorDistribution x)) :=
  letI := A.orbitChartedSpace x
  haveI : IsManifold (𝓡 (finrank ℝ (A.anchorDistribution x))) ∞ (A.orbitOpens x) :=
    isManifold_chartedSpaceOfIsOpenEmbedding _ (A.orbitPlaque_cover x) (A.orbitPlaque_transition x)
  haveI : Nonempty (A.orbitOpens x) :=
    ⟨⟨WithTopology.toTopology A.orbitTopology x, A.mem_orbit_self x⟩⟩
  have h : IsIntegralManifold (𝓡 (finrank ℝ (A.anchorDistribution x))) ∞ A.anchorDistribution
      (WithTopology.ofTopology ∘ (Subtype.val : A.orbitOpens x → _)) :=
    isIntegralManifold_of_forall_comp (by simp)
      (isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ (A.orbitPlaque_cover x)
        (A.orbitPlaque_transition x)) (A.orbitPlaque_cover x) fun p ↦ p.isIntegralManifold
  { carrier := A.orbitOpens x
    map := WithTopology.ofTopology ∘ Subtype.val
    isImmersion := h.isImmersion
    range_mfderiv := h.range_mfderiv }

/-! ### The inclusion and the topology -/

/-- The inclusion of an orbit into the base is injective. -/
theorem map_orbitManifold_injective (x : M) : Injective (A.orbitManifold x).map :=
  (WithTopology.ofTopology_injective _).comp Subtype.val_injective

/-- The image of the inclusion of the orbit through `x` is the orbit of `x`. -/
@[simp]
theorem range_map_orbitManifold (x : M) : range (A.orbitManifold x).map = A.orbit x := by
  ext y
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property,
    fun hy ↦ ⟨⟨WithTopology.toTopology A.orbitTopology y, hy⟩, rfl⟩⟩

/-- **An orbit carries the topology induced by the orbit topology**, in which it is open. -/
theorem isOpenEmbedding_toTopology_comp_map_orbitManifold (x : M) :
    IsOpenEmbedding (WithTopology.toTopology A.orbitTopology ∘ (A.orbitManifold x).map) :=
  (A.orbitOpens x).isOpenEmbedding'

/-- **Orbits are connected** in their own topology. -/
instance connectedSpace_orbitManifold (x : M) : ConnectedSpace (A.orbitManifold x).carrier :=
  Subtype.connectedSpace (A.isConnected_preimage_ofTopology_orbit x)

/-- **Orbits are Hausdorff** in their own topology. -/
instance t2Space_orbitManifold (x : M) : T2Space (A.orbitManifold x).carrier :=
  .of_injective_continuous (A.map_orbitManifold_injective x)
    (A.orbitManifold x).contMDiff_map.continuous

/-! ### Smooth maps into orbits -/

/-- **Smooth maps into an orbit.** A `C^n` map into `M` with values in an orbit which is continuous
for the orbit topology factors uniquely as a `C^n` map through the orbit. -/
theorem existsUnique_contMDiff_factor_orbitManifold {x : M} {E' H' P : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace P] [ChartedSpace H' P] {n : ℕ∞ω} (hn : n ≤ ∞) {g : P → M}
    (hg : ContMDiff J I n g) (hgc : Continuous (WithTopology.toTopology A.orbitTopology ∘ g))
    (hgx : range g ⊆ A.orbit x) :
    ∃! h : P → (A.orbitManifold x).carrier,
      ContMDiff J (𝓡 (finrank ℝ (A.anchorDistribution x))) n h ∧
        (A.orbitManifold x).map ∘ h = g := by
  have : IsManifold I n M := .of_le hn
  have : IsManifold (𝓡 (finrank ℝ (A.anchorDistribution x))) n (A.orbitManifold x).carrier :=
    .of_le hn
  rw [← A.range_map_orbitManifold x] at hgx
  choose h hh using fun p ↦ hgx (mem_range_self p)
  have hcomp : (A.orbitManifold x).map ∘ h = g := funext hh
  refine ⟨h, ⟨(ContMDiff.iff_comp_isImmersion ((A.orbitManifold x).isImmersion.of_le hn)).2
    ⟨?_, hcomp ▸ hg⟩, hcomp⟩, fun h' hh' ↦ ?_⟩
  · rw [(A.isOpenEmbedding_toTopology_comp_map_orbitManifold x).isInducing.continuous_iff,
      comp_assoc, hcomp]
    exact hgc
  · exact (A.map_orbitManifold_injective x).comp_left (hh'.2.trans hcomp.symm)

/-- **The smooth structure of an orbit does not depend on the base point.** For `y` in the orbit of
`x`, the orbits through `y` and through `x` are diffeomorphic over `M`. -/
theorem exists_diffeomorph_orbitManifold_of_mem {x y : M} (hy : y ∈ A.orbit x) :
    ∃ e : Diffeomorph (𝓡 (finrank ℝ (A.anchorDistribution y)))
        (𝓡 (finrank ℝ (A.anchorDistribution x)))
        (A.orbitManifold y).carrier (A.orbitManifold x).carrier ∞,
      ∀ z, (A.orbitManifold x).map (e z) = (A.orbitManifold y).map z := by
  have key {x y : M} (h : A.orbit y = A.orbit x) :=
    (A.existsUnique_contMDiff_factor_orbitManifold (x := x) le_rfl
      (A.orbitManifold y).contMDiff_map
      (A.isOpenEmbedding_toTopology_comp_map_orbitManifold y).continuous
      ((A.range_map_orbitManifold y).trans h).subset).exists
  have hxy := A.orbit_eq_iff.2 hy
  obtain ⟨f, hf, hfm⟩ := key hxy
  obtain ⟨g, hg, hgm⟩ := key hxy.symm
  refine ⟨⟨⟨f, g, fun z ↦ A.map_orbitManifold_injective y ?_,
    fun z ↦ A.map_orbitManifold_injective x ?_⟩, hf, hg⟩, congrFun hfm⟩
  · exact (congrFun hgm _).trans (congrFun hfm z)
  · exact (congrFun hfm _).trans (congrFun hgm z)

/-! ### Orbits at points where the anchor is onto or zero -/

/-- **Where the anchor is onto, the inclusion of the orbit is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_map_orbitManifold_of_anchorDistribution_eq_top {x : M}
    (hx : A.anchorDistribution x = ⊤) :
    IsLocalDiffeomorph (𝓡 (finrank ℝ (A.anchorDistribution x))) I ∞ (A.orbitManifold x).map := by
  refine (A.orbitManifold x).isImmersion.isLocalDiffeomorph ?_ (by simp)
  rw [finrank_euclideanSpace_fin, hx, finrank_top]
  exact finrank_tangentSpace (I := I) x

/-- **The orbits of the tangent algebroid are the connected components of the base as open
submanifolds**: the inclusion of the orbit through `x` is a diffeomorphism onto the connected
component of `x`. -/
theorem exists_diffeomorph_orbitManifold_tangent {x : M} {U : Opens M}
    (hU : (U : Set M) = connectedComponent x) :
    ∃ e : Diffeomorph (𝓡 (finrank ℝ ((tangent I M).anchorDistribution x))) I
        ((tangent I M).orbitManifold x).carrier U ∞,
      ∀ z, (e z : M) = ((tangent I M).orbitManifold x).map z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hrange : range ((tangent I M).orbitManifold x).map = U := by
    rw [range_map_orbitManifold, orbit_tangent, hU]
  exact ⟨((tangent I M).isLocalDiffeomorph_map_orbitManifold_of_anchorDistribution_eq_top
    (anchorDistribution_tangent x)).diffeomorphOfInjectiveOfRangeEq
      ((tangent I M).map_orbitManifold_injective x) hrange,
    IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq_apply_coe _ _ hrange⟩

/-- **Where the anchor vanishes, the orbit is a point.** -/
theorem subsingleton_orbitManifold_of_anchor_apply_eq_zero {x : M} (hx : A.anchor x = 0) :
    Subsingleton (A.orbitManifold x).carrier := by
  have h (z) : (A.orbitManifold x).map z = x := by
    have hz := mem_range_self (f := (A.orbitManifold x).map) z
    rwa [range_map_orbitManifold, A.orbit_eq_singleton_of_anchor_apply_eq_zero hx] at hz
  exact ⟨fun z w ↦ A.map_orbitManifold_injective x ((h z).trans (h w).symm)⟩

end LieAlgebroid

end TauCeti
