/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.MonodromyTriple
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.TopBranchedCover.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.ChebyshevMap
public import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
public import TauCeti.Analysis.Complex.RiemannSurface.PowerMap
public import TauCeti.Combinatorics.PermutationTriple.IsoClass

import TauCeti.AlgebraicTopology.ThricePuncturedSphere.RestrictOver

/-!
# Analytic Belyi pairs

An **analytic Belyi pair** `(X, β)` is a compact connected Riemann surface `X` together with a
nonconstant holomorphic map `β : X → ℙ¹(ℂ)` to the Riemann sphere `OnePoint ℂ` whose branch values
lie in `{0, 1, ∞}`; `β` is then a *Belyi map*. Equivalently, `β` is a covering map over the
complement of `{0, 1, ∞}` (`TauCeti.AnalyticBelyiPair.isCoveringMapOn`, and the constructor
`TauCeti.AnalyticBelyiPair.ofIsCoveringMapOn`), since a finite holomorphic map of a compact
surface is a covering exactly away from its branch values.

Restricting `β` over the thrice-punctured sphere `ℂ ∖ {0, 1}` gives a finite covering map
`TauCeti.AnalyticBelyiPair.restrict`, of degree the degree of `β`. Its total space, the surface
`X` with the finitely many points over `0`, `1` and `∞` removed, is path connected. Its monodromy
triple, for any numbering of the fibre over the basepoint `1/2`, is therefore a connected
permutation triple of that degree, and its isomorphism class
`TauCeti.AnalyticBelyiPair.connectedIsoClass` does not depend on the numbering. This is
the combinatorial datum attached to the pair, the one through which analytic Belyi pairs are
compared with permutation triples and dessins d'enfants.

## Main declarations

* `TauCeti.AnalyticBelyiPair`: the carrier, a compact connected Riemann surface with a finite
  holomorphic map to the sphere whose branch values lie in `{0, 1, ∞}`.
* `TauCeti.AnalyticBelyiPair.ofIsCoveringMapOn`: a nonconstant holomorphic map to the sphere that
  is a covering map over the complement of `{0, 1, ∞}` is a Belyi map.
* `TauCeti.AnalyticBelyiPair.ncard_preimage_singleton`: the fibres of `β` away from `{0, 1, ∞}`
  have as many points as the degree.
* `TauCeti.AnalyticBelyiPair.restrict`, `TauCeti.AnalyticBelyiPair.isCoveringMap_restrict`: the
  restriction of `β` over `ℂ ∖ {0, 1}` is a covering map, with
  `TauCeti.AnalyticBelyiPair.ncard_restrict_preimage_singleton` points in each fibre.
* `TauCeti.AnalyticBelyiPair.instPathConnectedSpacePreimageRange`: the total space of this cover
  is path connected.
* `TauCeti.AnalyticBelyiPair.isoClass`, `TauCeti.AnalyticBelyiPair.isoClass_eq`: the isomorphism
  class of the monodromy triple, computed by any numbering of the fibre over `1/2`.
* `TauCeti.AnalyticBelyiPair.connectedIsoClass`, `TauCeti.AnalyticBelyiPair.connectedIsoClass_eq`:
  the same class among connected triples (`TauCeti.AnalyticBelyiPair.isConnected_isoClass`).
* `TauCeti.AnalyticBelyiPair.toTopBranchedCover`: the underlying topological branched cover, whose
  ramification partitions are formed by the local multiplicities of the Belyi map
  (`TauCeti.AnalyticBelyiPair.parts_ramificationPartition_toTopBranchedCover`) and whose unbranched
  part has the monodromy of the pair
  (`TauCeti.AnalyticBelyiPair.isoClass_monodromyTriple_toTopBranchedCover`).
* `TauCeti.AnalyticBelyiPair.eq_of_β_of_apply_eq`: two continuous maps over the sphere agree
  everywhere if they agree at one point over the thrice-punctured sphere.
* `TauCeti.AnalyticBelyiPair.mdifferentiable_of_β`: a continuous map over the sphere between
  analytic Belyi pairs is holomorphic.
* `TauCeti.AnalyticBelyiPair.pow`: the power map `z ↦ z ^ n` of the sphere, of degree `n`
  (`TauCeti.AnalyticBelyiPair.degree_β_pow`), unramified over `1`
  (`TauCeti.AnalyticBelyiPair.one_notMem_branchValues_β_pow`).
* `TauCeti.AnalyticBelyiPair.chebyshev`: the map `z ↦ 4z(1 - z)` of the sphere, of degree `2`
  (`TauCeti.AnalyticBelyiPair.degree_β_chebyshev`), with branch values `1` and `∞`
  (`TauCeti.AnalyticBelyiPair.branchValues_β_chebyshev`); its fibres and local multiplicities
  over `0`, `1` and `∞` are `TauCeti.RiemannSurface.preimage_onePointMap_four_mul_mul_one_sub_zero`
  and its companions in `TauCeti.Analysis.Complex.RiemannSurface.ChebyshevMap`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer 1981,
  §8, Theorem 8.5 (uniqueness of the extension of an unbranched covering across a finite set).
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press, 2012,
  §2.7 (the monodromy and the covering group of a morphism), Chapter 3 (Belyi functions and Belyi
  pairs) and §4.3 (the monodromy of a Belyi pair).
* L. Schneps, *Dessins d'enfants on the Riemann sphere*, in *The Grothendieck Theory of Dessins
  d'Enfants*, London Mathematical Society Lecture Note Series 200, Cambridge University Press,
  1994.
-/

public noncomputable section

open Function OnePoint Set Topology

open scoped Manifold

universe u v

namespace TauCeti

open RiemannSurface ThricePuncturedSphere

open scoped ContDiff in
/-- An **analytic Belyi pair**: a compact connected Riemann surface `X`, carried by the unbundled
instances on its type, together with a finite holomorphic map `β : X → OnePoint ℂ` to the Riemann
sphere, the **Belyi map**, all of whose branch values lie in `{0, 1, ∞}`.

On a compact connected surface every nonconstant holomorphic map is finite, so `β` is just a
nonconstant holomorphic map (`TauCeti.AnalyticBelyiPair.ofIsCoveringMapOn` builds a pair from
these data). The condition on the branch values says that `β` is a covering map over the
complement of `{0, 1, ∞}` (`TauCeti.AnalyticBelyiPair.isCoveringMapOn`). -/
structure AnalyticBelyiPair : Type (u + 1) where
  /-- The Riemann surface of the pair. -/
  X : Type u
  [instTopologicalSpace : TopologicalSpace X]
  [instChartedSpace : ChartedSpace ℂ X]
  [instIsManifold : IsManifold 𝓘(ℂ) ω X]
  [instT2Space : T2Space X]
  [instCompactSpace : CompactSpace X]
  [instConnectedSpace : ConnectedSpace X]
  /-- The Belyi map of the pair. -/
  β : FiniteHolomorphicMap X (OnePoint ℂ)
  /-- The Belyi map is unramified over every point other than `0`, `1` and `∞`. -/
  branchValues_subset : β.branchValues ⊆ marked

attribute [instance] AnalyticBelyiPair.instTopologicalSpace AnalyticBelyiPair.instChartedSpace
  AnalyticBelyiPair.instIsManifold AnalyticBelyiPair.instT2Space
  AnalyticBelyiPair.instCompactSpace AnalyticBelyiPair.instConnectedSpace

namespace AnalyticBelyiPair

variable (P : AnalyticBelyiPair.{u})

/-- No analytic Belyi pair has degree zero. -/
instance : IsEmpty {P : AnalyticBelyiPair.{u} // degree P.β = 0} :=
  ⟨fun P ↦ (RiemannSurface.degree_pos (f := P.val.β)).ne' P.property⟩

/-! ### Belyi maps as coverings -/

/-- The Belyi map of an analytic Belyi pair is a covering map over the complement of
`{0, 1, ∞}`. -/
theorem isCoveringMapOn :
    IsCoveringMapOn P.β ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ) :=
  (P.β.isCoveringMapOn_iff _).2 <| compl_subset_compl.2 fun _ hy ↦ by
    simpa [mem_marked] using P.branchValues_subset hy

open scoped ContDiff in
/-- An analytic Belyi pair from a nonconstant holomorphic map `f` from a compact connected Riemann
surface to the sphere which is a covering map over the complement of `{0, 1, ∞}`. -/
-- The body is exposed so that the surface of the pair is `X` by definition.
@[expose]
def ofIsCoveringMapOn (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X] {f : X → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∃ x x', f x ≠ f x')
    (hcov : IsCoveringMapOn f
      ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)}ᶜ)) :
    AnalyticBelyiPair.{u} where
  X := X
  β := .ofMDifferentiable hf hne
  branchValues_subset := fun _ hy ↦ by
    simpa [mem_marked] using compl_subset_compl.1
      (((FiniteHolomorphicMap.ofMDifferentiable hf hne).isCoveringMapOn_iff
        ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)}ᶜ)).1 <| by
        rwa [FiniteHolomorphicMap.coe_ofMDifferentiable]) hy

open scoped ContDiff in
@[simp]
theorem coe_β_ofIsCoveringMapOn (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X] {f : X → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∃ x x', f x ≠ f x')
    (hcov : IsCoveringMapOn f
      ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)}ᶜ)) :
    ⇑(ofIsCoveringMapOn X hf hne hcov).β = f :=
  FiniteHolomorphicMap.coe_ofMDifferentiable hf hne

/-- Away from `{0, 1, ∞}`, every fibre of the Belyi map has as many points as its degree. -/
theorem ncard_preimage_singleton {y : OnePoint ℂ}
    (hy : y ∉ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :
    (P.β ⁻¹' {y}).ncard = degree P.β := by
  rw [ncard_eq_toFinset_card _ (P.β.finite_fiber y)]
  exact (P.β.card_fiber_eq_degree_iff y).2 fun h ↦
    hy (by simpa [mem_marked] using P.branchValues_subset h)

/-! ### The underlying topological branched cover -/

/-- A Belyi map is locally the power map whose exponent is its analytic local multiplicity. -/
theorem isLocalPowerAt_localMultiplicity (P : AnalyticBelyiPair.{u}) (z : P.X) :
    IsLocalPowerAt P.β z (localMultiplicity P.β z) :=
  RiemannSurface.isLocalPowerAt_localMultiplicity
    (.of_forall fun y ↦ P.β.holomorphic y) (P.β.not_eventuallyConst z)

/-- **The topological branched cover underlying an analytic Belyi pair.** The supplied equality
records the degree in the index. Its local power models are the holomorphic local normal forms,
and its topological local degree agrees with analytic local multiplicity
(`TauCeti.AnalyticBelyiPair.localDegree_toTopBranchedCover`). -/
-- The body is exposed so that the total space of the branched cover is `P.X` by definition.
@[expose]
def toTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (hdegree : degree P.β = n) : TopBranchedCover n where
  Z := P.X
  π := ⟨P.β, P.β.holomorphic.continuous⟩
  isCoveringMapOn := by
    convert P.isCoveringMapOn using 1
    ext y
    simp only [mem_compl_iff, mem_marked, mem_insert_iff, mem_singleton_iff]
  natCard_preimage_singleton y hy := by
    rw [Nat.card_coe_set_eq, ← hdegree]
    apply P.ncard_preimage_singleton
    intro hy'
    apply hy
    rw [mem_marked]
    simpa only [mem_insert_iff, mem_singleton_iff] using hy'
  exists_isLocalPowerAt_of_mem_marked z _ :=
    ⟨localMultiplicity P.β z, P.isLocalPowerAt_localMultiplicity z⟩

/-- The projection of the topological branched cover underlying a pair is its Belyi map. -/
@[simp]
theorem toTopBranchedCover_π_apply (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (hdegree : degree P.β = n) (z : P.X) :
    (P.toTopBranchedCover hdegree).π z = P.β z :=
  rfl

/-- The topological local degree underlying an analytic Belyi pair is the analytic local
multiplicity of its Belyi map. -/
@[simp]
theorem localDegree_toTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (hdegree : degree P.β = n) (z : P.X) :
    (P.toTopBranchedCover hdegree).localDegree z = localMultiplicity P.β z :=
  (P.toTopBranchedCover hdegree).localDegree_eq_iff.2 (P.isLocalPowerAt_localMultiplicity z)

/-- The ramification partition over `y` of the topological branched cover underlying a pair is
formed by the analytic local multiplicities of its Belyi map at the points over `y`. -/
theorem parts_ramificationPartition_toTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (hdegree : degree P.β = n) (y : OnePoint ℂ) :
    ((P.toTopBranchedCover hdegree).ramificationPartition y).parts =
      (P.β.finite_fiber y).toFinset.val.map (localMultiplicity P.β) := by
  rw [TopBranchedCover.parts_ramificationPartition]
  -- The fibres of `(P.toTopBranchedCover hdegree).π` are those of `P.β` by definition
  -- (`TauCeti.AnalyticBelyiPair.toTopBranchedCover_π_apply` is `rfl`).
  exact Multiset.map_congr rfl fun z _ ↦ P.localDegree_toTopBranchedCover hdegree z

/-- The ordered triple of analytic ramification partitions of `P.β` over `0`, `1` and `∞`. -/
def ramificationPartitions (P : AnalyticBelyiPair.{u}) : Multiset ℕ × Multiset ℕ × Multiset ℕ :=
  ((P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β),
    (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β),
    (P.β.finite_fiber (∞ : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β))

/-- Unfold `AnalyticBelyiPair.ramificationPartitions` into its `0`, `1` and `∞` components. -/
theorem ramificationPartitions_def (P : AnalyticBelyiPair.{u}) : P.ramificationPartitions =
    ((P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β),
      (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β),
      (P.β.finite_fiber (∞ : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β)) := (rfl)

/-- `P.toTopBranchedCover h` has the same ramification partitions as `P`. -/
@[simp] theorem ramificationPartitions_toTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (h : degree P.β = n) :
    (P.toTopBranchedCover h).ramificationPartitions = P.ramificationPartitions := by
  simp only [TopBranchedCover.ramificationPartitions_def, ramificationPartitions_def,
    P.parts_ramificationPartition_toTopBranchedCover h]

/-! ### Maps over the sphere are holomorphic -/

/-- **A continuous map over the sphere between analytic Belyi pairs is holomorphic.** Away from
the points over `0`, `1` and `∞`, `f` lifts the Belyi map of `P` through that of `Q`, which is a
local biholomorphism there; the finitely many points over `0`, `1` and `∞` are removable
singularities. So the complex structure of a pair is determined by its Belyi map. -/
theorem mdifferentiable_of_β {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}
    {f : P.X → Q.X} (hf : Continuous f) (hβ : ∀ x, Q.β (f x) = P.β x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  have hP : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P.β y := P.β.holomorphic
  have hQ : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Q.β y := Q.β.holomorphic
  have hβ_comp : Q.β ∘ f = P.β := funext hβ
  -- Off the marked fibres, `Q.β` has multiplicity one at `f x`, so it is injective near `f x`.
  have hunb : ∀ x, P.β x ∉ marked → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hx ↦ by
    have hfx : Q.β (f x) ∉ Q.β.branchValues := fun h ↦ hx <| by
      simpa only [hβ] using Q.branchValues_subset h
    refine mdifferentiableAt_of_comp_of_injOn hf.continuousAt (.of_forall hQ)
      ((localMultiplicity_eq_one_iff (.of_forall hQ)).1
        ((Q.β.notMem_branchValues_iff _).1 hfx _ rfl)) (.of_forall fun y ↦ ?_)
    rw [hβ_comp]
    exact hP y
  intro x
  by_cases hx : P.β x ∈ marked
  · -- The marked fibres are finite, so the other points near `x` are unmarked.
    refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hf.continuousAt ?_
    have hfin : (P.β ⁻¹' marked).Finite := finite_marked.preimage' fun y _ ↦ P.β.finite_fiber y
    filter_upwards [nhdsWithin_le_nhds <|
      (hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp), self_mem_nhdsWithin]
      with y hy hyx
    exact hunb y fun h ↦ hy ⟨h, hyx⟩
  · exact hunb x hx

/-! ### The cover of the thrice-punctured sphere -/

/-- The Belyi map restricted to the points of `X` over the thrice-punctured sphere `ℂ ∖ {0, 1}`,
as a map to `ℂ ∖ {0, 1}`: this is the finite cover of the thrice-punctured sphere attached to the
pair (`TauCeti.AnalyticBelyiPair.isCoveringMap_restrict`). -/
def restrict : P.β ⁻¹' range toOnePoint → ThricePuncturedSphere :=
  restrictOver P.β

/-- The restricted Belyi map agrees with the Belyi map, read in the Riemann sphere. -/
@[simp]
theorem coe_restrict_apply (x : P.β ⁻¹' range toOnePoint) :
    (((P.restrict x : ThricePuncturedSphere) : ℂ) : OnePoint ℂ) = P.β x :=
  coe_restrictOver_apply P.β x

/-- **The cover attached to an analytic Belyi pair.** The Belyi map restricted over the
thrice-punctured sphere `ℂ ∖ {0, 1}` is a covering map. -/
theorem isCoveringMap_restrict : IsCoveringMap P.restrict :=
  isCoveringMap_restrictOver <| by
    convert P.isCoveringMapOn using 1
    ext w
    simp only [mem_compl_iff, mem_marked, mem_insert_iff, mem_singleton_iff]

/-- The unbranched cover of the topological branched cover underlying a pair is the cover of
`ℂ ∖ {0, 1}` attached to the pair. -/
@[simp]
theorem restrict_toTopBranchedCover {n : ℕ} (hdegree : degree P.β = n) :
    (P.toTopBranchedCover hdegree).restrict = P.restrict :=
  -- Both total spaces are the points of `X` off the marked fibres, since the projection of
  -- `P.toTopBranchedCover hdegree` coerces to `P.β` by definition.
  funext fun z ↦ Subtype.ext <| OnePoint.coe_injective <|
    ((P.toTopBranchedCover hdegree).coe_restrict_apply z).trans (P.coe_restrict_apply z).symm

/-- The points of `X` over a point `z` of `ℂ ∖ {0, 1}` are the fibre of the Belyi map over `z`. -/
theorem image_val_restrict_preimage_singleton (z : ThricePuncturedSphere) :
    (↑) '' (P.restrict ⁻¹' {z}) = P.β ⁻¹' {toOnePoint z} :=
  image_val_restrictOver_preimage_singleton P.β z

/-- Every fibre of the cover of `ℂ ∖ {0, 1}` attached to an analytic Belyi pair is finite. -/
theorem finite_restrict_preimage_singleton (z : ThricePuncturedSphere) :
    (P.restrict ⁻¹' {z}).Finite :=
  finite_restrictOver_preimage_singleton P.β (P.β.finite_fiber _)

/-- The cover of `ℂ ∖ {0, 1}` attached to an analytic Belyi pair has as many sheets as the degree
of the Belyi map. -/
theorem ncard_restrict_preimage_singleton (z : ThricePuncturedSphere) :
    (P.restrict ⁻¹' {z}).ncard = degree P.β := by
  rw [restrict, ncard_restrictOver_preimage_singleton]
  refine P.ncard_preimage_singleton ?_
  have hz : toOnePoint z ∈ markedᶜ := by
    rw [← range_toOnePoint]
    exact mem_range_self z
  simpa only [mem_compl_iff, mem_marked, mem_insert_iff, mem_singleton_iff] using hz

/-- A numbering of a fibre of the cover of `ℂ ∖ {0, 1}` attached to an analytic Belyi pair by
`Fin n` determines the degree of the pair: it is `n`. -/
theorem degree_β_eq_of_restrict_preimage_singleton_equiv {z : ThricePuncturedSphere} {n : ℕ}
    (ν : P.restrict ⁻¹' {z} ≃ Fin n) : degree P.β = n := by
  rw [← P.ncard_restrict_preimage_singleton z, ← Nat.card_coe_set_eq, Nat.card_congr ν,
    Nat.card_fin]

/-- Every fibre of the cover of `ℂ ∖ {0, 1}` attached to an analytic Belyi pair can be numbered by
`Fin (degree P.β)`. -/
theorem nonempty_restrict_preimage_singleton_equiv (z : ThricePuncturedSphere) :
    Nonempty (P.restrict ⁻¹' {z} ≃ Fin (degree P.β)) := by
  have := (P.finite_restrict_preimage_singleton z).to_subtype
  rw [← P.ncard_restrict_preimage_singleton z, ← Nat.card_coe_set_eq]
  exact ⟨Finite.equivFin _⟩

/-! ### The monodromy triple -/

/-- **The permutation triple of an analytic Belyi pair**, up to isomorphism: the isomorphism class
of the monodromy triple of the cover of `ℂ ∖ {0, 1}` attached to the pair. It is computed by any
numbering of the fibre over `1/2` (`TauCeti.AnalyticBelyiPair.isoClass_eq`). -/
def isoClass : PermutationTriple.IsoClass (degree P.β) :=
  .mk (P.isCoveringMap_restrict.monodromyTriple
    (P.nonempty_restrict_preimage_singleton_equiv basePt).some)

/-- The permutation triple of an analytic Belyi pair is the class of the monodromy triple for any
numbering of the fibre over `1/2`. -/
theorem isoClass_eq (ν : P.restrict ⁻¹' {basePt} ≃ Fin (degree P.β)) :
    P.isoClass = .mk (P.isCoveringMap_restrict.monodromyTriple ν) :=
  P.isCoveringMap_restrict.isoClass_monodromyTriple_eq _ _

/-- The cover of `ℂ ∖ {0, 1}` attached to a pair and the unbranched part of the topological branched
cover underlying the pair have isomorphic monodromy triples, whatever the numberings of their
fibres. -/
theorem isoClass_monodromyTriple_toTopBranchedCover {n : ℕ} (hdegree : degree P.β = n)
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n)
    (ν' : (P.toTopBranchedCover hdegree).restrict ⁻¹' {basePt} ≃ Fin n) :
    PermutationTriple.IsoClass.mk
        ((P.toTopBranchedCover hdegree).isCoveringMap_restrict.monodromyTriple ν') =
      PermutationTriple.IsoClass.mk (P.isCoveringMap_restrict.monodromyTriple ν) :=
  -- Both covers have total space the points of `X` off the marked fibres, since the projection of
  -- `P.toTopBranchedCover hdegree` is `P.β` by definition, and both projections are `P.β`.
  P.isCoveringMap_restrict.isoClass_monodromyTriple_eq_of_homeomorph ν
    (P.toTopBranchedCover hdegree).isCoveringMap_restrict ν' (Homeomorph.refl _) <|
    P.restrict_toTopBranchedCover hdegree

/-! ### Connectedness of the cover -/

/-- **The cover attached to an analytic Belyi pair is path connected.** Its total space is the
connected surface `X` with the finitely many points over `0`, `1` and `∞` removed. -/
instance instPathConnectedSpacePreimageRange :
    PathConnectedSpace (P.β ⁻¹' range toOnePoint) :=
  -- The projection of `P.toTopBranchedCover rfl` is `⟨P.β, _⟩`, whose coercion is `P.β` by
  -- definition (`TauCeti.AnalyticBelyiPair.toTopBranchedCover_π_apply` is `rfl`), so the two
  -- preimages are the same subtype.
  (P.toTopBranchedCover rfl).instPathConnectedSpacePreimageRange

/-- Continuous maps over the sphere between analytic Belyi pairs are determined by their
value at one point over the thrice-punctured sphere. -/
theorem eq_of_β_of_apply_eq {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}
    {f g : P.X → Q.X} (hf : Continuous f) (hg : Continuous g)
    (hfβ : ∀ x, Q.β (f x) = P.β x) (hgβ : ∀ x, Q.β (g x) = P.β x)
    (x : P.β ⁻¹' range toOnePoint) (h : f x = g x) : f = g := by
  let lift (k : P.X → Q.X) (hk : ∀ z, Q.β (k z) = P.β z) (z : P.β ⁻¹' range toOnePoint) :
      Q.β ⁻¹' range toOnePoint := ⟨k z, by simpa only [mem_preimage, hk] using z.property⟩
  have he : lift f hfβ = lift g hgβ := by
    apply Q.isCoveringMap_restrict.eq_of_comp_eq ((hf.comp continuous_subtypeVal).subtype_mk _)
      ((hg.comp continuous_subtypeVal).subtype_mk _) _ x (Subtype.ext h)
    funext z
    apply isOpenEmbedding_toOnePoint.injective
    simpa only [comp_apply, toOnePoint_apply, coe_restrict_apply, lift] using
      (hfβ z).trans (hgβ z).symm
  exact Continuous.ext_on (P.toTopBranchedCover rfl).dense_preimage_range hf hg
    fun z hz ↦ congrArg Subtype.val (congrFun he ⟨z, hz⟩)

/-- Evaluating a family of continuous maps over the sphere at an unbranched point and
numbering its target fibre embeds the family into `Fin (degree Q.β)`. -/
theorem nonempty_embedding_fin_degree {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}
    {F : Type*} [FunLike F P.X Q.X] (hc : ∀ f : F, Continuous f)
    (hβ : ∀ (f : F) x, Q.β (f x) = P.β x) : Nonempty (F ↪ Fin (degree Q.β)) := by
  obtain ⟨x, hx⟩ := P.β.surjective (toOnePoint basePt)
  let eval (f : F) : Q.restrict ⁻¹' {basePt} :=
    ⟨⟨f x, ⟨basePt, ((hβ f x).trans hx).symm⟩⟩, isOpenEmbedding_toOnePoint.injective <| by
      simpa only [toOnePoint_apply, coe_restrict_apply] using (hβ f x).trans hx⟩
  have hinj : Injective eval := fun f g h ↦ DFunLike.coe_injective <|
    eq_of_β_of_apply_eq (hc f) (hc g) (hβ f) (hβ g) ⟨x, basePt, hx.symm⟩
      (congrArg (fun y : Q.restrict ⁻¹' {basePt} ↦ (y : Q.X)) h)
  exact ⟨(⟨eval, hinj⟩ : F ↪ Q.restrict ⁻¹' {basePt}).trans
    (Q.nonempty_restrict_preimage_singleton_equiv basePt).some.toEmbedding⟩

/-- The permutation triple of an analytic Belyi pair is connected. -/
theorem isConnected_isoClass : P.isoClass.IsConnected := by
  rw [P.isoClass_eq (P.nonempty_restrict_preimage_singleton_equiv basePt).some,
    PermutationTriple.IsoClass.isConnected_mk]
  exact P.isCoveringMap_restrict.isConnected_monodromyTriple _

/-- **The connected permutation triple of an analytic Belyi pair**, up to isomorphism: the class
`TauCeti.AnalyticBelyiPair.isoClass`, as a class of connected triples. It is computed by any
numbering of the fibre over `1/2` (`TauCeti.AnalyticBelyiPair.connectedIsoClass_eq`). -/
def connectedIsoClass : ConnectedIsoClass (degree P.β) :=
  .mk ⟨P.isCoveringMap_restrict.monodromyTriple
      (P.nonempty_restrict_preimage_singleton_equiv basePt).some,
    P.isCoveringMap_restrict.isConnected_monodromyTriple _⟩

/-- Forgetting connectedness, the connected permutation triple of a pair is its permutation
triple. -/
@[simp]
theorem forget_connectedIsoClass : P.connectedIsoClass.forget = P.isoClass := by
  rw [connectedIsoClass, ConnectedIsoClass.forget_mk, P.isoClass_eq]

/-- The connected permutation triple of an analytic Belyi pair is the class of the monodromy
triple for any numbering of the fibre over `1/2`. -/
theorem connectedIsoClass_eq (ν : P.restrict ⁻¹' {basePt} ≃ Fin (degree P.β)) :
    P.connectedIsoClass = .mk ⟨P.isCoveringMap_restrict.monodromyTriple ν,
      P.isCoveringMap_restrict.isConnected_monodromyTriple ν⟩ :=
  ConnectedIsoClass.forget_injective <| by
    rw [forget_connectedIsoClass, ConnectedIsoClass.forget_mk, P.isoClass_eq ν]

/-! ### The power maps -/

/-- **The power maps are Belyi maps.** For `n ≠ 0`, the Riemann sphere with the power map
`z ↦ z ^ n` is an analytic Belyi pair; it is ramified of index `n` over `0` and `∞` and
unramified elsewhere. For `n = 1` it is the trivial pair, the identity of the sphere. -/
-- The body is exposed so that the surface of the pair is `OnePoint ℂ` by definition.
@[expose]
def pow {n : ℕ} (hn : n ≠ 0) : AnalyticBelyiPair.{0} where
  X := OnePoint ℂ
  β := .spherePow hn
  branchValues_subset := (FiniteHolomorphicMap.branchValues_spherePow_subset hn).trans <| by
    simp [insert_subset_iff, mem_marked]

@[simp]
theorem coe_β_pow {n : ℕ} (hn : n ≠ 0) : ⇑(pow hn).β = OnePoint.map fun z : ℂ ↦ z ^ n :=
  FiniteHolomorphicMap.coe_spherePow hn

/-- The power map `z ↦ z ^ n` of the sphere is a Belyi map of degree `n`. -/
theorem degree_β_pow {n : ℕ} (hn : n ≠ 0) : degree (pow hn).β = n :=
  (congrArg degree (coe_β_pow hn)).trans degree_onePointMap_pow

/-- The power map `z ↦ z ^ n` is unramified over `1`. -/
theorem one_notMem_branchValues_β_pow {n : ℕ} (hn : n ≠ 0) :
    ((1 : ℂ) : OnePoint ℂ) ∉ (pow hn).β.branchValues := fun h ↦ by
  -- `(pow hn).β` is `spherePow hn` by definition.
  simpa using FiniteHolomorphicMap.branchValues_spherePow_subset hn h

end AnalyticBelyiPair

/-- **The map `z ↦ 4z(1 - z)` is a Belyi map.** The Riemann sphere with the map `z ↦ 4z(1 - z)`,
sending `∞` to `∞`, is an analytic Belyi pair of degree `2`. It is unramified over `0`, whose
preimages are `0` and `1`, and ramified of index `2` over `1`, at `1/2`, and over `∞`, at `∞`, so
its ramification partitions over `0`, `1` and `∞` are `[1, 1]`, `[2]` and `[2]`. The map is
`z ↦ (1 - T₂(1 - 2z)) / 2` for the Chebyshev polynomial `T₂ = 2x² - 1`. -/
-- The body is exposed so that the surface of the pair is `OnePoint ℂ` by definition.
@[expose]
def AnalyticBelyiPair.chebyshev : AnalyticBelyiPair.{0} where
  X := OnePoint ℂ
  β := .spherePolynomial RiemannSurface.natDegree_four_mul_X_mul_one_sub_X_pos
  branchValues_subset := by
    rw [RiemannSurface.branchValues_spherePolynomial_four_mul_X_mul_one_sub_X]
    simp [insert_subset_iff, mem_marked]

namespace AnalyticBelyiPair

/-- The Belyi map of `chebyshev` is the map `z ↦ 4z(1 - z)` of the sphere. -/
@[simp]
theorem coe_β_chebyshev : ⇑chebyshev.β = OnePoint.map fun z : ℂ ↦ 4 * z * (1 - z) :=
  (FiniteHolomorphicMap.coe_spherePolynomial _).trans
    RiemannSurface.onePointMap_eval_four_mul_X_mul_one_sub_X

/-- The Belyi map `z ↦ 4z(1 - z)` has degree `2`. -/
theorem degree_β_chebyshev : degree chebyshev.β = 2 :=
  -- The surface of `chebyshev` is `OnePoint ℂ` by definition, so `coe_β_chebyshev` applies.
  (congrArg degree coe_β_chebyshev).trans degree_onePointMap_four_mul_mul_one_sub

/-- The branch values of `z ↦ 4z(1 - z)` are exactly `1` and `∞`: it is unramified over `0`. -/
@[simp]
theorem branchValues_β_chebyshev : chebyshev.β.branchValues = {((1 : ℂ) : OnePoint ℂ), ∞} :=
  -- `chebyshev.β` is the polynomial map of `4X(1 - X)` by definition.
  RiemannSurface.branchValues_spherePolynomial_four_mul_X_mul_one_sub_X

end AnalyticBelyiPair

end TauCeti
