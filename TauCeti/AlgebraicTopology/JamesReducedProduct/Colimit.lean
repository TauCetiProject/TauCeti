/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Homotopy
public import TauCeti.AlgebraicTopology.Singular.CompactApproximation
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Category.TopCat.Limits.Basic
public import TauCeti.Topology.Homotopy.Extension.NeighborhoodDeformation
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The James reduced product is the colimit of its stages

Let `(X, x₀)` be a pointed space and `J_0 X ⊆ J_1 X ⊆ ⋯` the word-length filtration of the James
reduced product `J X` (`TauCeti.JamesReducedProduct.filtration`). The topology of `J X` is the
final topology of the reductions of words `k(Xⁿ) → J X`, with `k(Xⁿ)` the compactly generated
power, and the reductions of words of length `n` land in `J_n X`. So a set of reduced words is
closed as soon as it meets every stage in a relatively closed set: `J X` carries the topology
coherent with its stages
(`TauCeti.JamesReducedProduct.isCoherentWith_filtration`), and it is the colimit in `TopCat` of
the stages along their inclusions
(`TauCeti.JamesReducedProduct.isColimitSubspaceCoconeFiltration`). No separation or cell
structure is needed for this.

When `X` is `T₁`, so is `J X`, and every compact subset of `J X` then lies in a single stage. So
the homotopy groups of `J X` are the colimits of those of the stages: every class of
`π_N(J X, q)` at a point `q` of `J_r X` comes from `π_N(J_s X, q)` for some `s ≥ r`
(`TauCeti.JamesReducedProduct.exists_homotopyGroupMap_subtypeVal_filtration_eq`), and two classes
of `π_N(J_r X, q)` with the same image in `π_N(J X, q)` already have the same image in some
`π_N(J_s X, q)` (`TauCeti.JamesReducedProduct.exists_homotopyGroupMap_inclusion_filtration_eq`).
For a Hausdorff CW complex `X` all of whose cells other than the basepoint have dimension at least
`c ≥ 1`, the inclusions `J_r X → J X` are moreover highly connected
(`TauCeti.JamesReducedProduct.isNConnected_subtypeVal_filtration`), so that each homotopy group of
`J X` is already computed by a finite stage.

For singular homology a condition on the basepoint replaces `T₁`. If a neighbourhood of `x₀`
deforms into `x₀` (`TauCeti.NeighborhoodDeformation`), then applying the deformation to every
letter deforms `J X`, preserving the stages, to a map that sends a neighbourhood of each word into
a single stage. So a compact set of words is deformed into a stage, and `Hₙ(J X; M)` is the
colimit of the groups `Hₙ(J_r X; M)`
(`TauCeti.JamesReducedProduct.isColimitSingularHomologyFiltration`).

## Main results

* `TauCeti.JamesReducedProduct.isCoherentWith_filtration`: `J X` carries the topology coherent
  with the stages `J_r X`.
* `TauCeti.JamesReducedProduct.isColimitSubspaceCoconeFiltration`: `J X` is the colimit of its
  stages in `TopCat`.
* `TauCeti.JamesReducedProduct.isCoherentCompactApprox_subspaceCocone_filtration`: for `X` a `T₁`
  space, the stages approximate `J X` coherently on compact sets, the input of the colimit API for
  homotopy and homology (`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`).
* `TauCeti.JamesReducedProduct.exists_homotopyGroupMap_subtypeVal_filtration_eq`,
  `TauCeti.JamesReducedProduct.exists_homotopyGroupMap_inclusion_filtration_eq`: for `X` a `T₁`
  space, `π_N(J X, q)` is the colimit of the groups `π_N(J_s X, q)`.
* `TauCeti.JamesReducedProduct.oneNeighborhoodDeformation`: a neighbourhood of the empty word
  deforms into it when a neighbourhood of the basepoint deforms into the basepoint.
* `TauCeti.JamesReducedProduct.isColimitSingularHomologyFiltration`: if a neighbourhood of the
  basepoint deforms into it, `Hₙ(J X; M)` is the colimit of the groups `Hₙ(J_r X; M)`.
* `TauCeti.JamesReducedProduct.exists_singularHomologyMap_subtypeVal_filtration_eq`,
  `TauCeti.JamesReducedProduct.exists_reducedSingularHomologyFunctor_map_subtypeVal_filtration_eq`:
  in that case every homology class and every reduced homology class of `J X` comes from a stage.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, p. 224, for `J(X)` with the weak topology of its stages, and the proof of
  Proposition 4.13 for the homotopy groups of an increasing union.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology
open scoped Topology.Homotopy

universe u v

namespace TauCeti.JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

variable (X x₀) in
/-- **The James reduced product carries the topology coherent with its stages**: a set of reduced
words meeting every stage `J_r X` in a relatively closed set is closed. -/
theorem isCoherentWith_filtration : IsCoherentWith (range (filtration X x₀)) := by
  refine .of_isClosed fun t ht ↦ isClosed_iff.2 fun n S g ↦ ?_
  -- The reduced words of a family of words of length `n` form a continuous family in `J_n X`, and
  -- the preimage of `t` is the preimage of its trace on `J_n X`.
  have hg : Continuous fun s ↦ (⟨mk (g s), mk_mem_filtration (g s)⟩ : filtration X x₀ n) :=
    (continuous_iff.1 continuous_id n S g).subtype_mk _
  exact (ht _ ⟨n, rfl⟩).preimage hg

variable (X x₀) in
/-- **The James reduced product is the colimit of its stages** in `TopCat`, along the inclusions
`J_r X ⊆ J_(r+1) X`. -/
def isColimitSubspaceCoconeFiltration :
    IsColimit (TopCat.subspaceCocone (filtration_monotone (X := X) (x₀ := x₀))) :=
  TopCat.isColimitOfIsCoherentWith _ iUnion_filtration (isCoherentWith_filtration X x₀)

section Homology

variable (N : NeighborhoodDeformation ({x₀} : Set X))

/-- Every word has a neighbourhood that the endpoint of a neighbourhood deformation of the
basepoint, applied to every letter, sends into a single stage: the words with at most as many
letters away from the basepoint. The number of these letters is additive in the word. -/
private theorem exists_mem_interior_preimage_filtration :
    ∃ c : JamesReducedProduct X x₀ →* Multiplicative ℕ,
      ∀ w, w ∈ interior (map N.endpoint N.endpoint_self ⁻¹' filtration X x₀ (c w).toAdd) := by
  classical
  let U : Set X := interior (N.endpoint ⁻¹' {x₀})
  have hx₀ : x₀ ∈ U := subset_interior_iff_mem_nhdsSet.2 N.preimage_endpoint_mem_nhdsSet rfl
  -- The number of letters of a word outside `U`.
  let c : JamesReducedProduct X x₀ →* Multiplicative ℕ :=
    liftMonoidHom (fun x ↦ .ofAdd (Uᶜ.indicator 1 x)) (by simp [hx₀])
  have hc {n : ℕ} (v : Fin n → X) : (c (mk v)).toAdd = ∑ i, Uᶜ.indicator (1 : X → ℕ) (v i) := by
    simp [c, List.sum_ofFn]
  refine ⟨c, fun w ↦ mem_interior.2
    ⟨{w' | (c w').toAdd < (c w).toAdd + 1}, fun w' hw' ↦ ?_, ?_, Nat.lt_succ_self _⟩⟩
  · obtain ⟨n, v, rfl⟩ := exists_mk_eq w'
    rw [mem_preimage, map_mk, mem_filtration_iff, length_mk, Finset.card_filter]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) ((hc v).symm.trans_le (Nat.lt_succ_iff.1 hw'))
    by_cases hi : v i ∈ U
    · simp [show N.endpoint (v i) = x₀ from interior_subset hi]
    · simp only [mem_compl_iff, hi, not_false_eq_true, indicator_of_mem, Pi.one_apply]
      split_ifs <;> simp
  · refine isOpen_iff.2 fun n S g ↦ ?_
    simp only [preimage_ofPred_eq, hc]
    have hs : UpperSemicontinuous fun s : S ↦ ∑ i, Uᶜ.indicator (1 : X → ℕ) (g s i) :=
      upperSemicontinuous_sum fun i _ ↦
        (isOpen_interior.isClosed_compl.upperSemicontinuous_indicator zero_le_one).comp
          ((continuous_apply i).comp g.continuous)
    exact hs.isOpen_preimage _

private theorem iUnion_interior_preimage_filtration :
    ⋃ r, interior (map N.endpoint N.endpoint_self ⁻¹' filtration X x₀ r) = univ :=
  have ⟨_, hc⟩ := exists_mem_interior_preimage_filtration N
  eq_univ_of_forall fun w ↦ mem_iUnion.2 ⟨_, hc w⟩

/-- **A neighbourhood of the empty word deforms into it**: a deformation of a neighbourhood of the
basepoint, applied to every letter, sends a word with all letters near the basepoint to the empty
word. -/
def oneNeighborhoodDeformation :
    NeighborhoodDeformation ({1} : Set (JamesReducedProduct X x₀)) where
  deformation := (mapHomotopy (ContinuousMap.id_apply x₀) N.homotopyRel).toContinuousMap
  deformation_zero w := by
    refine ((mapHomotopy _ N.homotopyRel).apply_zero w).trans ?_
    rw [map_id]
    -- The continuous map underlying the identity homomorphism is the identity by definition.
    rfl
  mapsTo_deformation t w hw := by
    rw [mem_singleton_iff.1 hw]
    exact (mapHomotopy_apply _ _ _).trans (map_one _)
  preimage_deformation_one_mem_nhdsSet := by
    obtain ⟨c, hc⟩ := exists_mem_interior_preimage_filtration N
    have h := hc 1
    rw [map_one, toAdd_one, filtration_zero] at h
    rw [nhdsSet_singleton]
    refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 h) fun w hw ↦ ?_
    exact ((mapHomotopy _ N.homotopyRel).apply_one w).trans hw

/-- The deformation of a neighbourhood of the empty word applies the deformation of `X` to every
letter. -/
@[simp]
theorem oneNeighborhoodDeformation_deformation (p : unitInterval × JamesReducedProduct X x₀) :
    (oneNeighborhoodDeformation N).deformation p =
      map (N.homotopyRel.toHomotopy.curry p.1)
        (N.homotopyRel.curry_apply_eq (ContinuousMap.id_apply x₀) p.1) p.2 :=
  mapHomotopy_apply _ _ _

include N in
/-- A compact set of words is deformed into a single stage. -/
private theorem exists_mapsTo_filtration {K : Set (JamesReducedProduct X x₀)} (hK : IsCompact K)
    (r : ℕ) :
    ∃ s, r ≤ s ∧ MapsTo (map N.endpoint N.endpoint_self) K (filtration X x₀ s) := by
  obtain ⟨s, hs⟩ := hK.elim_directed_cover _ (fun _ ↦ isOpen_interior)
    ((subset_univ K).trans (iUnion_interior_preimage_filtration N).superset)
    (Monotone.directed_le fun _ _ h ↦ interior_mono (preimage_mono (filtration_monotone h)))
  exact ⟨max r s, le_max_left _ _, fun w hw ↦
    filtration_monotone (le_max_right r s) (mem_preimage.1 (interior_subset (hs hw)))⟩

variable (X x₀) in
/-- **The homology of the James reduced product is the colimit of the homology of its stages**, when
the basepoint has a neighbourhood that deforms into it. The space `X` need not be `T₁`. -/
def isColimitSingularHomologyFiltration (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    {k : Type v} [Ring k] (M : ModuleCat.{u} k) (n : ℕ) :
    IsColimit (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj M).mapCocone
      (TopCat.subspaceCocone (filtration_monotone (X := X) (x₀ := x₀)))) := by
  refine isColimitMapCoconeSingularHomologyOfCompactApprox M n _ (fun K hK ↦ ?_)
    fun r K L _ hL hKL ↦ ?_
  · obtain ⟨N⟩ := hx₀
    obtain ⟨s, -, hs⟩ := exists_mapsTo_filtration N hK 0
    refine ⟨s, ⟨hs.restrict, (map _ _).continuous_toFun.restrict hs⟩, ?_⟩
    have h : (map N.endpoint N.endpoint_self).toContinuousMap.Homotopic (.id _) := by
      have h := (mapHomotopy (ContinuousMap.id_apply x₀) N.homotopyRel).toHomotopy.symm
      rw [map_id] at h
      -- The continuous map underlying the identity homomorphism is the identity by definition.
      exact ⟨h⟩
    -- The leg of the cocone at `s` is the inclusion of `J_s X`, so its composite with the
    -- restricted map is by definition the endpoint map on `K`.
    exact h.comp (.refl (ContinuousMap.subtypeVal K))
  · obtain ⟨N⟩ := hx₀
    obtain ⟨s, hrs, hs⟩ := exists_mapsTo_filtration N hL r
    let e : C(L, filtration X x₀ s) := ⟨hs.restrict, (map _ _).continuous_toFun.restrict hs⟩
    refine ⟨s, homOfLE hrs, e, ?_⟩
    have h : (filtrationMap N.endpoint N.endpoint_self s).Homotopic (.id _) := by
      simpa only [filtrationMap_id] using ContinuousMap.Homotopic.symm
        ⟨(filtrationMapHomotopy (ContinuousMap.id_apply x₀) N.homotopyRel s).toHomotopy⟩
    let i : C(K, filtration X x₀ s) :=
      (ContinuousMap.inclusion (filtration_monotone hrs)).comp (ContinuousMap.subtypeVal K)
    -- On `K` the map `e` is the restriction of the endpoint to the stage `J_s X`.
    have he : (filtrationMap N.endpoint N.endpoint_self s).comp i =
        e.comp ⟨hKL.restrict, (ContinuousMap.subtypeVal _).continuous.restrict hKL⟩ :=
      ContinuousMap.ext fun w ↦ Subtype.ext (coe_filtrationMap N.endpoint _ s (i w))
    -- The transition map from `J_r X` to `J_s X` is by definition the inclusion, so `i` is its
    -- composite with the inclusion of `K`.
    exact he ▸ h.comp (.refl i)

/-- **Every homology class of `J X` comes from a stage `J_r X` of the word-length filtration**, when
a neighbourhood of the basepoint deforms into it. -/
theorem exists_singularHomologyMap_subtypeVal_filtration_eq (k : Type u) [Ring k]
    (hN : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (n : ℕ)
    (c : ((singularChains k).obj (.of (JamesReducedProduct X x₀))).homology n) :
    ∃ r y, ContinuousMap.singularHomologyMap k n (.subtypeVal (filtration X x₀ r)) y = c := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} k)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  -- The legs of the cocone are by definition the maps induced by `ContinuousMap.subtypeVal`.
  exact Concrete.isColimit_exists_rep _
    (isColimitSingularHomologyFiltration X x₀ hN (ModuleCat.of k k) n) c

/-- **Every reduced homology class of `J X` comes from a stage `J_r X` of the word-length
filtration**, with coefficients in any module, when a neighbourhood of the basepoint deforms into
it. -/
theorem exists_reducedSingularHomologyFunctor_map_subtypeVal_filtration_eq {k : Type v} [Ring k]
    (M : ModuleCat.{u} k) (hN : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (n : ℕ)
    (c : (reducedSingularHomologyFunctor M n).obj (TopCat.of (JamesReducedProduct X x₀))) :
    ∃ r y, (reducedSingularHomologyFunctor M n).map
      (TopCat.ofHom (.subtypeVal (filtration X x₀ r))) y = c := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} k)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  -- The legs of the cocone are by definition the maps induced by `ContinuousMap.subtypeVal`.
  obtain ⟨r, y, hy⟩ := Concrete.isColimit_exists_rep _
    (isColimitSingularHomologyFiltration X x₀ hN M n) ((reducedSingularHomologyι M n).app _ c)
  -- Reduced homology is the pullback of homology.
  obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback ((isPullback_reducedSingularHomologyι M
    (TopCat.ofHom (.subtypeVal (filtration X x₀ r))) n).map (forget _)) c y hy.symm
  exact ⟨r, z, hz⟩

end Homology

variable [T1Space X] {N : Type*} [Finite N]

/-- The stages of the James reduced product of a `T₁` space form a coherent approximation of it on
compact sets: it is their sequential colimit, the stages are `T₁` and their inclusions are
embeddings. -/
theorem isCoherentCompactApprox_subspaceCocone_filtration :
    (TopCat.subspaceCocone (filtration_monotone (X := X) (x₀ := x₀))).IsCoherentCompactApprox :=
  have (r : ℕ) :
      T1Space ((TopCat.subspaceDiagram (filtration_monotone (X := X) (x₀ := x₀))).obj r) :=
    inferInstanceAs (T1Space (filtration X x₀ r))
  TopCat.isCoherentCompactApprox_of_isColimit (isColimitSubspaceCoconeFiltration X x₀)
    fun _ ↦ IsEmbedding.subtypeVal

/-- **Every homotopy class of the James reduced product comes from a stage.** If `X` is `T₁`,
then for every point `q` of the stage `J_r X`, every class of `π_N(J X, q)` is the image of a
class of `π_N(J_s X, q)` for some `s ≥ r`. -/
theorem exists_homotopyGroupMap_subtypeVal_filtration_eq {r : ℕ} (q : filtration X x₀ r)
    (x : HomotopyGroup N (JamesReducedProduct X x₀) q) :
    ∃ (s : ℕ) (hrs : r ≤ s)
      (y : HomotopyGroup N (filtration X x₀ s) (inclusion (filtration_monotone hrs) q)),
      HomotopyGroup.map (ContinuousMap.subtypeVal _) rfl y = x := by
  obtain ⟨s, f, y, hy⟩ :=
    isCoherentCompactApprox_subspaceCocone_filtration.exists_homotopyGroupMap_ι_app_eq q x
  -- The stages, the bonding maps and the legs of `TopCat.subspaceCocone` are by definition the
  -- subspaces `J_s X`, their inclusions and `ContinuousMap.subtypeVal`.
  exact ⟨s, leOfHom f, y, hy⟩

/-- **Homotopy classes of a stage identified in the James reduced product are identified at a
later stage.** If `X` is `T₁`, and two classes of `π_N(J_r X, q)` have the same image in
`π_N(J X, q)`, then they have the same image in `π_N(J_s X, q)` for some `s ≥ r`. -/
theorem exists_homotopyGroupMap_inclusion_filtration_eq {r : ℕ} {q : filtration X x₀ r}
    {a b : HomotopyGroup N (filtration X x₀ r) q}
    (h : HomotopyGroup.map (ContinuousMap.subtypeVal _) rfl a =
      HomotopyGroup.map (ContinuousMap.subtypeVal _) rfl b) :
    ∃ (s : ℕ) (hrs : r ≤ s),
      HomotopyGroup.map (ContinuousMap.inclusion (filtration_monotone hrs)) rfl a =
        HomotopyGroup.map (ContinuousMap.inclusion (filtration_monotone hrs)) rfl b := by
  obtain ⟨s, f, hf⟩ := exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
    isCoherentCompactApprox_subspaceCocone_filtration.exists_comp_ι_app_homotopic_map h
  -- The bonding maps of `TopCat.subspaceDiagram` are by definition the inclusions of the stages.
  exact ⟨s, leOfHom f, hf⟩

end TauCeti.JamesReducedProduct
