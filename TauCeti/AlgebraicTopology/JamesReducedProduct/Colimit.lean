/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Basic
public import TauCeti.Topology.Category.TopCat.Limits.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation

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

universe u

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
