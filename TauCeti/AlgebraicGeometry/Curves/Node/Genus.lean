/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Cohomology.Trivial.Evaluation
import TauCeti.AlgebraicGeometry.Curves.Node.DeltaInvariant
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology

/-!
# Counting nodes over the ground field

For a proper nodal curve X over a field k, let Y be the blowup of its singular
subscheme Σ. Then χ(𝒪_Y) = χ(𝒪_X) + deg Σ. Keeping both spaces of global functions
in the formula allows disconnected curves and nonsplit nodes.

Suppose X is nonempty and h¹(𝒪_X) ≤ 1. If n distinct nodes have been found and
evaluation at n rational points of Y detects global functions, these are all the nodes.
Equality forces the nodes to be rational, h¹(𝒪_Y) = 0 and h¹(𝒪_X) = 1. This says nothing
about the splitting of the two branches. For a cycle one can take one point
on each normalization component, even for a self-node or two components meeting twice.

## References

* The Stacks Project, [Section 53.19, Nodal curves](https://stacks.math.columbia.edu/tag/0C46).
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
universe u v
namespace AlgebraicGeometry.Scheme
open Modules
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

variable [IsProper (X ↘ Spec (.of k))]

/-- Blowing up the singular subscheme increases the Euler characteristic of the
structure sheaf by its degree, counting each node with its residue field degree. -/
theorem eulerCharBelow_blowup_eq_add_finrank_singularLocus
    (hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (s : Spec (.of k)) :
    letI := hn.syntomic
    letI := X.singularLocusBlowupOver k
    eulerCharBelow k (X.singularLocus k).blowup
      (InvertibleSheaf.trivial (X.singularLocus k).blowup).obj 2 =
      eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 +
        (((X.singularLocus k).subschemeι ≫ X ↘ Spec (.of k)).finrank s : ℤ) := by
  let := hn.syntomic
  let := X.singularLocusBlowupOver k
  have : IsReduced X := hn.isReduced
  have := X.surjective_blowupToBase_singularLocus hn
  have := X.isFinite_blowupToBase_singularLocus hn
  have := X.isModification_blowupToBase_singularLocus hn
  have : IsSchemeTheoreticallyDominant (X.singularLocus k).blowupToBase := .of_isDominant _
  have := X.isOver_blowupToBase_singularLocus (K := k)
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := X.isProper_blowup_singularLocus hn
  rw [← X.finrank_globalSections_cokernel_blowupToBase_singularLocus hn s]
  exact Modules.eulerCharBelow_trivial_eq_add_of_isModification k
    (X.topologicalKrullDim_le_one_of_atWorstNodal hn) (X.singularLocus k).blowupToBase

/-- The genus formula with the dimensions of both rings of global functions retained.
No connectedness or rationality assumption on the nodes is needed. -/
theorem finrank_singularLocus_add_genus_blowup
    (hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (s : Spec (.of k)) :
    letI := hn.syntomic
    letI := X.singularLocusBlowupOver k
    letI := X.isOver_blowupToBase_singularLocus (K := k)
    letI := X.isProper_blowup_singularLocus hn
    ((X.singularLocus k).subschemeι ≫ X ↘ Spec (.of k)).finrank s +
        (X.singularLocus k).blowup.genus k +
        Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) =
      X.genus k + Module.finrank k
        (Cohomology (InvertibleSheaf.trivial (X.singularLocus k).blowup).obj 0) := by
  let := hn.syntomic
  let := X.singularLocusBlowupOver k
  let := X.isOver_blowupToBase_singularLocus (K := k)
  let := X.isProper_blowup_singularLocus hn
  have he := X.eulerCharBelow_blowup_eq_add_finrank_singularLocus hn s
  rw [eulerCharBelow_two, eulerCharBelow_two] at he
  rw [genus_def, genus_def]
  omega

/-- On a nonempty proper nodal curve of genus at most one, as many distinct nodes as
the dimension of global functions on the blowup exhaust the singular locus. The curve
then has genus one, its nodes are rational and the blowup has genus zero. -/
theorem bijective_nodes_and_genus_of_genus_le_one [Nonempty X]
    (hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (hg : X.genus k ≤ 1) :
    letI := hn.syntomic
    letI := X.singularLocusBlowupOver k
    letI := X.isOver_blowupToBase_singularLocus (K := k)
    letI := X.isProper_blowup_singularLocus hn
    ∀ {ι : Type v} (s : ι → (X.singularLocus k).subscheme),
      Function.Injective s →
      Module.finrank k (Cohomology (InvertibleSheaf.trivial (X.singularLocus k).blowup).obj 0) ≤
        Nat.card ι → Function.Bijective s ∧ X.genus k = 1 ∧
          (X.singularLocus k).blowup.genus k = 0 ∧
          ∀ x, ((X.singularLocus k).subschemeι ≫ X ↘ Spec (.of k)).residueDegree x = 1 := by
  let := hn.syntomic
  let := X.singularLocusBlowupOver k
  let := X.isOver_blowupToBase_singularLocus (K := k)
  let := X.isProper_blowup_singularLocus hn
  intro ι s hs hb
  let f := (X.singularLocus k).subschemeι ≫ X ↘ Spec (.of k)
  have : IsFinite f := X.isFinite_singularLocus_subschemeι_comp hn
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have ht := X.isArtinianScheme_singularLocus_subscheme hn
  have he := X.finrank_singularLocus_add_genus_blowup hn default
  have hp := Modules.finrank_cohomology_zero_trivial_pos k (X := X)
  have hc := f.natCard_le_finrank_of_field default
  have hl := Nat.card_le_card_of_injective s hs
  have hr : ∀ x, f.residueDegree x = 1 := by
    apply f.residueDegree_eq_one_of_finrank_le_natCard default
    unfold f
    omega
  unfold f at hc
  exact ⟨(Nat.bijective_iff_injective_and_card s).mpr ⟨hs, by omega⟩,
    by omega, by omega, hr⟩

/-- If the global functions on the blowup are detected by as many rational points as
there are labelled nodes, the labels are exhaustive for a curve of genus at most one. -/
theorem bijective_nodes_of_injective_eval [Nonempty X]
    (hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k))) (hg : X.genus k ≤ 1) :
    letI := hn.syntomic
    ∀ {ι : Type v} (s : ι → (X.singularLocus k).subscheme), Function.Injective s →
      ∀ p : ι → (Spec (.of k) ⟶ (X.singularLocus k).blowup),
      (∀ i, p i ≫ (X.singularLocus k).blowupToBase ≫ X ↘ Spec (.of k) = 𝟙 _) →
      Function.Injective (fun a : Γ((X.singularLocus k).blowup, ⊤) ↦
        fun i ↦ (p i).appTop a) → Function.Bijective s := by
  let := hn.syntomic
  let := X.singularLocusBlowupOver k
  intro ι s hs p hp hi
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have := X.isArtinianScheme_singularLocus_subscheme hn
  have := Finite.of_injective _ hs
  exact (X.bijective_nodes_and_genus_of_genus_le_one hn hg s hs
    ((X.singularLocus k).blowup.finrank_cohomology_zero_trivial_le_of_injective_eval p hp hi)).1

end AlgebraicGeometry.Scheme
