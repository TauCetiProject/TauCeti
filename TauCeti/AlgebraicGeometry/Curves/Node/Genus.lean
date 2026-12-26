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
import TauCeti.AlgebraicGeometry.Curves.Node.DeltaInvariant
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology

/-!
# Counting nodes over the ground field

For a proper nodal curve X over a field k, let Y be the blowup of its singular
subscheme Σ. Then χ(𝒪_Y) = χ(𝒪_X) + deg Σ. Keeping both spaces of global functions
in the formula allows disconnected curves and nonsplit nodes.

For a split cycle the normalization has one rational component per edge.
Thus when the global functions on the curve are the constants, the genus formula
gives genus one. The dual graph calculation uses the Euler characteristic identity.

## References

* The Stacks Project, [Section 53.19, Nodal curves](https://stacks.math.columbia.edu/tag/0C46).
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
universe u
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

end AlgebraicGeometry.Scheme
