/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic

/-!
# The dual graph of a smooth curve

Let `X` be a prestable curve over a field `K` that is smooth, that is, whose smooth locus is all
of `X`. Its singular subscheme is empty, so blowing it up changes nothing: the blowup morphism is
an isomorphism (`AlgebraicGeometry.Scheme.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top`,
from `AlgebraicGeometry.Scheme.isIso_blowupToBase_singularLocus_restrict_smoothLocus`). Over a
separably closed field the dual graph `AlgebraicGeometry.Scheme.dualGraph` of `X` therefore has no
edges, and when `X` is irreducible it has a single vertex, of genus the genus of `X`, carrying
every marking. Its log-canonical degree is `2g(X) - 2 + n` for `n` markings, so the dual graph is
stable exactly when `2 < 2g(X) + n`.

## Main results

In the namespace `AlgebraicGeometry.Scheme`:

* `isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top`: for a smooth curve, the blowup along
  the singular subscheme is an isomorphism.
* `isEmpty_dualGraph_edge_of_smoothLocus_eq_top`: a smooth curve has no nodes.
* `subsingleton_dualGraph_vertex_of_smoothLocus_eq_top`: a smooth irreducible curve has a single
  component.
* `dualGraph_genus_of_smoothLocus_eq_top`: that component has the genus of the curve.
* `logCanonicalDegree_dualGraph_of_smoothLocus_eq_top` and
  `isStable_dualGraph_iff_of_smoothLocus_eq_top`: its log-canonical degree is `2g - 2 + n`, and the
  dual graph is stable exactly when `2 < 2g + n`.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- **Blowing up the singular subscheme of a smooth curve changes nothing.** If the smooth locus
of a prestable curve is all of it, the blowup along its singular subscheme is an isomorphism. -/
theorem isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top
    (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) : IsIso (X.singularLocus K).blowupToBase := by
  have := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := K)
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun _ : Unit ↦ (X ↘ Spec (.of K)).smoothLocus) (by simp [hs])).2 fun _ ↦ this

/-- The blowup of a smooth irreducible curve along its singular subscheme is irreducible. -/
theorem irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top [IrreducibleSpace X]
    (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    IrreducibleSpace (X.singularLocus K).blowup := by
  have := X.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top hs
  let h := (X.singularLocus K).blowupToBase.homeomorph
  rw [irreducibleSpace_def]
  have := (IrreducibleSpace.isIrreducible_univ X).image h.symm h.symm.continuous.continuousOn
  rwa [Set.image_univ_of_surjective h.symm.surjective] at this

variable [IsSepClosed K] {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- **A smooth curve has no nodes**: its dual graph has no edges. -/
theorem isEmpty_dualGraph_edge_of_smoothLocus_eq_top (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    IsEmpty (X.dualGraph p).Edge :=
  (X.dualGraphEdgeEquiv p).isEmpty_congr.2
    ⟨fun x ↦ x.property (show x.val ∈ ((X ↘ Spec (.of K)).smoothLocus : Set X) by simp [hs])⟩

/-- **A smooth irreducible curve has a single component**: its dual graph has one vertex. -/
theorem subsingleton_dualGraph_vertex_of_smoothLocus_eq_top [IrreducibleSpace X]
    (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) : Subsingleton (X.dualGraph p).Vertex := by
  have := X.irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top hs
  refine (X.dualGraphVertexEquiv p).subsingleton_congr.2 ?_
  rw [irreducibleComponents_eq_singleton]
  infer_instance

/-- **The component of a smooth irreducible curve has the genus of the curve**: it is the whole
blowup, which is isomorphic to the curve over `K`. -/
theorem dualGraph_genus_of_smoothLocus_eq_top [IrreducibleSpace X]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) (v : (X.dualGraph p).Vertex) :
    (X.dualGraph p).genus v = X.genus K := by
  have := X.isIso_blowupToBase_singularLocus_of_smoothLocus_eq_top hs
  have := X.irreducibleSpace_blowup_singularLocus_of_smoothLocus_eq_top hs
  let w := X.dualGraphVertexEquiv p v
  have hw : (w : Set (X.singularLocus K).blowup) = Set.univ :=
    irreducibleComponents_eq_singleton.subset w.property
  have : IsIso (X.blowupComponent w).ι := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun b ↦ ?_⟩⟩
    rw [← Set.mem_range, Opens.range_ι, coe_blowupComponent, hw]
    trivial
  let e := (X.blowupComponent w).ι ≫ (X.singularLocus K).blowupToBase
  have : e.IsOver (Spec (.of K)) := ⟨by rw [blowupComponent_over, Category.assoc]⟩
  rw [dualGraph_genus]
  exact genus_eq_of_isIso K e

variable [Fintype ι]

/-- **The log-canonical degree of a smooth irreducible curve** with `n` markings is
`2g - 2 + n`: its single component has no branches over nodes and carries every marking. -/
theorem logCanonicalDegree_dualGraph_of_smoothLocus_eq_top [IrreducibleSpace X]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) (v : (X.dualGraph p).Vertex) :
    (X.dualGraph p).logCanonicalDegree v = 2 * (X.genus K : ℤ) - 2 + Fintype.card ι := by
  have := X.isEmpty_dualGraph_edge_of_smoothLocus_eq_top p hs
  have := X.subsingleton_dualGraph_vertex_of_smoothLocus_eq_top p hs
  rw [DualGraph.logCanonicalDegree_def, X.dualGraph_genus_of_smoothLocus_eq_top p hs,
    DualGraph.valence_def, DualGraph.numMarkings_def]
  simp [Subsingleton.elim _ v]

/-- **The dual graph of a smooth irreducible curve is stable exactly when `2 < 2g + n`**, for `n`
markings. -/
theorem isStable_dualGraph_iff_of_smoothLocus_eq_top [IrreducibleSpace X]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hs : (X ↘ Spec (.of K)).smoothLocus = ⊤) :
    (X.dualGraph p).IsStable ↔ 2 < 2 * X.genus K + Fintype.card ι := by
  simp only [DualGraph.isStable_iff, X.logCanonicalDegree_dualGraph_of_smoothLocus_eq_top p hs]
  exact ⟨fun h ↦ by have := h (Classical.arbitrary _); omega, fun h _ ↦ by omega⟩

end AlgebraicGeometry.Scheme
