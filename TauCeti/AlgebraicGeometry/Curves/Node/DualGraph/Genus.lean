/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Curves.Node.DeltaInvariant
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# The arithmetic genus of a prestable curve and its dual graph

Let `X` be a prestable curve over a field `K`, a proper connected curve with at worst nodes, and
let `ν : X^ν ⟶ X` be the blowup of its singular subscheme, the finite modification separating the
branches at every node (`AlgebraicGeometry.Scheme.isModification_blowupToBase_singularLocus`). The
structure sheaf sequence `0 ⟶ 𝒪_X ⟶ ν_* 𝒪_{X^ν} ⟶ Q ⟶ 0` compares the cohomology of `X` with
that of the regular curve `X^ν`, whose components are the vertices of the dual graph of `X`
(`AlgebraicGeometry.Scheme.dualGraph`). Its cokernel `Q` is supported at the nodes, and the
dimension `δ = dim_K Γ(X, Q)` of its global sections is the total `δ`-invariant of `X`.

This file proves:

* `AlgebraicGeometry.Scheme.genus_add_card_vertex_dualGraph`: over an algebraically closed
  field, the **genus formula with `δ`-invariant**

  `pₐ(X) + #V = Σ_v g_v + 1 + δ`,

  where `V` is the set of vertices of the dual graph and `g_v` the genus of the component of
  `X^ν` at `v`. The global functions on `X` and on each component of `X^ν` are the constants, so
  `χ(𝒪_X) = 1 - pₐ(X)` and `χ(𝒪_{X^ν}) = Σ_v (1 - g_v)`, and the structure sheaf sequence gives
  `χ(𝒪_{X^ν}) = χ(𝒪_X) + δ`.
* `AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus_dualGraph`: the **genus formula**
  `pₐ(X) = Σ_v g_v + b₁`, the arithmetic genus `TauCeti.DualGraph.arithmeticGenus` of the dual
  graph. Each node contributes one to `δ`
  (`Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard`), so that `δ`
  is the number of edges of the dual graph, and `b₁ = #E - #V + 1`.

## References

* [The Stacks Project, Lemma 53.19.3](https://stacks.math.columbia.edu/tag/0CE4) and
  [Lemma 33.41.1](https://stacks.math.columbia.edu/tag/0C45).
* R. Hartshorne, *Algebraic Geometry*, Exercise IV.1.8.
* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter IV, §1, Proposition 1.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

variable (K) in
/-- The blowup of a prestable curve along its singular subscheme, as a scheme over the base field
through the blowup morphism. -/
private abbrev blowupOver : (X.singularLocus K).blowup.Over (Spec (.of K)) :=
  ⟨(X.singularLocus K).blowupToBase ≫ X ↘ Spec (.of K)⟩

variable {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- Over an algebraically closed field, the Euler characteristic of the structure sheaf of the
blowup is the sum of `1 - g_v` over the vertices of the dual graph. -/
private theorem eulerCharBelow_blowup [IsAlgClosed K] :
    let := X.blowupOver K
    Modules.eulerCharBelow K (X.singularLocus K).blowup
        (InvertibleSheaf.trivial (X.singularLocus K).blowup).obj 2 =
      ∑ v, (1 - ((X.dualGraph p).genus v : ℤ)) := by
  intro
  let e := X.dualGraphVertexEquiv p
  have hcover : ⨆ v, X.blowupComponent (e v) = ⊤ := by
    rw [e.iSup_comp (g := X.blowupComponent), X.iSup_blowupComponent_eq_top K]
  have hdisj : Pairwise (Function.onFun Disjoint fun v ↦ X.blowupComponent (e v)) :=
    fun v w hvw ↦ X.pairwise_disjoint_blowupComponent K (e.injective.ne hvw)
  rw [eulerCharBelow_eq_sum_clopenCover _ K hcover hdisj _ 2 fun i _ v ↦ Module.Finite.equiv
    (Modules.cohomologyBaseLinearEquivOfIso K (InvertibleSheaf.restrictTrivialObjIso
      (X.blowupComponent (e v)).ι) i).symm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine (Modules.eulerCharBelow_congr K (InvertibleSheaf.restrictTrivialObjIso
      (X.blowupComponent (e v)).ι) 2).trans ?_
  -- the global functions on a component are integral over `K`, hence constants
  rw [dualGraph_genus]
  exact eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K
    (IsAlgClosed.ringHom_bijective_of_isIntegral _
      (Modules.isIntegral_baseRingToGlobalSections _ K)).2

/-- **The genus formula with `δ`-invariant.** For a prestable curve `X` over an algebraically
closed field `K`, with dual graph of vertex set `V` and vertex genera `g_v`, let `ν : X^ν ⟶ X` be
the blowup of the singular subscheme and `δ = dim_K Γ(X, Q)` for the cokernel `Q` of
`𝒪_X ⟶ ν_* 𝒪_{X^ν}`. Then `pₐ(X) + #V = Σ_v g_v + 1 + δ`. -/
theorem genus_add_card_vertex_dualGraph [IsAlgClosed K] :
    X.genus K + Fintype.card (X.dualGraph p).Vertex =
      ∑ v, (X.dualGraph p).genus v + 1 +
        Module.finrank K Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
          (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules), ⊤) := by
  let := X.blowupOver K
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsReduced X := hnodal.isReduced
  have : Surjective (X.singularLocus K).blowupToBase :=
    X.surjective_blowupToBase_singularLocus hnodal
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  have : IsModification (X.singularLocus K).blowupToBase :=
    X.isModification_blowupToBase_singularLocus hnodal
  have : IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase := .of_isDominant _
  have : (X.singularLocus K).blowupToBase.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have hdim : topologicalKrullDim X ≤ 1 :=
    ((familyOfCurves_iff_of_field (X ↘ Spec (.of K))).mp inferInstance).2
  -- the blowup is proper over `K`, being finite over the proper curve `X`
  have : IsProper ((X.singularLocus K).blowup ↘ Spec (.of K)) := inferInstanceAs (IsProper (_ ≫ _))
  have : Nonempty X := (X ↘ Spec (.of K)).surjective.nonempty
  have hχ := Modules.eulerCharBelow_trivial_eq_add_of_isModification K hdim
    (X.singularLocus K).blowupToBase
  -- the global functions on `X` are the constants, as `X` is geometrically reduced and
  -- geometrically connected
  have : GeometricallyReduced (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  rw [X.eulerCharBelow_blowup p, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected K).2]
    at hχ
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at hχ
  zify
  linarith

/-- **The genus formula.** For a prestable curve `X` over an algebraically closed field `K`, the
arithmetic genus `pₐ(X) = dim_K H¹(X, 𝒪_X)` is the arithmetic genus `Σ_v g_v + b₁` of its dual
graph, where `g_v` is the genus of the component of the normalization at the vertex `v` and `b₁`
is the first Betti number of the graph. -/
theorem genus_eq_arithmeticGenus_dualGraph [IsAlgClosed K] :
    X.genus K = (X.dualGraph p).arithmeticGenus := by
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  -- the `δ`-invariant is the number of nodes, which are the edges of the dual graph
  have hE : Nat.card ↥(((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) =
      Fintype.card (X.dualGraph p).Edge :=
    (Nat.card_congr (X.dualGraphEdgeEquiv p)).symm.trans Nat.card_eq_fintype_card
  have hδ := (X.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard hnodal).trans
    hE
  have h := X.genus_add_card_vertex_dualGraph p
  rw [hδ] at h
  have hb := (X.dualGraph p).firstBetti_add_card_vertex
  rw [DualGraph.arithmeticGenus_def]
  omega

end AlgebraicGeometry.Scheme
