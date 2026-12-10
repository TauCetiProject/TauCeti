/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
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

* `AlgebraicGeometry.Scheme.finiteDimensional_cohomology_trivial_of_prestableFamily`: the
  cohomology `Hⁿ(X, 𝒪_X)` of a prestable curve over any field is finite-dimensional, so that the
  genus `X.genus K = dim_K H¹(X, 𝒪_X)` of a possibly reducible prestable curve is defined. The
  blowup `X^ν` is a finite disjoint union of proper integral curves, whose cohomology is
  finite-dimensional, and finiteness descends along the finite modification `ν`.
* `AlgebraicGeometry.Scheme.genus_add_card_vertex_dualGraph`: over an algebraically closed
  field, the **genus formula with `δ`-invariant**

  `pₐ(X) + #V = Σ_v g_v + 1 + δ`,

  where `V` is the set of vertices of the dual graph and `g_v` the genus of the component of
  `X^ν` at `v`. The global functions on `X` and on each component of `X^ν` are the constants, so
  `χ(𝒪_X) = 1 - pₐ(X)` and `χ(𝒪_{X^ν}) = Σ_v (1 - g_v)`, and the structure sheaf sequence gives
  `χ(𝒪_{X^ν}) = χ(𝒪_X) + δ`.

Each node contributes one to `δ`, so that `δ` is the number of edges of the dual graph and the
formula becomes `pₐ(X) = Σ_v g_v + b₁`, the arithmetic genus
`TauCeti.DualGraph.arithmeticGenus` of the dual graph; that count is not proved here.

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

variable (K) in
/-- The hypotheses of the comparison of cohomology along the blowup: it is a finite
scheme-theoretically dominant modification over `K` of a Noetherian curve. -/
private theorem blowupToBase_hypotheses :
    let := X.blowupOver K
    IsFinite (X.singularLocus K).blowupToBase ∧
      IsModification (X.singularLocus K).blowupToBase ∧
      IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase ∧
      (X.singularLocus K).blowupToBase.IsOver (Spec (.of K)) ∧
      IsNoetherian X ∧ topologicalKrullDim X ≤ 1 := by
  intro
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsReduced X := hnodal.isReduced
  have : Surjective (X.singularLocus K).blowupToBase :=
    X.surjective_blowupToBase_singularLocus hnodal
  exact ⟨X.isFinite_blowupToBase_singularLocus hnodal,
    X.isModification_blowupToBase_singularLocus hnodal, .of_isDominant _, ⟨rfl⟩,
    isNoetherian_of_finiteType (X ↘ Spec (.of K)),
    ((familyOfCurves_iff_of_field (X ↘ Spec (.of K))).mp inferInstance).2⟩

/-- The structure sheaf of the blowup restricts to the structure sheaf of each component. -/
private def restrictTrivialBlowupComponentIso
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    (Modules.restrictFunctor (X.blowupComponent v).ι).obj
        (InvertibleSheaf.trivial (X.singularLocus K).blowup).obj ≅
      (InvertibleSheaf.trivial (X.blowupComponent v).toScheme).obj :=
  (Modules.restrictFunctorIsoPullback (X.blowupComponent v).ι).app _ ≪≫
    (Modules.pullback (X.blowupComponent v).ι).mapIso (InvertibleSheaf.trivialObjIsoUnit _) ≪≫
    Modules.pullbackObjUnitIso (X.blowupComponent v).ι ≪≫
    (InvertibleSheaf.trivialObjIsoUnit _).symm

/-- The cohomology of the structure sheaf of the blowup is finite-dimensional: it is the product
of the cohomologies of its finitely many components. -/
private theorem finiteDimensional_cohomology_blowup (n : ℕ) :
    let := X.blowupOver K
    FiniteDimensional K
      (Cohomology (InvertibleSheaf.trivial (X.singularLocus K).blowup).obj n) := by
  intro
  have := (X.finite_irreducibleComponents_blowup_singularLocus (K := K)).to_subtype
  have := Fintype.ofFinite (irreducibleComponents (X.singularLocus K).blowup)
  -- the cohomology of the blowup is the product of the cohomologies of its components
  refine @Module.Finite.equiv _ _ _ _ _ _ _ _ ?_ (cohomologyClopenCoverLinearEquiv _ K
    (X.iSup_blowupComponent K) (X.pairwise_disjoint_blowupComponent K) _ n).symm
  exact Module.Finite.pi (h := fun v ↦ Module.Finite.equiv
    (Modules.cohomologyBaseLinearEquivOfIso K (X.restrictTrivialBlowupComponentIso v) n).symm)

/-- **The cohomology of the structure sheaf of a prestable curve is finite-dimensional**, over any
field and whether or not the curve is irreducible, so that its arithmetic genus
`X.genus K = dim_K H¹(X, 𝒪_X)` is defined. -/
instance finiteDimensional_cohomology_trivial_of_prestableFamily (n : ℕ) :
    FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj n) := by
  let := X.blowupOver K
  obtain ⟨_, _, _, _, _, hdim⟩ := X.blowupToBase_hypotheses K
  have : FiniteDimensional K
      (Cohomology (InvertibleSheaf.trivial (X.singularLocus K).blowup).obj n) :=
    X.finiteDimensional_cohomology_blowup n
  exact Modules.finiteDimensional_cohomology_trivial_of_isModification K hdim
    (X.singularLocus K).blowupToBase n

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
    rw [e.iSup_comp (g := X.blowupComponent), X.iSup_blowupComponent K]
  have hdisj : Pairwise (Function.onFun Disjoint fun v ↦ X.blowupComponent (e v)) :=
    fun v w hvw ↦ X.pairwise_disjoint_blowupComponent K (e.injective.ne hvw)
  rw [eulerCharBelow_eq_sum_clopenCover _ K hcover hdisj _ 2 fun i _ v ↦ Module.Finite.equiv
    (Modules.cohomologyBaseLinearEquivOfIso K (X.restrictTrivialBlowupComponentIso (e v)) i).symm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine (Modules.eulerCharBelow_congr K (X.restrictTrivialBlowupComponentIso (e v)) 2).trans ?_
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
  obtain ⟨_, _, _, _, _, hdim⟩ := X.blowupToBase_hypotheses K
  have (n : ℕ) : FiniteDimensional K
      (Cohomology (InvertibleSheaf.trivial (X.singularLocus K).blowup).obj n) :=
    X.finiteDimensional_cohomology_blowup n
  have : Nonempty X := (X ↘ Spec (.of K)).surjective.nonempty
  have hχ := Modules.eulerCharBelow_trivial_eq_add_of_isModification K hdim
    (X.singularLocus K).blowupToBase
  -- the global functions on `X` are the constants, as `X` is geometrically reduced and
  -- geometrically connected
  have : GeometricallyReduced (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  rw [X.eulerCharBelow_blowup p, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected K).2,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hχ
  zify
  linarith

end AlgebraicGeometry.Scheme
