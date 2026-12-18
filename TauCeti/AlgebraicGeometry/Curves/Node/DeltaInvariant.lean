/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Blowup
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

/-!
# The `δ`-invariant of a nodal curve

Let `X` be a proper nodal curve over a field `K`, with singular subscheme `Σ`, and let
`ν : X^ν ⟶ X` be the blowup of `Σ`, the finite modification separating the branches at every
node. The **`δ`-invariant** of `X` is `δ = dim_K Γ(X, Q)` for the cokernel `Q` of
`𝒪_X ⟶ ν_* 𝒪_{X^ν}`; it is the correction term `χ(𝒪_{X^ν}) = χ(𝒪_X) + δ` comparing the Euler
characteristics of `X` and of `X^ν`
(`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_trivial_eq_add_of_isModification`), used in the
genus formula `AlgebraicGeometry.Scheme.genus_add_card_vertex_dualGraph`.

This file proves that `δ` is the degree `dim_K Γ(Σ, 𝒪_Σ)` of the singular subscheme
(`AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus`): every
node contributes the degree of its residue field. The conductor of `ν` is the ideal of `Σ`
(`AlgebraicGeometry.Scheme.conductor_blowupToBase_singularLocus`), and its inverse image cuts
out the branch scheme of `X`, which is finite étale of rank two over `Σ`
(`AlgebraicGeometry.Scheme.finrank_branchSchemeToSingularLocus`). The conductor count
`δ + dim_K Γ(Σ, 𝒪_Σ) = dim_K Γ(branches)`
(`AlgebraicGeometry.Scheme.Hom.finrank_globalSections_cokernel_add_finrank_conductor`) then reads
`δ + deg Σ = 2 deg Σ`. Over a separably closed field every node is a rational point, and `δ` is
the number of nodes
(`AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard`).

The file also packages the setup shared with the genus formula: a nodal curve over a field has
dimension at most one (`AlgebraicGeometry.Scheme.topologicalKrullDim_le_one_of_atWorstNodal`), and
the blowup `X^ν`, made a scheme over `K` through `ν`
(`AlgebraicGeometry.Scheme.singularLocusBlowupOver`), is proper over `K` when `X` is
(`AlgebraicGeometry.Scheme.isProper_blowup_singularLocus`).

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, GTM 117, Chapter IV, §1.
* [The Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46): nodal
  curves.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- A nodal curve over a field has Krull dimension at most one. -/
theorem topologicalKrullDim_le_one_of_atWorstNodal
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    topologicalKrullDim X ≤ 1 := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  exact_mod_cast (relativeDimensionLE_iff_of_field (d := 1) (X ↘ Spec (.of K))).mp inferInstance

section Blowup

variable [Flat (X ↘ Spec (.of K))] [LocallyOfFinitePresentation (X ↘ Spec (.of K))]
  [PureRelativeDimension 1 (X ↘ Spec (.of K))]

variable (K) in
/-- The blowup `X^ν` of a curve `X` along its singular subscheme, as a scheme over `K` through the
blowup morphism `X^ν ⟶ X`. -/
abbrev singularLocusBlowupOver : (X.singularLocus K).blowup.Over (Spec (.of K)) :=
  ⟨(X.singularLocus K).blowupToBase ≫ X ↘ Spec (.of K)⟩

/-- With the structure `AlgebraicGeometry.Scheme.singularLocusBlowupOver` of a scheme over `K`
on the blowup, the blowup morphism is a morphism over `K`. -/
theorem isOver_blowupToBase_singularLocus :
    letI := X.singularLocusBlowupOver K
    (X.singularLocus K).blowupToBase.IsOver (Spec (.of K)) :=
  letI := X.singularLocusBlowupOver K
  ⟨rfl⟩

/-- The blowup of a proper nodal curve along its singular subscheme is proper over `K`, being
finite over `X`. -/
theorem isProper_blowup_singularLocus [IsProper (X ↘ Spec (.of K))]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    [(X.singularLocus K).blowup.Over (Spec (.of K))]
    [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))] :
    IsProper ((X.singularLocus K).blowup ↘ Spec (.of K)) := by
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  rw [← comp_over (X.singularLocus K).blowupToBase (Spec (.of K))]
  infer_instance

end Blowup

variable [IsProper (X ↘ Spec (.of K))]

/-- The singular subscheme of a proper nodal curve is finite étale over `K`. -/
private theorem isFinite_and_etale_singularLocus_subschemeι_comp
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    IsFinite ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)) ∧
      Etale ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)) :=
  ⟨X.isFinite_singularLocus_subschemeι_comp hnodal, X.etale_singularLocus_subschemeι_comp hnodal⟩

/-- **The `δ`-invariant of a proper nodal curve is the degree of its singular subscheme.** Let `X`
be a proper nodal curve over a field `K`, with singular subscheme `Σ`, and let `Q` be the
cokernel of `𝒪_X ⟶ ν_* 𝒪` for the blowup `ν` of `Σ`. Then `dim_K Γ(X, Q) = dim_K Γ(Σ, 𝒪_Σ)`,
the dimension of `Γ(Σ, 𝒪_Σ)` written as the rank of `Σ` over `Spec K` at its point `s`. -/
theorem finrank_globalSections_cokernel_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (s : Spec (.of K)) :
    letI := hnodal.syntomic
    Module.finrank K Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
        (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules), ⊤) =
      ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)).finrank s := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  let := X.singularLocusBlowupOver K
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  have : IsModification (X.singularLocus K).blowupToBase :=
    X.isModification_blowupToBase_singularLocus hnodal
  have : IsReduced X := hnodal.isReduced
  have : IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase := .of_isDominant _
  have := X.isOver_blowupToBase_singularLocus (K := K)
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have := X.isProper_blowup_singularLocus hnodal
  have h := (X.singularLocus K).blowupToBase.finrank_globalSections_cokernel_add_finrank_conductor
    K (X.topologicalKrullDim_le_one_of_atWorstNodal hnodal) s
  rw [X.conductor_blowupToBase_singularLocus hnodal] at h
  -- The inverse image of `Σ` in the blowup is the branch scheme, of rank two over `Σ`.
  have : IsFinite (X.branchSchemeToSingularLocus K) := X.isFinite_branchSchemeToSingularLocus hnodal
  have : Etale (X.branchSchemeToSingularLocus K) := X.etale_branchSchemeToSingularLocus hnodal
  obtain ⟨_, _⟩ := X.isFinite_and_etale_singularLocus_subschemeι_comp hnodal
  have hcomp : ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).subschemeι ≫
        (X.singularLocus K).blowup ↘ Spec (.of K) =
      ((X.singularLocus K).comapIso (X.singularLocus K).blowupToBase ≪≫
          pullbackSymmetry _ _ ≪≫ (X.isPullback_branchScheme K).isoPullback.symm).hom ≫
        X.branchSchemeToSingularLocus K ≫ (X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K) := by
    rw [← comp_over (X.singularLocus K).blowupToBase (Spec (.of K))]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst_assoc,
      pullbackSymmetry_hom_comp_fst_assoc, IdealSheafData.comapIso_hom_snd_assoc,
      IdealSheafData.subschemeMap_subschemeι_assoc]
  rw [hcomp, Scheme.Hom.finrank_comp_left_of_isIso _
      (X.branchSchemeToSingularLocus K ≫ (X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)),
    Scheme.Hom.finrank_comp (X.branchSchemeToSingularLocus K) _
      (X.finrank_branchSchemeToSingularLocus hnodal)] at h
  omega

/-- **Over a separably closed field, the `δ`-invariant counts the nodes.** For a proper nodal
curve `X` over a separably closed field `K`, with `Q` as in
`AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus`,
`dim_K Γ(X, Q)` is the number of points of `X` outside its smooth locus: each node contributes
one. -/
theorem finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard [IsSepClosed K]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    Module.finrank K Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
        (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules), ⊤) =
      Nat.card ↥(((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, _⟩ := X.isFinite_and_etale_singularLocus_subschemeι_comp hnodal
  -- the points of the singular subscheme are the nodes of `X`
  rw [X.finrank_globalSections_cokernel_blowupToBase_singularLocus hnodal s,
    ← Scheme.Hom.natCard_source_eq_finrank_of_etale
      ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)) s,
    ← Nat.card_range_of_injective (X.singularLocus K).subschemeι.isClosedEmbedding.injective,
    IdealSheafData.range_subschemeι, X.support_singularLocus_eq_compl_smoothLocus]

end AlgebraicGeometry.Scheme
