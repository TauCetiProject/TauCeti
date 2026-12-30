/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Pushforward
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Triviality

/-!
# Vector bundles on a nodal curve and on its normalization

Let `X` be a nodal curve over a field `K`, with singular subscheme `Σ`, and let `ν : X^ν ⟶ X` be
the blowup of `Σ`: a finite modification with regular source, the normalization of `X`. The
conductor of `ν` is the ideal `I_Σ` of the nodes
(`AlgebraicGeometry.Scheme.conductor_blowupToBase_singularLocus`). Write `J` for its inverse image
on `X^ν`, the ideal of the branch scheme `ν⁻¹(Σ)` (`AlgebraicGeometry.Scheme.branchScheme`). The
branch scheme is finite étale of rank two over `Σ`
(`AlgebraicGeometry.Scheme.finrank_branchSchemeToSingularLocus`): a node has two geometric
branches, but over a field that is not algebraically closed it can have a single point of `X^ν`
above it, whose residue field is then a quadratic extension of that of the node. The conductor is
an ideal of `𝒪_X` and of `ν_* 𝒪_{X^ν}` at once, so that `I_Σ = ν_* J`, and for a finite locally
free sheaf `E` on `X` the projection formula for the affine morphism `ν` gives
`E ⊗ I_Σ = ν_* (ν^* E ⊗ J)`. Hence

  `H^q(X, E ⊗ I_Σ) ≅ H^q(X^ν, ν^* E ⊗ J)`,

which moves questions on the singular curve `X` to the regular curve `X^ν`. For a line bundle `L`
on `X` the sheaf `ν^* L ⊗ J` is again a line bundle. On a component `C` of `X^ν` that is proper
over `K`, its degree is `deg (ν^* L)|_C - ∑ [κ(p) : K]`, the sum over the points `p` of the branch
scheme on `C`.

The underlying space of `Σ` is discrete, so every sheaf of modules on `Σ` is flasque and every line
bundle on `Σ` is trivial. The sequence `0 ⟶ E ⊗ I_Σ ⟶ E ⟶ E|_Σ ⟶ 0` then shows that
`H^q(X, E) = 0` if `H^q(X^ν, ν^* E ⊗ J) = 0` and `q ≥ 1`, and, when `E` is a line bundle `L` with
`H¹(X^ν, ν^* L ⊗ J) = 0`, that every section of `L|_Σ` lifts to `X`. A lift of a section vanishing
nowhere on `Σ` vanishes at no node, so no node is a base point of `L`.

## Main results

* `AlgebraicGeometry.Scheme.cohomologyTensorSingularLocusIso`: for a finite locally free sheaf `E`
  on `X`, the isomorphism `H^q(X, E ⊗ I_Σ) ≅ H^q(X^ν, ν^* E ⊗ J)`. In particular one of the two
  groups vanishes exactly when the other does
  (`AlgebraicGeometry.Scheme.subsingleton_cohomology_tensor_singularLocus_iff`).
* `AlgebraicGeometry.Scheme.subsingleton_cohomology_succ_of_blowup_singularLocus`: if
  `H^(n + 1)(X^ν, ν^* E ⊗ J) = 0`, then `H^(n + 1)(X, E) = 0`.
* `AlgebraicGeometry.Scheme.exists_support_singularLocus_subset_nonvanishingLocus`: if
  `H¹(X^ν, ν^* L ⊗ J) = 0` for a line bundle `L`, then the nonvanishing locus of one global section
  of `L` contains every node.
* `Scheme.isGloballyGenerated_of_subsingleton_cohomology_one_blowup_singularLocus`:
  if moreover `H¹(X, L ⊗ 𝔪ₓ) = 0` at every closed point `x` outside `Σ`, `L` is globally generated.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, GTM 117, Chapter IV, §1: the conductor of the
  normalization of a singular curve, an ideal of both structure sheaves.
* [The Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46): nodal
  curves and their normalization.
* [The Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC): the higher direct
  images of a quasi-coherent sheaf under an affine morphism vanish.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- **Twisting by the ideal of the nodes.** Let `X` be a nodal curve over a field `K`, with
singular subscheme `Σ`, let `ν : X^ν ⟶ X` be the blowup of `Σ` and `J` the inverse image on `X^ν`
of the ideal of `Σ`, the ideal of the branch points. For a finite locally free sheaf `E` on `X`
and every `q`, this is the isomorphism `H^q(X, E ⊗ I_Σ) ≅ H^q(X^ν, ν^* E ⊗ J)`. It is
`AlgebraicGeometry.Scheme.Hom.cohomologyTensorConductorIso` for `ν`, transported along the equality
of the conductor of `ν` with the ideal of `Σ`. -/
def cohomologyTensorSingularLocusIso
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    (E : FiniteLocallyFreeSheaf X) (q : ℕ) :
    letI := hnodal.syntomic
    AddCommGrpCat.of (Cohomology (E.obj ⊗ (X.singularLocus K).sheaf) q) ≅
      AddCommGrpCat.of (Cohomology
        (((FiniteLocallyFreeSheaf.pullback (X.singularLocus K).blowupToBase).obj E).obj ⊗
          ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) q) :=
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  have : IsModification (X.singularLocus K).blowupToBase :=
    X.isModification_blowupToBase_singularLocus hnodal
  have : IsReduced X := hnodal.isReduced
  have : IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase := .of_isDominant _
  have h := X.conductor_blowupToBase_singularLocus hnodal
  (cohomologyFunctor X q).mapIso
      (whiskerLeftIso E.obj (eqToIso (congrArg IdealSheafData.sheaf h.symm))) ≪≫
    (X.singularLocus K).blowupToBase.cohomologyTensorConductorIso E q ≪≫
      (cohomologyFunctor _ q).mapIso (whiskerLeftIso _ (eqToIso (congrArg
        (fun I ↦ (I.comap (X.singularLocus K).blowupToBase).sheaf) h)))

/-- The forward map of `cohomologyTensorSingularLocusIso` is that of the comparison
`Scheme.Hom.cohomologyTensorConductorIso` for the conductor of `ν`, transported along the equality
of the conductor with the ideal of `Σ`. -/
theorem cohomologyTensorSingularLocusIso_hom
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    (E : FiniteLocallyFreeSheaf X) (q : ℕ) :
    letI := hnodal.syntomic
    haveI := X.isFinite_blowupToBase_singularLocus hnodal
    haveI := X.isModification_blowupToBase_singularLocus hnodal
    haveI := hnodal.isReduced
    haveI : IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase := .of_isDominant _
    haveI h := X.conductor_blowupToBase_singularLocus hnodal
    (X.cohomologyTensorSingularLocusIso hnodal E q).hom =
      (cohomologyFunctor X q).map
          (E.obj ◁ (eqToIso (congrArg IdealSheafData.sheaf h.symm)).hom) ≫
        ((X.singularLocus K).blowupToBase.cohomologyTensorConductorIso E q).hom ≫
          (cohomologyFunctor _ q).map (_ ◁ (eqToIso (congrArg
            (fun I ↦ (I.comap (X.singularLocus K).blowupToBase).sheaf) h)).hom) :=
  (rfl)

/-- Let `X` be a nodal curve over a field `K`, with singular subscheme `Σ`, let `ν : X^ν ⟶ X` be
the blowup of `Σ` and `J` the inverse image on `X^ν` of the ideal of `Σ`. For every finite locally
free sheaf `E` on `X` and every `q`, the group `H^q(X, E ⊗ I_Σ)` vanishes exactly when
`H^q(X^ν, ν^* E ⊗ J)` does. -/
theorem subsingleton_cohomology_tensor_singularLocus_iff
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    (E : FiniteLocallyFreeSheaf X) (q : ℕ) :
    letI := hnodal.syntomic
    Subsingleton (Cohomology (E.obj ⊗ (X.singularLocus K).sheaf) q) ↔
      Subsingleton (Cohomology
        (((FiniteLocallyFreeSheaf.pullback (X.singularLocus K).blowupToBase).obj E).obj ⊗
          ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) q) :=
  (X.cohomologyTensorSingularLocusIso hnodal E
    q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- **Vanishing of cohomology from the normalization.** Let `X` be a nodal curve over a field,
`ν : X^ν ⟶ X` the blowup of its singular subscheme and `J` the ideal of the branch points on
`X^ν`. If `H^(n + 1)(X^ν, ν^* E ⊗ J) = 0` for a finite locally free sheaf `E` on `X`, then
`H^(n + 1)(X, E) = 0`. -/
theorem subsingleton_cohomology_succ_of_blowup_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    (E : FiniteLocallyFreeSheaf X) {n : ℕ}
    (hvan : letI := hnodal.syntomic
      Subsingleton (Cohomology
        (((FiniteLocallyFreeSheaf.pullback (X.singularLocus K).blowupToBase).obj E).obj ⊗
          ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) (n + 1))) :
    Subsingleton (Cohomology E.obj (n + 1)) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  -- The scheme `Σ` is locally Artinian, so its underlying space is discrete.
  have := X.isLocallyArtinian_singularLocus_subscheme hnodal
  exact (X.singularLocus K).subsingleton_cohomology_succ_of_tensor_sheaf E
    ((X.subsingleton_cohomology_tensor_singularLocus_iff hnodal E (n + 1)).mpr hvan)

/-- **Nodes are not base points.** Let `X` be a nodal curve over a field, `ν : X^ν ⟶ X` the
blowup of its singular subscheme and `J` the ideal of the branch points on `X^ν`. If
`H¹(X^ν, ν^* L ⊗ J) = 0` for a line bundle `L` on `X`, then `L` has a global section whose
nonvanishing locus contains every point of the singular subscheme. -/
theorem exists_support_singularLocus_subset_nonvanishingLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hvan : letI := hnodal.syntomic
      Subsingleton (Cohomology
        (((InvertibleSheaf.pullback (X.singularLocus K).blowupToBase).obj L).obj ⊗
          ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) 1)) :
    letI := hnodal.syntomic
    ∃ s : Γ(L.obj, ⊤), ((X.singularLocus K).support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := X.isLocallyArtinian_singularLocus_subscheme hnodal
  have h₁ := (X.subsingleton_cohomology_tensor_singularLocus_iff hnodal
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) 1).mpr
      (by rwa [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj])
  -- Sections of `L|_Σ` lift to `X`, and `L|_Σ` is trivial, as `Σ` is discrete. The sheaf of modules
  -- underlying `(InvertibleSheaf.toFiniteLocallyFree X).obj L` is `L.obj` by
  -- `ObjectProperty.ιOfLE_obj_obj`, which is `rfl`.
  exact L.exists_support_subset_nonvanishingLocus_of_mk_pullback_eq_one _
    ((X.singularLocus K).surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L) h₁)
    (LineBundleClass.eq_one_of_discreteTopology _)

/-- **Global generation from the normalization.** Let `X` be a nodal curve over a field,
`ν : X^ν ⟶ X` the blowup of its singular subscheme and `J` the ideal of the branch points on
`X^ν`. Let `L` be a line bundle on `X` with `H¹(X^ν, ν^* L ⊗ J) = 0`, and suppose that
`H¹(X, L ⊗ 𝔪ₓ) = 0` for the ideal sheaf `𝔪ₓ` of every closed point `x` outside the singular
subscheme. Then `L` is generated by its global sections. -/
theorem isGloballyGenerated_of_subsingleton_cohomology_one_blowup_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hvan : letI := hnodal.syntomic
      Subsingleton (Cohomology
        (((InvertibleSheaf.pullback (X.singularLocus K).blowupToBase).obj L).obj ⊗
          ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) 1))
    (hsm : letI := hnodal.syntomic
      ∀ x ∉ (X.singularLocus K).support, IsClosed ({x} : Set X) →
        Subsingleton (Cohomology (L.obj ⊗ (X.fromSpecResidueField x).ker.sheaf) 1)) :
    L.IsGloballyGenerated := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of K))
  refine InvertibleSheaf.isGloballyGenerated_iff_forall_isClosed.mpr fun x hx ↦ ?_
  by_cases hxs : x ∈ (X.singularLocus K).support
  · obtain ⟨s, hs⟩ := X.exists_support_singularLocus_subset_nonvanishingLocus hnodal L hvan
    exact ⟨s, hs hxs⟩
  · exact L.exists_mem_nonvanishingLocus_of_subsingleton_cohomology_one_closedPoint hx
      (hsm x hxs hx)

end AlgebraicGeometry.Scheme
