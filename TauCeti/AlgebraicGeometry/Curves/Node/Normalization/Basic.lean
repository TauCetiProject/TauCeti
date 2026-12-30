/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Modification
public import TauCeti.AlgebraicGeometry.Curves.Node.Blowup
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Blowup
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Smooth
import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.ClosedSubscheme
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Separating the branches of a nodal curve

For a nodal curve over a field, blowing up the singular subscheme is finite, surjective, and has
regular source. No properness, connectedness, or perfection of the field is assumed. Over the
smooth locus the blowup is an isomorphism. Over the singular subscheme its exceptional divisor
is the branch scheme, which is étale over the field. Smoothness over the field lifts from this
effective Cartier divisor and its complement to the ambient blowup, which is therefore regular.
Thus a single finite modification resolves all the nodes.

Over a separably closed field the blowup separates the branches point by point: exactly one
point lies over each smooth point
(`AlgebraicGeometry.Scheme.natCard_preimage_blowupToBase_singularLocus_eq_one_of_mem_smoothLocus`),
and exactly two lie over each node, one on each branch. Over a node, these are the points of the
branch scheme, which is finite étale of rank two over the singular subscheme. These counts are the
incidence data of the dual graph of the curve.

## Main results

* `AlgebraicGeometry.Scheme.isFinite_blowupToBase_singularLocus`,
  `AlgebraicGeometry.Scheme.surjective_blowupToBase_singularLocus` and
  `AlgebraicGeometry.Scheme.isRegular_blowup_singularLocus`: blowing up the singular subscheme is
  a finite surjective morphism from a regular scheme; for a prestable curve, regularity is the
  instance `AlgebraicGeometry.Scheme.isRegular_blowup_singularLocus_of_prestableFamily`.
* `AlgebraicGeometry.Scheme.isModification_blowupToBase_singularLocus`: it is a modification,
  since the smooth locus over which it is an isomorphism is dense.
* `AlgebraicGeometry.Scheme.isProper_blowup_singularLocus`: the blowup of a proper nodal curve,
  a scheme over the field through the blowup morphism
  (`AlgebraicGeometry.Scheme.singularLocusBlowupOver`), is proper over the field.
* `AlgebraicGeometry.Scheme.smoothOfRelativeDimension_blowupToBase_singularLocus_comp`: the blowup
  of a nodal curve, proper or not, is smooth of relative dimension one over the field, perfect or
  not.
* `AlgebraicGeometry.Scheme.unramified_blowupToBase_singularLocus`: it is unramified, since its
  base change to the singular subscheme is the étale branch scheme.
* `AlgebraicGeometry.Scheme.epi_cotangentMap_blowupToBase_singularLocus`: for a nodal curve `X`
  over `K` and its blowup `ν : X^ν ⟶ X`, the cotangent map `ν^* Ω_{X/K} ⟶ Ω_{X^ν/K}` is an
  epimorphism.
* `AlgebraicGeometry.Scheme.natCard_preimage_blowupToBase_singularLocus_eq_two_of_mem_support`:
  over a separably closed field, two points of the blowup lie over each node.
* `AlgebraicGeometry.Scheme.normalizationIsoBlowupSingularLocus` identifies the normalization
  in the smooth locus with the blowup over the curve, even for a reducible curve. It sends
  the smooth locus to its canonical lift through the blowup morphism.

## References

* The Stacks Project, Section 53.19, Nodal curves, Tag 0C46.
* The Stacks Project, Lemma 31.32.4, Tag 02OG (the exceptional divisor of a blowup).
* The Stacks Project, Lemma 10.106.7, Tag 00NU (lifting regularity from a Cartier divisor,
  used over an algebraic closure of the field for the smoothness of the blowup).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.5 (the normalization of a curve
  at an ordinary double point: two geometric points lie over it and the normalization is
  unramified there).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- The blowup of a nodal curve at its singular subscheme is finite, including when the curve
is not proper. Its fibres are singletons over smooth points and finite over nodes. -/
theorem isFinite_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    IsFinite (X.singularLocus K).blowupToBase := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let f := (X.singularLocus K).blowupToBase
  have : IsProper f := inferInstance
  have : IsFinite (X.branchSchemeToSingularLocus K) :=
    X.isFinite_branchSchemeToSingularLocus hnodal
  have : IsIso (f ∣_ (X ↘ Spec (.of K)).smoothLocus) :=
    X.isIso_blowupToBase_singularLocus_restrict_smoothLocus
  have : LocallyQuasiFinite f := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro x
    by_cases hx : x ∈ (X.singularLocus K).support
    · -- Over a node the fibre is the fibre of the finite branch scheme.
      obtain ⟨s, rfl⟩ := (IdealSheafData.range_subschemeι _).ge hx
      have h := image_preimage_eq_of_isPullback (X.isPullback_branchScheme K) {s}
      rw [Set.image_singleton] at h
      rw [← h]
      exact ((X.branchSchemeToSingularLocus K).finite_preimage_singleton s).image _
    · -- Over a smooth point use the finite fibre of the restriction isomorphism.
      have hxU : x ∈ (X ↘ Spec (.of K)).smoothLocus := by
        simpa only [mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hx
      have h := image_preimage_eq_of_isPullback
        (isPullback_morphismRestrict f (X ↘ Spec (.of K)).smoothLocus) {⟨x, hxU⟩}
      rw [Set.image_singleton (f := (X ↘ Spec (.of K)).smoothLocus.ι)
        (a := (⟨x, hxU⟩ : (X ↘ Spec (.of K)).smoothLocus.toScheme)),
      Scheme.Opens.ι_apply] at h
      rw [← h]
      exact ((f ∣_ (X ↘ Spec (.of K)).smoothLocus).finite_preimage_singleton
        ⟨x, hxU⟩).image _
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- The blowup separating the branches of a nodal curve is surjective. In particular it does
not discard any component, even when the curve is disconnected or has self-nodes. -/
theorem surjective_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    Surjective (X.singularLocus K).blowupToBase := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have : IsFinite (X.branchSchemeToSingularLocus K) :=
    X.isFinite_branchSchemeToSingularLocus hnodal
  have : Etale (X.branchSchemeToSingularLocus K) :=
    X.etale_branchSchemeToSingularLocus hnodal
  have hbr : Surjective (X.branchSchemeToSingularLocus K) :=
    (X.branchSchemeToSingularLocus K).one_le_finrank_iff_surjective.mp fun s ↦ by
      rw [X.finrank_branchSchemeToSingularLocus hnodal s]
      simp
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ (X.singularLocus K).support
  · obtain ⟨s, rfl⟩ := (IdealSheafData.range_subschemeι _).ge hx
    obtain ⟨b, hb⟩ := (X.branchSchemeToSingularLocus K).surjective s
    refine ⟨X.branchSchemeToBlowup K b, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← X.branchSchemeToSingularLocus_subschemeι K,
      Scheme.Hom.comp_apply, hb]
  · have hxU : x ∈ (X ↘ Spec (.of K)).smoothLocus := by
      simpa only [mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hx
    let f := (X.singularLocus K).blowupToBase
    have := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := K)
    have h := image_preimage_eq_of_isPullback
      (isPullback_morphismRestrict f (X ↘ Spec (.of K)).smoothLocus) {⟨x, hxU⟩}
    rw [Set.image_singleton (f := (X ↘ Spec (.of K)).smoothLocus.ι)
        (a := (⟨x, hxU⟩ : (X ↘ Spec (.of K)).smoothLocus.toScheme)),
      Scheme.Opens.ι_apply] at h
    have hne := (Set.preimage_singleton_nonempty.mpr
      ((f ∣_ (X ↘ Spec (.of K)).smoothLocus).surjective ⟨x, hxU⟩)).image
        (f ⁻¹ᵁ (X ↘ Spec (.of K)).smoothLocus).ι
    rw [h] at hne
    exact Set.preimage_singleton_nonempty.mp hne

/-- The singular subscheme of a nodal curve has empty interior: the smooth locus is dense, as a
nodal curve is geometrically reduced. -/
theorem interior_support_singularLocus_eq_empty
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    interior ((X.singularLocus K).support : Set X) = ∅ := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := hnodal.geometricallyReduced
  convert (X ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced.interior_compl using 2
  ext x
  exact X.mem_support_singularLocus_iff_notMem_smoothLocus x

/-- The blowup separating the branches of a nodal curve is a modification: it is an isomorphism
over the dense smooth locus, whose preimage is dense. -/
theorem isModification_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    IsModification (X.singularLocus K).blowupToBase := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact IdealSheafData.isModification_blowupToBase
    (fun U ↦ have := IsLocallyNoetherian.component_noetherian U; IsNoetherian.noetherian _)
    (X.interior_support_singularLocus_eq_empty hnodal)

/-- **The blowup separating the branches of a nodal curve is unramified**, over any field: it is
an isomorphism over the complement of the nodes, and its base change to the singular subscheme
is the branch scheme, which is étale over the singular subscheme. -/
theorem unramified_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    Unramified (X.singularLocus K).blowupToBase := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  have : Etale (X.branchSchemeToSingularLocus K) := X.etale_branchSchemeToSingularLocus hnodal
  refine { toLocallyOfFiniteType := inferInstance, toFormallyUnramified :=
    FormallyUnramified.of_subschemeι_of_support_compl _ (X.singularLocus K) ?_ inferInstance }
  -- The base change of the blowup to the singular subscheme is the branch scheme.
  rw [← (X.isPullback_branchScheme K).flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)]
  infer_instance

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

/-- **The differentials of the blowup separating the branches come from the curve.** For a nodal
curve `X` over a field `K` and the blowup `ν : X^ν ⟶ X` along its singular subscheme, a scheme
over `K` through `ν`, the cotangent map `ν^* Ω_{X/K} ⟶ Ω_{X^ν/K}` is an epimorphism. -/
theorem epi_cotangentMap_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))
    [(X.singularLocus K).blowup.Over (Spec (.of K))]
    [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))] :
    Epi (cotangentMap K (X.singularLocus K).blowupToBase) :=
  have := (X.unramified_blowupToBase_singularLocus hnodal).toFormallyUnramified
  epi_cotangentMap_of_formallyUnramified K _

end Blowup

/-- **The blowup of a nodal curve along its singular subscheme is smooth over the field.** For a
nodal curve `X` over a field `K`, perfect or not, the blowup of `X` along its singular subscheme is
smooth of relative dimension one over `K`: it is so over the smooth locus of `X`, and the inverse
image of the singular subscheme is an effective Cartier divisor which is étale over `K`. -/
theorem smoothOfRelativeDimension_blowupToBase_singularLocus_comp
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    SmoothOfRelativeDimension 1 ((X.singularLocus K).blowupToBase ≫ X ↘ Spec (.of K)) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let I := X.singularLocus K
  let f := I.blowupToBase
  have := X.etale_comap_blowupToBase_singularLocus_subschemeι_comp hnodal
  have : IsIso (f ∣_ (X ↘ Spec (.of K)).smoothLocus) :=
    X.isIso_blowupToBase_singularLocus_restrict_smoothLocus
  have hU : I.support.compl = (X ↘ Spec (.of K)).smoothLocus :=
    TopologicalSpace.Opens.ext (by
      rw [TopologicalSpace.Closeds.coe_compl, X.support_singularLocus_eq_compl_smoothLocus,
        compl_compl])
  have : SmoothOfRelativeDimension (0 + 1)
      (Scheme.Opens.ι (I.comap f).support.compl ≫ f ≫ X ↘ Spec (.of K)) := by
    rw [I.compl_support_comap f, hU, ← morphismRestrict_ι_assoc]
    infer_instance
  exact I.isEffectiveCartier_comap_blowupToBase.smoothOfRelativeDimension_succ (n := 0)
    (f ≫ X ↘ Spec (.of K))

/-- Blowing up the singular subscheme resolves a nodal curve over any field: every local ring
of the blowup is regular. -/
theorem isRegular_blowup_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    IsRegular (X.singularLocus K).blowup := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := X.smoothOfRelativeDimension_blowupToBase_singularLocus_comp hnodal
  have := SmoothOfRelativeDimension.smooth 1
    ((X.singularLocus K).blowupToBase ≫ X ↘ Spec (.of K))
  exact IsRegular.of_smooth ((X.singularLocus K).blowupToBase ≫ X ↘ Spec (.of K))

/-- The blowup of a prestable curve along its singular subscheme is regular. -/
instance isRegular_blowup_singularLocus_of_prestableFamily
    [PrestableFamily (X ↘ Spec (.of K))] : IsRegular (X.singularLocus K).blowup :=
  X.isRegular_blowup_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne

/-- The blowup of a prestable curve along its singular subscheme, a scheme over the field through
the blowup morphism, is smooth of relative dimension one over the field. -/
instance smoothOfRelativeDimension_blowup_singularLocus_of_prestableFamily
    [PrestableFamily (X ↘ Spec (.of K))] [(X.singularLocus K).blowup.Over (Spec (.of K))]
    [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))] :
    SmoothOfRelativeDimension 1 ((X.singularLocus K).blowup ↘ Spec (.of K)) := by
  rw [← comp_over (X.singularLocus K).blowupToBase (Spec (.of K))]
  exact X.smoothOfRelativeDimension_blowupToBase_singularLocus_comp
    PrestableFamily.atWorstNodalOfRelativeDimensionOne

/-- For a prestable curve `X` over a field `K` and the blowup `ν : X^ν ⟶ X` along its singular
subscheme, a scheme over `K` through `ν`, the cotangent map `ν^* Ω_{X/K} ⟶ Ω_{X^ν/K}` is an
epimorphism. -/
instance epi_cotangentMap_blowupToBase_singularLocus_of_prestableFamily
    [PrestableFamily (X ↘ Spec (.of K))] [(X.singularLocus K).blowup.Over (Spec (.of K))]
    [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))] :
    Epi (cotangentMap K (X.singularLocus K).blowupToBase) :=
  X.epi_cotangentMap_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne

/-- **Two points of the blowup lie over each node.** Over a separably closed field, the
points of the blowup of a nodal curve along its singular subscheme lying over a node are the two
points of the branch scheme over it, one on each branch. -/
theorem natCard_preimage_blowupToBase_singularLocus_eq_two_of_mem_support [IsSepClosed K]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) {x : X}
    (hx : (letI := hnodal.syntomic; x ∈ (X.singularLocus K).support)) :
    letI := hnodal.syntomic
    Nat.card ((X.singularLocus K).blowupToBase ⁻¹' {x}) = 2 := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  have := X.isFinite_branchSchemeToSingularLocus hnodal
  have := X.etale_branchSchemeToSingularLocus hnodal
  have := X.etale_singularLocus_subschemeι_comp hnodal
  let I := X.singularLocus K
  have : IsClosedImmersion (X.branchSchemeToBlowup K) :=
    MorphismProperty.of_isPullback (X.isPullback_branchScheme K) inferInstance
  obtain ⟨z, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [IdealSheafData.range_subschemeι]
  have : IsSepClosed (I.subscheme.residueField z) :=
    (I.subschemeι ≫ X ↘ Spec (.of K)).isSepClosed_residueField_of_formallyUnramified z
  rw [← X.finrank_branchSchemeToSingularLocus hnodal z,
    ← Scheme.Hom.natCard_preimage_singleton_eq_finrank]
  -- the branch scheme is the inverse image of the singular subscheme in the blowup
  exact (Scheme.natCard_preimage_fst_singleton_of_isPullback (X.isPullback_branchScheme K)
    (X.branchSchemeToBlowup K).isClosedEmbedding.injective z).symm

variable (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)))

/-- The normalization of a nodal curve in its smooth locus is the blowup at the nodes. -/
def normalizationIsoBlowupSingularLocus :
    letI := hnodal.syntomic
    letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    (X ↘ Spec (.of K)).smoothLocus.ι.normalization ≅ (X.singularLocus K).blowup :=
  letI := hnodal.syntomic
  letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  let U := (X ↘ Spec (.of K)).smoothLocus
  let f := (X.singularLocus K).blowupToBase
  haveI := X.isFinite_blowupToBase_singularLocus hnodal
  haveI := X.isRegular_blowup_singularLocus hnodal
  haveI := X.isModification_blowupToBase_singularLocus hnodal
  haveI := hnodal.geometricallyReduced
  haveI := Opens.isDominant_ι (X ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced
  have hU : Set.range U.ι ⊆ f.isoLocus := X.range_smoothLocus_ι_subset_isoLocus_blowupToBase
  let j := f.liftOfRangeSubsetIsoLocus U.ι hU
  have hj : U.ι = j ≫ f := (f.liftOfRangeSubsetIsoLocus_comp U.ι hU).symm
  haveI := j.isIso_normalizationDesc_of_isOpenImmersion
    (fun t _ ↦ isNormalScheme_iff_forall_stalk.mp inferInstance t) f U.ι hj
  asIso (U.ι.normalizationDesc j f hj)

/-- The normalization comparison lies over the curve. -/
@[reassoc (attr := simp), simp]
theorem normalizationIsoBlowupSingularLocus_hom_blowupToBase :
    letI := hnodal.syntomic
    letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    (X.normalizationIsoBlowupSingularLocus hnodal).hom ≫ (X.singularLocus K).blowupToBase =
      (X ↘ Spec (.of K)).smoothLocus.ι.fromNormalization := by
  simp only [normalizationIsoBlowupSingularLocus, asIso_hom, Hom.normalizationDesc_comp]

/-- The inverse comparison lies over the curve. -/
@[reassoc (attr := simp), simp]
theorem normalizationIsoBlowupSingularLocus_inv_fromNormalization :
    letI := hnodal.syntomic
    letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    (X.normalizationIsoBlowupSingularLocus hnodal).inv ≫
      (X ↘ Spec (.of K)).smoothLocus.ι.fromNormalization = (X.singularLocus K).blowupToBase :=
  (Iso.inv_comp_eq _).mpr (X.normalizationIsoBlowupSingularLocus_hom_blowupToBase hnodal).symm

/-- On the smooth locus the comparison is the unique lift of the inclusion to the blowup. -/
@[reassoc (attr := simp), simp]
theorem toNormalization_normalizationIsoBlowupSingularLocus_hom :
    letI := hnodal.syntomic
    letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    let U := (X ↘ Spec (.of K)).smoothLocus
    let f := (X.singularLocus K).blowupToBase
    U.ι.toNormalization ≫ (X.normalizationIsoBlowupSingularLocus hnodal).hom =
      f.liftOfRangeSubsetIsoLocus U.ι X.range_smoothLocus_ι_subset_isoLocus_blowupToBase := by
  simp only [normalizationIsoBlowupSingularLocus, asIso_hom, Hom.toNormalization_normalizationDesc]

/-- The inverse comparison takes the canonical lift of the smooth locus to its map to the
normalization. -/
@[reassoc (attr := simp), simp]
theorem liftOfRangeSubsetIsoLocus_normalizationIsoBlowupSingularLocus_inv :
    letI := hnodal.syntomic
    letI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    let U := (X ↘ Spec (.of K)).smoothLocus
    let f := (X.singularLocus K).blowupToBase
    f.liftOfRangeSubsetIsoLocus U.ι X.range_smoothLocus_ι_subset_isoLocus_blowupToBase ≫
      (X.normalizationIsoBlowupSingularLocus hnodal).inv = U.ι.toNormalization :=
  (Iso.comp_inv_eq _).mpr (X.toNormalization_normalizationIsoBlowupSingularLocus_hom hnodal).symm

end AlgebraicGeometry.Scheme
