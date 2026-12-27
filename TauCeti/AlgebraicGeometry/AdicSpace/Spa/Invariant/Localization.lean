/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Surjective
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RingTheory.Huber.LocalizationTopology.Invariant

/-!
# Comparing rational localizations with invariants

An equivariant embedding on adic spectra descends to an embedding on invariant spectra.
For a rational localization pulled back from the fixed pair this gives the same rational
subset downstairs. The comparison from the localized fixed pair to the fixed localized
pair thus induces a homeomorphism on spectra and recovers the plus ring by pullback.

## References

* D. Hansen, *Quotients of adic spaces by finite groups*, Theorem 3.1.
* A. Caraiani, D. Gulotta and C. Johansson, *Vanishing theorems for Shimura varieties at
  unipotent level*, Proposition 2.1.3(2), for the perfectoid comparison problem.
-/

public noncomputable section

namespace TauCeti.Huber.invariantPair

open ValuationSpectrum Topology PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  {U : Pair A}

variable (U) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ U.plus)
  (Q : PairOfDefinition (FixedPoints.subring A G))
  (hQ : Q.ringOfDefinition ≤ (invariantPair G U).plus)
  (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hd : Q.HasDenominatorPower T s (Localization.Away s))
  (hd' : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))

private theorem exists_comparison :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    let V : Pair (ratLoc P _ _ hd') := P.rationalLocalizationPair U hP _ _ _ hd'
    let W := Q.rationalLocalizationPair (invariantPair G U) hQ T s _ hd
    ∃ k : W.Hom (invariantPair G V),
      (inclusion G V).comp (k.comp (Q.toCompletionLocHom (invariantPair G U) hQ T s _ hd)) =
        (P.toCompletionLocHom U hP _ _ _ hd').comp (inclusion G U) := by
  let _ := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
  have := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
  intro V W
  have hi (a : FixedPoints.subring A G) : (inclusion G U).toRingHom a = (a : A) := by
    rw [toRingHom_inclusion, Algebra.algebraMap_ofSubring, Subring.coe_subtype]
  have hT : ∀ t ∈ T, (inclusion G U).toRingHom t ∈ T.map (Function.Embedding.subtype _) :=
    fun t ht ↦ Finset.mem_map.mpr ⟨t, ht, (hi t).symm⟩
  let f : W.Hom V := Q.completionLocPairMap (invariantPair G U) hQ T s _ hd P U hP
    (inclusion G U) _ _ _ hd' (hi s) hT
  have hf : f.comp (Q.toCompletionLocHom (invariantPair G U) hQ T s _ hd) =
      (P.toCompletionLocHom U hP _ _ _ hd').comp (inclusion G U) :=
    Q.completionLocPairMap_comp_toCompletionLocHom (invariantPair G U) hQ T s _ hd P U hP
      (inclusion G U) _ _ _ hd' (hi s) hT
  have hfix : ∀ x, f.toRingHom x ∈ FixedPoints.subring _ G := by
    intro x g
    have he : (MulSemiringAction.toRingHom G (ratLoc P _ _ hd') g).comp f.toRingHom =
        f.toRingHom := by
      refine Q.completion_locTopology_ringHom_ext_of_continuous T s _ hd _ _
        ((continuous_const_smul g).comp f.continuous_toRingHom) f.continuous_toRingHom ?_
      have h := congrArg Pair.Hom.toRingHom hf
      rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, toRingHom_toCompletionLocHom,
        toRingHom_toCompletionLocHom, toRingHom_inclusion, ← algebraMap_ratLoc P] at h
      rw [RingHom.comp_assoc, h]
      ext a
      simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Algebra.algebraMap_ofSubring, Subring.coe_subtype]
      rw [smul_algebraMap_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints, a.property g]
    exact DFunLike.congr_fun he x
  let k : W.Hom (invariantPair G V) :=
    { toRingHom := f.toRingHom.codRestrict _ hfix
      continuous_toRingHom := f.continuous_toRingHom.subtype_mk _
      map_mem_plus := fun x hx ↦ mem_invariantPair_plus.mpr (f.map_mem_plus x hx) }
  refine ⟨k, ?_⟩
  rw [← hf, ← Pair.Hom.comp_assoc]
  congr 1
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, toRingHom_inclusion, Algebra.algebraMap_ofSubring]
  exact RingHom.ext fun x ↦ f.toRingHom.codRestrict_apply (FixedPoints.subring _ G) hfix x

/-- The comparison from the localization of the fixed pair to the fixed pair of the
localization, characterized by its compatibility with the structure maps. -/
def rationalLocalizationComparison :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    (Q.rationalLocalizationPair (invariantPair G U) hQ T s _ hd).Hom
      (invariantPair G (P.rationalLocalizationPair U hP _ _ _ hd')) :=
  (exists_comparison U P hP Q hQ T s hd hd').choose

/-- The comparison commutes with the structure maps after inclusion in the upstairs pair. -/
@[simp]
theorem inclusion_comp_rationalLocalizationComparison_comp_toCompletionLocHom :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    (inclusion G (P.rationalLocalizationPair U hP _ _ _ hd')).comp
        ((rationalLocalizationComparison U P hP Q hQ T s hd hd').comp
          (Q.toCompletionLocHom (invariantPair G U) hQ T s _ hd)) =
      (P.toCompletionLocHom U hP _ _ _ hd').comp (inclusion G U) :=
  (exists_comparison U P hP Q hQ T s hd hd').choose_spec

/-- On invariant coefficients the comparison is the upstairs structure map. -/
@[simp]
theorem coe_rationalLocalizationComparison_algebraMap (a : FixedPoints.subring A G) :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    ((rationalLocalizationComparison U P hP Q hQ T s hd hd').toRingHom
      (algebraMap _ (ratLoc Q T s hd) a) : ratLoc P _ _ hd') =
      algebraMap A _ (a : A) := by
  let _ := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
  have := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
  have h := inclusion_comp_rationalLocalizationComparison_comp_toCompletionLocHom
    U P hP Q hQ T s hd hd'
  simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, toRingHom_inclusion,
    Algebra.algebraMap_ofSubring, Subring.coe_subtype, toRingHom_toCompletionLocHom,
    algebraMap_ratLoc] using DFunLike.congr_fun (congrArg Pair.Hom.toRingHom h) a

/-- The structure-map equation alone determines the comparison. -/
theorem eq_rationalLocalizationComparison :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    let V : Pair (ratLoc P _ _ hd') := P.rationalLocalizationPair U hP _ _ _ hd'
    ∀ l : (Q.rationalLocalizationPair (invariantPair G U) hQ T s _ hd).Hom (invariantPair G V),
      (inclusion G V).comp (l.comp (Q.toCompletionLocHom (invariantPair G U) hQ T s _ hd)) =
        (P.toCompletionLocHom U hP _ _ _ hd').comp (inclusion G U) →
      l = rationalLocalizationComparison U P hP Q hQ T s hd hd' := by
  let _ := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
  have := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
  intro V l hl
  rw [← inclusion_comp_rationalLocalizationComparison_comp_toCompletionLocHom
    U P hP Q hQ T s hd hd', ← Pair.Hom.comp_assoc, ← Pair.Hom.comp_assoc] at hl
  have h := Q.rationalLocalizationPair_hom_ext (invariantPair G U) hQ T s _ hd hl
  refine Pair.Hom.ext (RingHom.ext fun x ↦ Subtype.ext ?_)
  simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, toRingHom_inclusion,
    Algebra.algebraMap_ofSubring, Subring.coe_subtype] using
    DFunLike.congr_fun (congrArg Pair.Hom.toRingHom h) x

variable [IsInvariantSubring G U.plus]

/-- The comparison identifies the two adic spectra homeomorphically. -/
theorem isHomeomorph_spaComap_rationalLocalizationComparison :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    IsHomeomorph (rationalLocalizationComparison U P hP Q hQ T s hd hd').spaComap := by
  let _ := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
  have := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
  let V : Pair (ratLoc P _ _ hd') := P.rationalLocalizationPair U hP _ _ _ hd'
  have : IsInvariantSubring G V.plus :=
    isInvariantSubring_ratLocAction hd' s.property T.smul_mem_map_subtype_fixedPoints U hP
  let f : U.Hom V := P.toCompletionLocHom U hP _ _ _ hd'
  have hf : ∀ (g : G) (a : A), f.toRingHom (g • a) = g • f.toRingHom a := by
    intro g a
    dsimp only [f]
    rw [P.toRingHom_toCompletionLocHom U hP _ _ _ hd', ← algebraMap_ratLoc]
    exact (smul_algebraMap_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints g a).symm
  obtain ⟨he, hr⟩ := P.isOpenEmbedding_spaComap_toCompletionLocHom_and_range U hP _ _ _ hd'
  have hr' : Set.range (map G f hf).spaComap =
      Subtype.val ⁻¹' rationalSubset (invariantPair G U).plus T s := by
    rw [range_spaComap_map, show Set.range f.spaComap = _ from hr,
      ← spaComap_inclusion_preimage_rationalSubset G U T s,
      Set.image_preimage_eq _ (isOpenQuotientMap_spaComap_inclusion G U).surjective]
  let k := rationalLocalizationComparison U P hP Q hQ T s hd hd'
  have hk : k.comp (Q.toCompletionLocHom (invariantPair G U) hQ T s _ hd) = map G f hf := by
    refine Pair.Hom.ext (RingHom.ext fun a ↦ Subtype.ext ?_)
    simp only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, coe_map_apply, f, k,
      toRingHom_toCompletionLocHom, ← algebraMap_ratLoc,
      coe_rationalLocalizationComparison_algebraMap]
  exact Q.isHomeomorph_spaComap_of_comp_toCompletionLocHom hQ T s _ hd k
    (by rw [hk]; exact isEmbedding_spaComap_map f hf he.isEmbedding) (by rw [hk]; exact hr')

/-- Pulling back the plus ring along the comparison recovers the localized plus ring. -/
theorem comap_plus_rationalLocalizationComparison :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    (invariantPair G (P.rationalLocalizationPair U hP _ _ _ hd')).plus.comap
        (rationalLocalizationComparison U P hP Q hQ T s hd hd').toRingHom =
      (Q.rationalLocalizationPair (invariantPair G U) hQ T s _ hd).plus :=
  let _ := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
  have := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
  (rationalLocalizationComparison U P hP Q hQ T s hd hd').comap_plus_of_surjective_spaComap
    (isHomeomorph_spaComap_rationalLocalizationComparison U P hP Q hQ T s hd hd').surjective

/-- For a uniform source, the comparison is a closed embedding on rings, so density
suffices for surjectivity. -/
theorem isClosedEmbedding_rationalLocalizationComparison [IsUniform (ratLoc Q T s hd)] :
    letI := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
    haveI := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
    IsClosedEmbedding (rationalLocalizationComparison U P hP Q hQ T s hd hd').toRingHom := by
  let _ := ratLocMulSemiringAction hd' s.property T.smul_mem_map_subtype_fixedPoints
  have := continuousConstSMul_ratLoc hd' s.property T.smul_mem_map_subtype_fixedPoints
  let k := rationalLocalizationComparison U P hP Q hQ T s hd hd'
  have h := isHomeomorph_spaComap_rationalLocalizationComparison U P hP Q hQ T s hd hd'
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := k.toRingHom)
    (k.isInducing_of_surjective_spaComap h.surjective).isEmbedding).isClosedEmbedding

end TauCeti.Huber.invariantPair
