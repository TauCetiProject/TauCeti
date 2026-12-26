/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Surjective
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

public section

namespace TauCeti.Huber.invariantPair

open ValuationSpectrum Topology PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  {U : Pair A} [IsInvariantSubring G U.plus]

section Descent

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
  [MulSemiringAction G B] [ContinuousConstSMul G B] {V : Pair B} [IsInvariantSubring G V.plus]
  (f : U.Hom V) (hf : ∀ (g : G) (a : A), f.toRingHom (g • a) = g • f.toRingHom a)

omit [IsInvariantSubring G U.plus] in
/-- Passing to fixed pairs sends the image on spectra to its image in the orbit space. -/
theorem range_spaComap_map :
    Set.range (map G f hf).spaComap = (inclusion G U).spaComap '' Set.range f.spaComap := by
  rw [← (isOpenQuotientMap_spaComap_inclusion G V).surjective.range_comp
    (g := (map G f hf).spaComap), ← Pair.Hom.spaComap_comp, inclusion_comp_map,
    Pair.Hom.spaComap_comp, Set.range_comp]

/-- An equivariant morphism inducing an embedding on spectra still induces an embedding
after taking fixed pairs. -/
theorem isEmbedding_spaComap_map (he : IsEmbedding f.spaComap) :
    IsEmbedding (map G f hf).spaComap := by
  let φ : spa V.plus →ₑ[(@id G)] spa U.plus :=
    { toFun := f.spaComap
      map_smul' := f.spaComap_smul hf }
  have h : (map G f hf).spaComap ∘ invariantSpectrumHomeomorph G V =
      invariantSpectrumHomeomorph G U ∘ φ.orbitRelQuotientMap := by
    funext x
    induction x using Quotient.inductionOn with
    | _ v =>
      simp only [Function.comp_apply, invariantSpectrumHomeomorph_mk,
        MulActionHom.orbitRelQuotientMap_mk]
      have hs := congrArg Pair.Hom.spaComap (inclusion_comp_map f hf)
      simp only [Pair.Hom.spaComap_comp] at hs
      exact congrFun hs v
  rw [← (invariantSpectrumHomeomorph G V).isEmbedding_comp_iff, h]
  exact (invariantSpectrumHomeomorph G U).isEmbedding.comp
    (φ.isEmbedding_orbitRelQuotientMap he Function.surjective_id)

end Descent

variable (U) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ U.plus)
  (Q : PairOfDefinition (FixedPoints.subring A G))
  (hQ : Q.ringOfDefinition ≤ (invariantPair G U).plus)
  (T : Finset (FixedPoints.subring A G)) (s : FixedPoints.subring A G)
  (hd : Q.HasDenominatorPower T s (Localization.Away s))
  (hd' : P.HasDenominatorPower (T.map (Function.Embedding.subtype _)) (s : A)
    (Localization.Away (s : A)))

/-- **Rational comparison for finite group actions on Tate pairs.** The natural map
from the localization of the invariant pair to the invariants of the localized pair
induces a homeomorphism on spectra and pulls back the plus ring exactly. If the source
localization is uniform, the comparison is a closed embedding on rings, so proving
density suffices for surjectivity. -/
theorem existsUnique_rationalLocalizationPair_comparison :
    have hT : ∀ (g : G) (t : A), t ∈ T.map (Function.Embedding.subtype _) →
        g • t ∈ T.map (Function.Embedding.subtype _) := by
      intro g t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
      exact Finset.mem_map.mpr ⟨u, hu, (u.property g).symm⟩
    let action := MulSemiringAction.compHom (ratLoc P _ _ hd')
      (ratLocAction hd' (fun g ↦ s.property g) hT)
    have hc : ContinuousConstSMul G (ratLoc P _ _ hd') :=
      ⟨continuous_ratLocAction hd' (fun g ↦ s.property g) hT⟩
    let V : Pair (ratLoc P _ _ hd') := P.rationalLocalizationPair U hP _ _ _ hd'
    let W := Q.rationalLocalizationPair (invariantPair G U) hQ T s _ hd
    ∃! k : W.Hom (invariantPair G V),
      (inclusion G V).comp (k.comp (Q.toCompletionLocHom (invariantPair G U) hQ T s _ hd)) =
        (P.toCompletionLocHom U hP _ _ _ hd').comp (inclusion G U) ∧
      IsHomeomorph k.spaComap ∧
      (invariantPair G V).plus.comap k.toRingHom = W.plus ∧
      (IsUniform (ratLoc Q T s hd) → IsClosedEmbedding k.toRingHom) := by
  intro hT action hc V W
  have : IsInvariantSubring G V.plus :=
    isInvariantSubring_ratLocAction hd' (fun g ↦ s.property g) hT U hP
  let f : U.Hom V := P.toCompletionLocHom U hP _ _ _ hd'
  have hf : ∀ (g : G) (a : A), f.toRingHom (g • a) = g • f.toRingHom a := by
    intro g a
    dsimp only [f]
    rw [P.toRingHom_toCompletionLocHom U hP _ _ _ hd', ← algebraMap_ratLoc]
    exact (ratLocAction_algebraMap hd' (fun g ↦ s.property g) hT g a).symm
  obtain ⟨he, hr⟩ := P.isOpenEmbedding_spaComap_toCompletionLocHom_and_range U hP _ _ hd'
  have hr' : Set.range (map G f hf).spaComap =
      Subtype.val ⁻¹' rationalSubset (invariantPair G U).plus T s := by
    rw [range_spaComap_map, show Set.range f.spaComap = _ from hr,
      ← spaComap_inclusion_preimage_rationalSubset G U T s,
      Set.image_preimage_eq _ (isOpenQuotientMap_spaComap_inclusion G U).surjective]
  obtain ⟨k, hk, huniq⟩ := Q.existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset
    (invariantPair G U) hQ T s _ hd (map G f hf) (fun w ↦ hr' ▸ Set.mem_range_self w)
  have hhomeo := Q.isHomeomorph_spaComap_of_comp_toCompletionLocHom hQ T s hd k
    (by rw [hk]; exact isEmbedding_spaComap_map f hf he.isEmbedding) (by rw [hk]; exact hr')
  refine ⟨k, ⟨?_, hhomeo, k.comap_plus_of_surjective_spaComap hhomeo.surjective, ?_⟩, ?_⟩
  · rw [hk, inclusion_comp_map]
  · intro hu
    exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := k.toRingHom)
      (k.isInducing_of_surjective_spaComap hhomeo.surjective).isEmbedding).isClosedEmbedding
  · intro l hl
    apply huniq
    refine Pair.Hom.ext (RingHom.ext fun a ↦ Subtype.ext ?_)
    simpa only [coe_map_apply, Pair.Hom.toRingHom_comp, RingHom.comp_apply, toRingHom_inclusion,
      Algebra.algebraMap_ofSubring, Subring.coe_subtype, f] using
      DFunLike.congr_fun (congrArg Pair.Hom.toRingHom hl.1) a

end TauCeti.Huber.invariantPair
