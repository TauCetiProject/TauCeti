/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Basic
public import TauCeti.RingTheory.Huber.AdicHom.Localization
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-!
# The geometric universal property for morphisms of Huber pairs

This file provides Wedhorn's geometric universal property for morphisms of Huber pairs into any
complete separated target Huber pair `(B, B⁺)`: a morphism `f : (A, A⁺) → (B, B⁺)` whose induced
map on `Spa` lands in `R(T/s) ⊆ Spa(A, A⁺)` extends uniquely across the structure morphism
`toCompletionLocHom : (A, A⁺) → (A⟨T/s⟩, A_U⁺)`, and the extension is adic whenever `f` is adic.

See `TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Basic` for the
ring-level geometric universal property, and
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.BaseChange` for the induced map between two
rational localisations.

## Main definitions

* `TauCeti.Huber.PairOfDefinition.pairHomOfForallSpaComapMemRationalSubset`: unique extension of
  `f : (A, A⁺) → (B, B⁺)` across `toCompletionLocHom` when `B` is complete and separated and
  `Spa(f)` lands in `R(T/s)`.

## Main results

* `TauCeti.Huber.Pair.Hom.isUnit_of_forall_spaComap_mem_rationalSubset` and
  `TauCeti.Huber.Pair.Hom.mul_inv_mem_plus_of_forall_spaComap_mem_rationalSubset`: if `Spa(f)`
  lands in `R(T/s)`, then `f s` is a unit when the target is henselian, and each `f t / f s` lies
  in `B⁺` whenever `f s` is a unit.
* `TauCeti.Huber.PairOfDefinition.existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset`:
  existence and uniqueness of the extended Huber-pair morphism.
* `TauCeti.Huber.PairOfDefinition.pairHomOfForallSpaComapMemRationalSubset_comp_toCompletionLocHom`,
  `toRingHom_pairHomOfForallSpaComapMemRationalSubset_comp_toCompletionLoc`:
  compatibility with the structure morphism.
* `TauCeti.Huber.PairOfDefinition.spaComap_toLocHom`: pullback along the structure morphism
  `toLocHom : (A, A⁺) → (A(T/s), A(T/s)⁺)` of the uncompleted rational localisation is `spaComap`
  of `A → Aₛ`.
* `TauCeti.Huber.PairOfDefinition.spaComap_toCompletionLocHom_mem_rationalSubset`: the structure
  morphism itself lands in `R(T/s)` on `Spa`.
* `TauCeti.Huber.PairOfDefinition.rationalLocalizationPair_hom_ext`: morphisms out of
  `(A⟨T/s⟩, A_U⁺)` are determined by their composites with the structure morphism.
* `TauCeti.Huber.PairOfDefinition.isAdicHom_pairHomOfForallSpaComapMemRationalSubset`: adicness is
  preserved under extension.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217 (1994),
  §1, Lemma 1.5.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1, Lemma 8.1, and
  Proposition 7.52.
-/

public section

open UniformSpace

namespace TauCeti.Huber

open ValuationSpectrum

/-! ### Morphisms whose adic spectrum lands in a rational subset -/

namespace Pair.Hom

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {U : Pair A} {V : Pair B} {f : Hom U V} {T : Finset A} {s : A}

/-- **The denominator becomes a unit.** If `Spa(f)` lands in `R(T/s)` and the target is a henselian
Huber pair, then `f s` is a unit (Wedhorn, Proposition 7.52(2)). -/
theorem isUnit_of_forall_spaComap_mem_rationalSubset [IsHenselian B]
    (hf : ∀ w : spa V.plus, f.spaComap w ∈ Subtype.val ⁻¹' rationalSubset U.plus T s) :
    IsUnit (f.toRingHom s) :=
  isUnit_of_forall_comap_mem_rationalSubset T V.isRingOfIntegralElements fun w hw ↦ by
    simpa only [Set.mem_preimage, spaComap_val] using hf ⟨w, hw⟩

/-- **The fractions become integral.** If `Spa(f)` lands in `R(T/s)` and `f s` is a unit, then each
`f t / f s`, `t ∈ T`, lies in `B⁺` (Wedhorn, Proposition 7.52(1)). For a henselian target the unit
is supplied by `isUnit_of_forall_spaComap_mem_rationalSubset`. -/
theorem mul_inv_mem_plus_of_forall_spaComap_mem_rationalSubset (hs : IsUnit (f.toRingHom s))
    (hf : ∀ w : spa V.plus, f.spaComap w ∈ Subtype.val ⁻¹' rationalSubset U.plus T s) {t : A}
    (ht : t ∈ T) :
    f.toRingHom t * ↑hs.unit⁻¹ ∈ V.plus :=
  V.isRingOfIntegralElements.mem_of_forall_vle_one fun w hw ↦
    vle_one_of_comap_mem_rationalSubset hs
      (by simpa only [Set.mem_preimage, spaComap_val] using hf ⟨w, hw⟩) ht

end Pair.Hom

namespace PairOfDefinition

/-! ### Pullback along the uncompleted structure morphism -/

section LocHom

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (U : Pair A) (T : Finset A) (s : A) (S : Type*) [CommRing S]
  [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)

/-- Pullback along the structure morphism `(A, A⁺) → (A(T/s), A(T/s)⁺)` of the uncompleted
rational localisation is `spaComap` of the structure map `A → Aₛ`. -/
theorem spaComap_toLocHom :
    letI := locTopology P T s S hden
    letI := isTopologicalRing_locTopology P T s S hden
    letI := isHuberRing_locTopology P T s S hden
    (toLocHom P U T s S hden).spaComap =
      spaComap (algebraMap A S) (continuous_algebraMap_locTopology P T s S hden) U.plus
        (locPair P U T s S hden).plus
        fun a ha ↦ by simpa using (toLocHom P U T s S hden).map_mem_plus a ha :=
  letI := locTopology P T s S hden
  letI := isTopologicalRing_locTopology P T s S hden
  letI := isHuberRing_locTopology P T s S hden
  funext fun _ ↦ Subtype.ext (by rw [Pair.Hom.spaComap_val, spaComap_val, toRingHom_toLocHom])

end LocHom

local macro "withLocHuber " P:term:max T:term:max s:term:max S:term:max hden:term:max
    " in " t:term : term =>
  `(letI := locUniformSpace $P $T $s $S $hden
    letI := isUniformAddGroup_locUniformSpace $P $T $s $S $hden
    letI := isTopologicalRing_locUniformSpace $P $T $s $S $hden
    letI := isHuberRing_completion_locTopology $P $T $s $S $hden
    $t)

section GeometricUniversalProperty

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsHuberRing B] [CompleteSpace B] [T0Space B]
  (P : PairOfDefinition A) (UA : Pair A) (hP : P.ringOfDefinition ≤ UA.plus)
  (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : HasDenominatorPower P T s S) {UB : Pair B} (f : Pair.Hom UA UB)
  (hf : ∀ w : spa UB.plus, f.spaComap w ∈ Subtype.val ⁻¹' rationalSubset UA.plus T s)

include hf in
/-- **Wedhorn's Lemma 8.1 for morphisms of Huber pairs.** A morphism `f : (A, A⁺) → (B, B⁺)` into a
complete separated Huber pair whose induced map on `Spa` lands in `R(T/s)` extends uniquely across
the structure morphism `toCompletionLocHom : (A, A⁺) → (A⟨T/s⟩, A_U⁺)`. -/
theorem existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset :
    withLocHuber P T s S hden in
    ∃! g : Pair.Hom (rationalLocalizationPair P UA hP T s S hden) UB,
      g.comp (toCompletionLocHom P UA hP T s S hden) = f :=
  withLocHuber P T s S hden in by
    have hfac : ∀ w ∈ spa UB.plus, ValuationSpectrum.comap f.toRingHom w ∈
        rationalSubset UA.plus T s := fun w hw ↦ by
      simpa only [Set.mem_preimage, Pair.Hom.spaComap_val] using hf ⟨w, hw⟩
    obtain ⟨g₀, ⟨hg₀c, hg₀⟩, hg₀_uniq⟩ :=
      existsUnique_continuous_ringHom_of_forall_comap_mem_rationalSubset P UA.plus T s S hden
        UB.plus UB.isRingOfIntegralElements f.continuous_toRingHom.continuousAt hfac
    have hg₀_plus : ∀ x ∈ (rationalLocalizationPair P UA hP T s S hden).plus, g₀ x ∈ UB.plus := by
      rw [rationalLocalizationPair_plus]
      intro x hx
      refine UB.isRingOfIntegralElements.mem_of_forall_vle_one fun w hw ↦ ?_
      have hmem := comap_mem_spa_completedPlusSubring P UA.plus T s S hden g₀ hg₀c
        ((mem_spa_iff _ _).mp hw).1 (hg₀.symm ▸ hfac w hw)
      simpa only [comap_vle, map_one] using ((mem_spa_iff _ _).mp hmem).2 x hx
    refine ⟨⟨g₀, hg₀c, hg₀_plus⟩, Pair.Hom.ext ?_, fun k hk ↦ Pair.Hom.ext ?_⟩
    · simpa only [Pair.Hom.toRingHom_comp, toRingHom_toCompletionLocHom] using hg₀
    · refine hg₀_uniq k.toRingHom ⟨k.continuous_toRingHom, ?_⟩
      simpa only [Pair.Hom.toRingHom_comp, toRingHom_toCompletionLocHom] using
        congrArg Pair.Hom.toRingHom hk

include f hf in
/-- **The Huber-pair morphism induced by a factorisation on `Spa`** (Wedhorn, Lemma 8.1): given
`f : (A, A⁺) → (B, B⁺)` into a complete separated Huber pair with `Spa(f)(Spa(B, B⁺)) ⊆ R(T/s)`,
the unique extension `(A⟨T/s⟩, A_U⁺) → (B, B⁺)`. -/
noncomputable def pairHomOfForallSpaComapMemRationalSubset :
    withLocHuber P T s S hden in
    Pair.Hom (rationalLocalizationPair P UA hP T s S hden) UB :=
  (existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset P UA hP T s S hden f hf).choose

/-- `pairHomOfForallSpaComapMemRationalSubset` extends `f` across `toCompletionLocHom`. -/
@[simp] theorem pairHomOfForallSpaComapMemRationalSubset_comp_toCompletionLocHom :
    withLocHuber P T s S hden in
    (pairHomOfForallSpaComapMemRationalSubset P UA hP T s S hden f hf).comp
        (toCompletionLocHom P UA hP T s S hden) = f :=
  (existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset P UA hP T s S hden
    f hf).choose_spec.1

/-- Ring-homomorphism compatibility of `pairHomOfForallSpaComapMemRationalSubset` with
`toCompletionLoc`. -/
@[simp] theorem toRingHom_pairHomOfForallSpaComapMemRationalSubset_comp_toCompletionLoc :
    withLocHuber P T s S hden in
    (pairHomOfForallSpaComapMemRationalSubset P UA hP T s S hden f hf).toRingHom.comp
        (toCompletionLoc P T s S hden) = f.toRingHom :=
  withLocHuber P T s S hden in by
    simpa only [Pair.Hom.toRingHom_comp, toRingHom_toCompletionLocHom] using
      congrArg Pair.Hom.toRingHom
        (pairHomOfForallSpaComapMemRationalSubset_comp_toCompletionLocHom P UA hP T s S hden f hf)

/-- If `f` is adic, its extension `pairHomOfForallSpaComapMemRationalSubset` is also adic. -/
theorem isAdicHom_pairHomOfForallSpaComapMemRationalSubset [IsAdicHom f.toRingHom] :
    withLocHuber P T s S hden in
    IsAdicHom (pairHomOfForallSpaComapMemRationalSubset P UA hP T s S hden f hf).toRingHom :=
  withLocHuber P T s S hden in
    isAdicHom_of_comp_toCompletionLoc P T s S hden
      (pairHomOfForallSpaComapMemRationalSubset P UA hP T s S hden f hf).continuous_toRingHom
      ((toRingHom_pairHomOfForallSpaComapMemRationalSubset_comp_toCompletionLoc P UA hP T s S hden
        f hf).symm ▸ inferInstanceAs (IsAdicHom f.toRingHom))

end GeometricUniversalProperty

section StructureMorphism

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (S : Pair A) (hP : P.ringOfDefinition ≤ S.plus) (T : Finset A) (s : A)
  (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away s L]
  (hden : P.HasDenominatorPower T s L)

/-- The structure morphism of a rational localization maps `Spa(A⟨T/s⟩, A⟨T/s⟩⁺)` into the rational
subset `R(T/s)`. -/
theorem spaComap_toCompletionLocHom_mem_rationalSubset :
    letI := P.locUniformSpace T s L hden
    haveI := P.isUniformAddGroup_locUniformSpace T s L hden
    haveI := P.isTopologicalRing_locUniformSpace T s L hden
    haveI := P.isHuberRing_completion_locTopology T s L hden
    ∀ w : spa (P.rationalLocalizationPair S hP T s L hden).plus,
      (P.toCompletionLocHom S hP T s L hden).spaComap w ∈
        Subtype.val ⁻¹' rationalSubset S.plus T s := by
  let := P.locUniformSpace T s L hden
  have := P.isUniformAddGroup_locUniformSpace T s L hden
  have := P.isTopologicalRing_locUniformSpace T s L hden
  have := P.isHuberRing_completion_locTopology T s L hden
  intro w
  have hw : w.val ∈ spa (completedPlusSubring P S.plus T s L hden) := by
    simpa only [rationalLocalizationPair_plus] using w.property
  simpa only [Set.mem_preimage, Pair.Hom.spaComap_val, toRingHom_toCompletionLocHom,
    ← spaComapLoc_val P S.plus T s L hden ⟨w.val, hw⟩] using
    spaComapLoc_mem_rationalSubset P S.plus T s L hden ⟨w.val, hw⟩

/-- Two morphisms from a rational localization to a complete Hausdorff Huber pair are equal if they
agree on `(A, A⁺)`. -/
theorem rationalLocalizationPair_hom_ext {B : Type*} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] [CompleteSpace B] [T0Space B]
    {V : Pair B} :
    letI := P.locUniformSpace T s L hden
    haveI := P.isUniformAddGroup_locUniformSpace T s L hden
    haveI := P.isTopologicalRing_locUniformSpace T s L hden
    haveI := P.isHuberRing_completion_locTopology T s L hden
    ∀ {g g' : Pair.Hom (P.rationalLocalizationPair S hP T s L hden) V},
      g.comp (P.toCompletionLocHom S hP T s L hden) =
        g'.comp (P.toCompletionLocHom S hP T s L hden) → g = g' := by
  let := P.locUniformSpace T s L hden
  have := P.isUniformAddGroup_locUniformSpace T s L hden
  have := P.isTopologicalRing_locUniformSpace T s L hden
  have := P.isHuberRing_completion_locTopology T s L hden
  intro g g' h
  refine (P.existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset S hP T s L hden
    (g'.comp (P.toCompletionLocHom S hP T s L hden)) fun w ↦ ?_).unique h rfl
  rw [Pair.Hom.spaComap_comp]
  exact P.spaComap_toCompletionLocHom_mem_rationalSubset S hP T s L hden _

end StructureMorphism

end PairOfDefinition

end TauCeti.Huber
