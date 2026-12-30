/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Henselian.IntegrallyClosed
public import TauCeti.RingTheory.TestRing
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.LocalIso
import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
import TauCeti.RingTheory.Spectrum.Prime.Idempotent

/-!
# Étale morphisms over schemes with strictly henselian local rings

If the local ring at `f z` is strictly henselian, an étale morphism `f` admits a section
through `z` over a Zariski neighbourhood of `f z`. Thus if all local rings of the base are
strictly henselian, every étale morphism to it is a local isomorphism.

This applies to any subscheme of a normal integral scheme with separably closed function
field, including nonreduced closed subschemes. In fact only surjectivity on stalks is needed
of the map to the normal scheme. This is the local input for comparing étale and Zariski
sheaves on such subschemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_section_of_etale_of_isTestRing`: every étale surjection
  onto the spectrum of a test ring has a section.

## References

* R. Huber, *Étale cohomology of henselian rings and cohomology of abstract Riemann surfaces
  of fields*, Lemma 2.4.
-/

public section

open CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {X Y Z : Scheme.{u}}

/-- Through any point of an étale scheme above a strictly henselian local ring of the base
there is a section over an affine open neighbourhood in the base. -/
theorem Hom.exists_section_of_isStrictlyHenselianLocalRing (f : Z ⟶ Y) [Etale f] (z : Z)
    [TauCeti.IsStrictlyHenselianLocalRing (Y.presheaf.stalk (f z))] :
    ∃ (U : Y.Opens) (_ : IsAffineOpen U) (s : U.toScheme ⟶ Z), s ≫ f = U.ι ∧ z ∈ Set.range s := by
  let R := Y.presheaf.stalk (f z)
  have : IsSepClosed (ResidueField R) :=
    TauCeti.IsStrictlyHenselianLocalRing.isSepClosed_residueField
  -- First realize the chosen point over the residue field itself.
  obtain ⟨l, hl, hz⟩ := exists_fac_of_etale_of_isSepClosed f
    (R.localClosedPoint ≫ Y.fromSpecStalk (f z)) z (by
      rw [Hom.comp_apply, CommRingCat.localClosedPoint_apply, fromSpecStalk_closedPoint])
  -- Lift it over the local ring and spread the lift out, keeping its value at the closed point.
  obtain ⟨a, ⟨ha, he⟩, -⟩ := R.existsUnique_lift_localClosedPoint_comp _ f l hl
  obtain ⟨U, hU, hx, s, hs, hf⟩ := Hom.spread_out_of_locallyOfFinitePresentation
    (𝟙 Y) f a (by rw [ha, Category.comp_id])
  refine ⟨U, hU, s, hf.trans (Category.comp_id _), ?_⟩
  simp only [← hz, ← he, ← hs, Hom.comp_apply]
  exact Set.mem_range_self _

/-- An étale morphism is a local isomorphism if the local rings of the base at points in its
image are strictly henselian. -/
theorem Hom.isLocalIso_of_etale_of_isStrictlyHenselianLocalRing (f : Z ⟶ Y) [Etale f]
    (h : ∀ z : Z, TauCeti.IsStrictlyHenselianLocalRing (Y.presheaf.stalk (f z))) :
    IsLocalIso f := by
  refine f.isLocalIso_iff_exists_section.mpr fun z ↦ ?_
  have := h z
  obtain ⟨U, -, s, hs⟩ := f.exists_section_of_isStrictlyHenselianLocalRing z
  exact ⟨U, s, hs⟩

/-- Every étale surjective morphism to the spectrum of a test ring has a section. -/
theorem Hom.exists_section_of_etale_of_isTestRing {A : CommRingCat.{u}} [TauCeti.IsTestRing A]
    (f : Z ⟶ Spec A) [Etale f] [Surjective f] :
    ∃ s : Spec A ⟶ Z, s ≫ f = 𝟙 (Spec A) := by
  refine f.exists_section_of_openCoversSplit
    (PrimeSpectrum.openCoversSplit_of_idempotent_comparability
      TauCeti.IsTestRing.exists_isIdempotentElem_dvd_mul) fun x ↦ ?_
  obtain ⟨z, rfl⟩ := f.surjective x
  let p : PrimeSpectrum A := f z
  have : TauCeti.IsStrictlyHenselianLocalRing (Localization.AtPrime p.asIdeal) :=
    TauCeti.ValuationRing.isStrictlyHenselianLocalRing _
      (FractionRing (Localization.AtPrime p.asIdeal))
  have : TauCeti.IsStrictlyHenselianLocalRing ((Spec A).presheaf.stalk (f z)) :=
    (Spec.stalkIso A p).symm.commRingCatIsoToRingEquiv.isStrictlyHenselianLocalRing
  obtain ⟨U, -, s, hs, y, hy⟩ := f.exists_section_of_isStrictlyHenselianLocalRing z
  refine ⟨U, s, ?_, hs⟩
  rw [← hy, ← Scheme.Hom.comp_apply, hs, Opens.ι_apply U y]
  exact y.property

/-- If a map to a normal integral scheme with separably closed function field is surjective
on stalks, then every local ring of its source is strictly henselian. -/
theorem Hom.isStrictlyHenselianLocalRing_stalk_of_isSepClosed_functionField
    (i : Y ⟶ X) [SurjectiveOnStalks i] [IsNormalScheme X] [IsIntegral X]
    [IsSepClosed X.functionField] (y : Y) :
    TauCeti.IsStrictlyHenselianLocalRing (Y.presheaf.stalk y) := by
  have : TauCeti.IsStrictlyHenselianLocalRing (X.presheaf.stalk (i y)) :=
    TauCeti.IsStrictlyHenselianLocalRing.of_isIntegrallyClosed_of_isSepClosed X.functionField
  exact (i.stalkMap y).hom.isStrictlyHenselianLocalRing_of_surjective (i.stalkMap_surjective y)

/-- **Huber's local isomorphism lemma.** If `i : Y ⟶ X` is surjective on stalks and `X` is
normal integral with separably closed function field, every étale morphism to `Y` is a local
isomorphism. In particular, this applies to closed subschemes of `X`. -/
theorem Hom.isLocalIso_of_etale_of_isSepClosed_functionField (f : Z ⟶ Y) [Etale f]
    (i : Y ⟶ X) [SurjectiveOnStalks i] [IsNormalScheme X] [IsIntegral X]
    [IsSepClosed X.functionField] : IsLocalIso f := by
  exact f.isLocalIso_of_etale_of_isStrictlyHenselianLocalRing fun z ↦
    i.isStrictlyHenselianLocalRing_stalk_of_isSepClosed_functionField (f z)

end AlgebraicGeometry.Scheme
