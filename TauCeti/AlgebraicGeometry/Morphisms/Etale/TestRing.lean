/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.RingTheory.TestRing
import TauCeti.AlgebraicGeometry.Morphisms.Etale.LocalIso
import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
import TauCeti.RingTheory.Spectrum.Prime.Idempotent

/-!
# Étale surjections over test rings

Every étale surjection onto the spectrum of a test ring admits a global section. This gives a
section for the surjection associated to an étale cover of such a spectrum.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {Z : Scheme.{u}}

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

end AlgebraicGeometry.Scheme
