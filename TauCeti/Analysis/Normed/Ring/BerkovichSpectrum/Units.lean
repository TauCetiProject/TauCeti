/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula

/-!
# Units and the Berkovich spectrum

`TauCeti.Spectrum.isUnit_iff` detects units of a commutative Banach ring by positivity on
its Berkovich spectrum. It uses nonemptiness of the spectrum of a closed maximal-ideal
quotient and does not assume the norm is nonarchimedean or normalized.

See P. Scholze, *Berkovich Motives*, Corollary 2.15.
-/

public section

namespace TauCeti.Spectrum

/-- An element is a unit if and only if every point of the Berkovich spectrum is positive
on it. This holds for normed commutative rings with summable geometric series, including
the zero ring. -/
theorem isUnit_iff {A : Type*} [NormedCommRing A] [HasSummableGeomSeries A] (a : A) :
    IsUnit a ↔ ∀ x : Spectrum A, 0 < x a := by
  constructor
  · intro ha x
    exact (apply_nonneg x a).lt_of_ne' (ha.map x).ne_zero
  · intro h
    by_contra ha
    obtain ⟨I, hI, hle⟩ :=
      Ideal.exists_le_maximal (Ideal.span ({a} : Set A))
        (mt Ideal.span_singleton_eq_top.mp ha)
    let : I.IsMaximal := hI
    let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
    obtain ⟨x⟩ : Nonempty (Spectrum (A ⧸ I)) := inferInstance
    have hmk : (Ideal.Quotient.mk I).IsBounded := ⟨1, zero_lt_one, fun b => by
      simpa only [one_mul] using Ideal.Quotient.norm_mk_le I b⟩
    have hz : Ideal.Quotient.mk I a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton a)))
    simpa only [comap_apply, hz, map_zero, lt_irrefl] using
      h (comap (Ideal.Quotient.mk I) hmk x)

end TauCeti.Spectrum
