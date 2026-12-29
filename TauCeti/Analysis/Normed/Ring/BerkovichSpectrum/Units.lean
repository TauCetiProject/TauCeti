/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SpectralFormula

/-!
# Units, maximal ideals and the Berkovich spectrum

`Ideal.exists_ker_toMulRingSeminorm_eq` realizes every maximal ideal of a commutative
Banach ring as the kernel of a point of its Berkovich spectrum.
`TauCeti.Spectrum.isUnit_iff` detects units of a commutative Banach ring by positivity on
its Berkovich spectrum. It uses nonemptiness of the spectrum of a closed maximal-ideal
quotient and does not assume the norm is nonarchimedean or normalized.

See P. Scholze, *Berkovich Motives*, Corollary 2.15.
-/

public section

open TauCeti TauCeti.Spectrum

/-- Every maximal ideal of a normed commutative ring with summable geometric series is the kernel
of a point of the Berkovich spectrum. -/
theorem Ideal.exists_ker_toMulRingSeminorm_eq {A : Type*} [NormedCommRing A]
    [HasSummableGeomSeries A] (m : Ideal A) [m.IsMaximal] :
    ∃ x : Spectrum A, x.toMulRingSeminorm.ker = m := by
  obtain ⟨x⟩ : Nonempty (Spectrum (A ⧸ m)) := inferInstance
  have hmk : (Ideal.Quotient.mk m).IsBounded := ⟨1, zero_lt_one, fun b ↦ by
    simpa only [one_mul] using Ideal.Quotient.norm_mk_le m b⟩
  refine ⟨TauCeti.Spectrum.comap (Ideal.Quotient.mk m) hmk x,
    (Ideal.IsMaximal.eq_of_le ‹_› (MulRingSeminorm.isPrime_ker _).ne_top fun a ha ↦ ?_).symm⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]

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
    obtain ⟨I, hI, haI⟩ := exists_max_ideal_of_mem_nonunits ha
    obtain ⟨x, rfl⟩ := I.exists_ker_toMulRingSeminorm_eq
    exact (h x).ne' (by simpa using haI)

end TauCeti.Spectrum
