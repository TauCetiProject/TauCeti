/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison

/-!
# Vanishing of the spectral sequence in negative total degrees

For a filtered cochain complex of modules in degrees `ℕ`, extension by zero gives zero cochains
in negative degrees. The spectral sequence therefore vanishes in negative total degrees on
every page from the first onwards. For vanishing in nonnegative degrees at a zero graded piece,
see `CochainComplex.SubmoduleFiltration.subsingleton_page_of_F_le` in `AlmostCycle`.

## Main results

* `CochainComplex.SubmoduleFiltration.isZero_spectralSequence_page_X_of_neg`: the entry
  `E_r^{s,t}` of the spectral sequence is zero if `s + t < 0`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
* J. P. May, *A primer on spectral sequences*: the spectral sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-- The spectral sequence of a filtration of a cochain complex in degrees `ℕ` is zero in negative
total degrees: `E_r^{s,t} = 0` if `s + t < 0`. -/
theorem isZero_spectralSequence_page_X_of_neg {r : ℤ} (hr : 1 ≤ r) {s t : ℤ} (h : s + t < 0) :
    IsZero ((𝓕.spectralSequence.page r).X (s, t)) := by
  apply isZero_decreasingFiltrationSpectralSequence_page_X _ 𝓕.antitone_extendSubobject hr
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_isZero
  refine IsZero.of_epi ((cokernel.π (Subobject.ofLE (𝓕.extendSubobject (s + 1))
    (𝓕.extendSubobject s) (𝓕.antitone_extendSubobject (by lia)))).f (s + t)) ?_
  exact (K.isZero_extend_X ComplexShape.embeddingUpNat (s + t)
    (fun j ↦ by simp; omega)).of_mono ((𝓕.extendSubobject s).arrow.f (s + t))

end SubmoduleFiltration

end CochainComplex
