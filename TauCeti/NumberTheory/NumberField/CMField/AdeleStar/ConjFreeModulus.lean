/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus

/-!
# Conjugation-free moduli of a CM field

A ray-class modulus `𝔪` of a CM field `E` is conjugation-free if no finite place in its support
has its conjugate in the support, that is, no finite place divides both `𝔪` and its conjugate. A
CM field is totally imaginary, so it has no real places and only the finite part of `𝔪` matters.
The support `A` of a conjugation-free modulus is a finite set disjoint from its conjugate, the
setting for lifting functions modulo `𝔪`.

## Main definitions

* `TauCeti.GlobalNumberFields.Modulus.IsConjFree`: no place of the support of `𝔪` has its
  conjugate in the support.

## Main results

* `TauCeti.GlobalNumberFields.Modulus.isConjFree_def`,
  `TauCeti.GlobalNumberFields.Modulus.IsConjFree.conjPlace_notMem`: unfolding and using the
  definition.
* `TauCeti.GlobalNumberFields.Modulus.isConjFree_iff`: `𝔪` is conjugation-free exactly when no
  finite place divides both the finite part of `𝔪` and its conjugate.
* `TauCeti.GlobalNumberFields.Modulus.IsConjFree.indicatorOne_support_mul_star_eq_zero`: for the
  support `A` of a conjugation-free modulus, `e_A · conj e_A = 0`; conversely
  `TauCeti.GlobalNumberFields.Modulus.isConjFree_iff_indicatorOne_support_mul_star_eq_zero`.

## References

The modulus follows `New.Modulus` in
[Defs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean)
of lsernau/grh-lean at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti.GlobalNumberFields.Modulus

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A modulus `𝔪` of a CM field is **conjugation-free** if no finite place in its support has its
conjugate in the support. -/
def IsConjFree (𝔪 : Modulus E) : Prop :=
  ∀ w ∈ 𝔪.support, HeightOneSpectrum.conjPlace w ∉ 𝔪.support

/-- Unfolding `Modulus.IsConjFree`. -/
theorem isConjFree_def {𝔪 : Modulus E} :
    𝔪.IsConjFree ↔ ∀ w ∈ 𝔪.support, HeightOneSpectrum.conjPlace w ∉ 𝔪.support :=
  Iff.rfl

/-- For a conjugation-free modulus, the conjugate of a place in the support is not in the
support. -/
theorem IsConjFree.conjPlace_notMem {𝔪 : Modulus E} (h : 𝔪.IsConjFree)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ 𝔪.support) :
    HeightOneSpectrum.conjPlace w ∉ 𝔪.support :=
  h w hw

/-- A modulus is conjugation-free exactly when no finite place divides both its finite part and
the conjugate of its finite part. -/
theorem isConjFree_iff {𝔪 : Modulus E} :
    𝔪.IsConjFree ↔ ∀ w : HeightOneSpectrum (𝓞 E),
      𝔪.finitePart ≤ w.asIdeal → ¬𝔪.finitePart ≤ (HeightOneSpectrum.conjPlace w).asIdeal := by
  simp [IsConjFree, Ideal.dvd_iff_le]

/-- A modulus whose finite part divides that of a conjugation-free modulus is conjugation-free. -/
theorem IsConjFree.of_finitePart_le {𝔪 𝔫 : Modulus E} (hn : 𝔫.IsConjFree)
    (h : 𝔫.finitePart ≤ 𝔪.finitePart) : 𝔪.IsConjFree :=
  isConjFree_iff.mpr fun w hw hw' ↦
    isConjFree_iff.mp hn w (h.trans hw) (h.trans hw')

/-- A modulus is conjugation-free exactly when its support `A` satisfies `e_A · conj e_A = 0`. -/
theorem isConjFree_iff_indicatorOne_support_mul_star_eq_zero {𝔪 : Modulus E} :
    𝔪.IsConjFree ↔ indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
      star (indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) = 0 :=
  indicatorOne_mul_star_eq_zero_iff.symm

/-- The support `A` of a conjugation-free modulus is disjoint from its conjugate:
`e_A · conj e_A = 0`. -/
theorem IsConjFree.indicatorOne_support_mul_star_eq_zero {𝔪 : Modulus E} (h : 𝔪.IsConjFree) :
    indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) *
      star (indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))) = 0 :=
  isConjFree_iff_indicatorOne_support_mul_star_eq_zero.1 h

/-- The trivial modulus is conjugation-free: its support is empty. -/
theorem isConjFree_one : (Modulus.one E).IsConjFree :=
  isConjFree_def.2 fun w hw ↦ by simp at hw

end TauCeti.GlobalNumberFields.Modulus
