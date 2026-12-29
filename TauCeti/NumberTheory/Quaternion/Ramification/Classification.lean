/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.Quaternion.Definite
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Clifford
import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Isometry
import TauCeti.NumberTheory.Quaternion.Localization

/-!
# Quaternion algebras over a number field are determined by their ramified places

Let `F` be a number field. This file proves that two quaternion algebras `ℍ[F,a,b]` and `ℍ[F,c,d]`
are isomorphic over `F` if and only if they are ramified at the same finite and real places. A
quaternion algebra splits at every complex place, so these are all the places at which its local
splitting can fail. The result identifies a quaternion algebra over `F` from local data.

The proof uses norm forms. Over any field in which `2` is invertible, two quaternion algebras are
isomorphic exactly when their norm forms are isometric. At each finite place there is only one
quaternion division algebra, and the same holds over `ℝ`. So equal ramification makes the norm forms
isometric at every finite and every real place. By the Hasse–Minkowski theorem they are then
isometric over `F`.

## Main results

* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_iff_forall_isRamifiedAt_iff`: `ℍ[F,a,b]` and
  `ℍ[F,c,d]` are isomorphic if and only if they are ramified at the same finite and real places.
* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_iff_ramifiedPlaces_eq`: the same in terms of the
  finite sets `ramifiedFinitePlaces` and `ramifiedRealPlaces`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 14, §14.6.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 66:4.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] {a b c d : Fˣ}

/-- **Quaternion algebras over a number field are determined by their ramification.** The
quaternion algebras `ℍ[F,a,b]` and `ℍ[F,c,d]` are isomorphic over the number field `F` if and only
if they are ramified at the same finite places and at the same real places. -/
theorem nonempty_algEquiv_iff_forall_isRamifiedAt_iff :
    Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] ℍ[F,(c : F),(d : F)]) ↔
      (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v ↔ IsRamifiedAt c d v) ∧
        ∀ w : {w : InfinitePlace F // w.IsReal},
          IsRamifiedAtReal a b w ↔ IsRamifiedAtReal c d w := by
  refine ⟨fun h ↦ ⟨isRamifiedAt_iff_of_nonempty_algEquiv h,
    isRamifiedAtReal_iff_of_nonempty_algEquiv h⟩, fun ⟨hf, hr⟩ ↦ ?_⟩
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  -- By the Hasse–Minkowski theorem it is enough to compare the localized norm forms.
  refine nonempty_algEquiv_iff_equivalent_normForm.mpr
    (_root_.QuadraticForm.LocallyEquivalent.equivalent
      ((_root_.QuaternionAlgebra.nondegenerate_normForm_iff (a : F) b).mpr
        ⟨a.isUnit.isRegular, b.isUnit.isRegular⟩)
      ((_root_.QuadraticForm.locallyEquivalent_iff _ _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩))
  · let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
    let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    refine ((equivalent_atFinitePlace_normForm (a : F) b v).trans ?_).trans
      (equivalent_atFinitePlace_normForm (c : F) d v).symm
    rw [← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b,
      ← v.unitAtFinitePlace_apply c, ← v.unitAtFinitePlace_apply d,
      ← nonempty_algEquiv_iff_equivalent_normForm, nonempty_algEquiv_iff_hilbertSymbol_eq]
    simpa only [not_isRamifiedAt_iff, Int.units_eq_one_iff_eq_one_iff_eq] using not_congr (hf v)
  · let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    refine ((equivalent_atRealPlace_normForm (a : F) b w).trans ?_).trans
      (equivalent_atRealPlace_normForm (c : F) d w).symm
    rw [← unitAtRealPlace_apply w a, ← unitAtRealPlace_apply w b, ← unitAtRealPlace_apply w c,
      ← unitAtRealPlace_apply w d, ← nonempty_algEquiv_iff_equivalent_normForm,
      nonempty_algEquiv_real_iff]
    simpa only [isRamifiedAtReal_iff, unitAtRealPlace_apply] using hr w

/-- **Quaternion algebras over a number field are determined by their ramified places.** The
quaternion algebras `ℍ[F,a,b]` and `ℍ[F,c,d]` are isomorphic over `F` if and only if their finite
sets of ramified finite places and of ramified real places agree. -/
theorem nonempty_algEquiv_iff_ramifiedPlaces_eq :
    Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] ℍ[F,(c : F),(d : F)]) ↔
      ramifiedFinitePlaces a b = ramifiedFinitePlaces c d ∧
        ramifiedRealPlaces a b = ramifiedRealPlaces c d := by
  simp only [nonempty_algEquiv_iff_forall_isRamifiedAt_iff, Finset.ext_iff,
    mem_ramifiedFinitePlaces, mem_ramifiedRealPlaces]

end TauCeti.QuaternionAlgebra
