/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.Quaternion.Definite
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Clifford
import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Isometry
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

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
* `TauCeti.QuaternionAlgebra.equivalent_atFinitePlace_normForm`,
  `TauCeti.QuaternionAlgebra.equivalent_atRealPlace_normForm`: the norm form localizes to the norm
  form of the localized algebra.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Chapter 14, §14.6.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 66:4.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F]

/-- The localization at a finite place `v` of the norm form of `ℍ[F,a,b]` is the norm form of
`ℍ[F_v,a,b]`. -/
theorem equivalent_atFinitePlace_normForm [NumberField F] (a b : F)
    (v : HeightOneSpectrum (𝓞 F)) :
    ((_root_.QuaternionAlgebra.normForm a 0 b).atFinitePlace v).Equivalent
      (_root_.QuaternionAlgebra.normForm (algebraMap F (v.adicCompletion F) a) 0
        (algebraMap F (v.adicCompletion F) b)) := by
  have hw : (fun i ↦ algebraMap F (v.adicCompletion F) (![1, -a, -b, a * b] i)) =
      ![1, -algebraMap F (v.adicCompletion F) a, -algebraMap F (v.adicCompletion F) b,
        algebraMap F (v.adicCompletion F) a * algebraMap F (v.adicCompletion F) b] := by
    funext i
    fin_cases i <;> simp
  have h := (_root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares a b).atFinitePlace v
  have h' : (_root_.QuadraticForm.atFinitePlace
      (weightedSumSquares F ![1, -a, -b, a * b]) v).Equivalent _ :=
    ⟨_root_.QuadraticForm.atFinitePlaceWeightedSumSquares v _⟩
  rw [hw] at h'
  exact (h.trans h').trans
    (_root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares _ _).symm

/-- The localization at a real place `w` of the norm form of `ℍ[F,a,b]` is the norm form of
`ℍ[ℝ,a,b]`, where `a` and `b` are read in `ℝ` through `w`. -/
theorem equivalent_atRealPlace_normForm (a b : F) (w : {w : InfinitePlace F // w.IsReal}) :
    ((_root_.QuaternionAlgebra.normForm a 0 b).atRealPlace w).Equivalent
      (_root_.QuaternionAlgebra.normForm (embedding_of_isReal w.property a) 0
        (embedding_of_isReal w.property b)) := by
  have hw : (fun i ↦ embedding_of_isReal w.property (![1, -a, -b, a * b] i)) =
      ![1, -embedding_of_isReal w.property a, -embedding_of_isReal w.property b,
        embedding_of_isReal w.property a * embedding_of_isReal w.property b] := by
    funext i
    fin_cases i <;> simp
  have h := (_root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares a b).atRealPlace w
  have h' : (_root_.QuadraticForm.atRealPlace
      (weightedSumSquares F ![1, -a, -b, a * b]) w).Equivalent _ :=
    ⟨_root_.QuadraticForm.atRealPlaceWeightedSumSquares w _⟩
  rw [hw] at h'
  exact (h.trans h').trans
    (_root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares _ _).symm

variable [NumberField F] {a b c d : Fˣ}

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
    (_root_.QuadraticForm.LocallyEquivalent.equivalent (nondegenerate_normForm a b)
      ((_root_.QuadraticForm.locallyEquivalent_iff _ _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩))
  · let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
    let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    refine ((equivalent_atFinitePlace_normForm (a : F) b v).trans ?_).trans
      (equivalent_atFinitePlace_normForm (c : F) d v).symm
    rw [← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b,
      ← v.unitAtFinitePlace_apply c, ← v.unitAtFinitePlace_apply d,
      ← nonempty_algEquiv_iff_equivalent_normForm, nonempty_algEquiv_iff_hilbertSymbol_eq]
    by_cases hab : IsRamifiedAt a b v
    · exact (isRamifiedAt_def.mp hab).trans (isRamifiedAt_def.mp ((hf v).mp hab)).symm
    · exact (not_isRamifiedAt_iff.mp hab).trans
        (not_isRamifiedAt_iff.mp (mt (hf v).mpr hab)).symm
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
