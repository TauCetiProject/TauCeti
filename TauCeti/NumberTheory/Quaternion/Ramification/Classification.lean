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
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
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

* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_adicCompletion_iff`,
  `TauCeti.QuaternionAlgebra.nonempty_algEquiv_realPlace_iff`,
  `TauCeti.QuaternionAlgebra.nonempty_algEquiv_completion_iff`: the completions of `ℍ[F,a,b]` and
  `ℍ[F,c,d]` at one place are isomorphic if and only if both algebras or neither are ramified there.
* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_iff_forall_isRamifiedAt_iff`: `ℍ[F,a,b]` and
  `ℍ[F,c,d]` are isomorphic if and only if they are ramified at the same finite and real places.
* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_iff_ramifiedPlaces_eq`: the same in terms of the
  finite sets `ramifiedFinitePlaces` and `ramifiedRealPlaces`.
* `TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_forall_not_isRamifiedAt`: `ℍ[F,a,b]` is
  split if and only if it is ramified nowhere.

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

/-! ### The completions -/

/-- **The completion at a finite place is determined by the ramification there.** The completions
of `ℍ[F,a,b]` and `ℍ[F,c,d]` at a finite place `v` are isomorphic exactly when both algebras are
ramified at `v` or both are unramified at `v`. -/
theorem nonempty_algEquiv_adicCompletion_iff {v : HeightOneSpectrum (𝓞 F)} :
    Nonempty (ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]
        ≃ₐ[v.adicCompletion F]
      ℍ[v.adicCompletion F,algebraMap F _ (c : F),algebraMap F _ (d : F)]) ↔
      (IsRamifiedAt a b v ↔ IsRamifiedAt c d v) := by
  let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
  let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b,
    ← v.unitAtFinitePlace_apply c, ← v.unitAtFinitePlace_apply d,
    nonempty_algEquiv_iff_hilbertSymbol_eq]
  simp only [← not_iff_not (a := IsRamifiedAt _ _ _), not_isRamifiedAt_iff,
    Int.units_eq_one_iff_eq_one_iff_eq]

omit [NumberField F] in
/-- The completions of `ℍ[F,a,b]` and `ℍ[F,c,d]` at a real place `w`, read over `ℝ`, are isomorphic
exactly when both algebras are ramified at `w` or both are unramified at `w`. -/
theorem nonempty_algEquiv_realPlace_iff {w : {w : InfinitePlace F // w.IsReal}} :
    Nonempty (ℍ[ℝ,embedding_of_isReal w.property (a : F),embedding_of_isReal w.property (b : F)]
        ≃ₐ[ℝ] ℍ[ℝ,embedding_of_isReal w.property (c : F),embedding_of_isReal w.property (d : F)]) ↔
      (IsRamifiedAtReal a b w ↔ IsRamifiedAtReal c d w) := by
  rw [isRamifiedAtReal_iff, isRamifiedAtReal_iff, ← unitAtRealPlace_apply, ← unitAtRealPlace_apply,
    ← unitAtRealPlace_apply, ← unitAtRealPlace_apply]
  exact nonempty_algEquiv_real_iff

omit [NumberField F] in
/-- **The completion at an infinite place is determined by the ramification there.** The completions
of `ℍ[F,a,b]` and `ℍ[F,c,d]` at an infinite place `w` are isomorphic unless `w` is a real place at
which exactly one of the two algebras is ramified. -/
theorem nonempty_algEquiv_completion_iff {w : InfinitePlace F} :
    Nonempty (ℍ[w.Completion,algebraMap F w.Completion (a : F),algebraMap F w.Completion (b : F)]
        ≃ₐ[w.Completion]
      ℍ[w.Completion,algebraMap F w.Completion (c : F),algebraMap F w.Completion (d : F)]) ↔
      ∀ hw : w.IsReal, (IsRamifiedAtReal a b ⟨w, hw⟩ ↔ IsRamifiedAtReal c d ⟨w, hw⟩) := by
  refine ⟨fun ⟨e⟩ hw ↦ ?_, fun h ↦ ?_⟩
  · have hsplit := (nonempty_algEquiv_matrix_completion_iff (a := a) (b := b) (w := w)).symm.trans
      ((⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩ : _ ↔ _).trans
        (nonempty_algEquiv_matrix_completion_iff (a := c) (b := d)))
    simpa only [hw, forall_true_left, not_iff_not] using hsplit
  · by_cases hw : w.IsReal
    · -- The completion at a real place is `ℝ`, so the statement over `ℝ` can be extended to it.
      have hcoe := Completion.ofReal_embedding_of_isReal hw
      exact nonempty_algEquiv_map (Completion.ofReal w) (hcoe _) (map_zero _) (hcoe _) (hcoe _)
        (map_zero _) (hcoe _) (nonempty_algEquiv_realPlace_iff (w := ⟨w, hw⟩).2 (h hw))
    · obtain ⟨f⟩ := nonempty_algEquiv_matrix_completion_iff (a := a) (b := b) (w := w).2
        fun h' ↦ absurd h' hw
      obtain ⟨g⟩ := nonempty_algEquiv_matrix_completion_iff (a := c) (b := d) (w := w).2
        fun h' ↦ absurd h' hw
      exact ⟨f.trans g.symm⟩

/-! ### The global classification -/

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
  · obtain ⟨e⟩ := nonempty_algEquiv_adicCompletion_iff.mpr (hf v)
    exact ((equivalent_atFinitePlace_normForm (a : F) b v).trans
      ⟨_root_.QuaternionAlgebra.normFormIsometryEquivOfAlgEquiv
        (isUnit_iff_ne_zero.mpr two_ne_zero).isRegular e⟩).trans
      (equivalent_atFinitePlace_normForm (c : F) d v).symm
  · obtain ⟨e⟩ := nonempty_algEquiv_realPlace_iff.mpr (hr w)
    exact ((equivalent_atRealPlace_normForm (a : F) b w).trans
      ⟨_root_.QuaternionAlgebra.normFormIsometryEquivOfAlgEquiv
        (isUnit_iff_ne_zero.mpr two_ne_zero).isRegular e⟩).trans
      (equivalent_atRealPlace_normForm (c : F) d w).symm

/-- **Quaternion algebras over a number field are determined by their ramified places.** The
quaternion algebras `ℍ[F,a,b]` and `ℍ[F,c,d]` are isomorphic over `F` if and only if their finite
sets of ramified finite places and of ramified real places agree. -/
theorem nonempty_algEquiv_iff_ramifiedPlaces_eq :
    Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] ℍ[F,(c : F),(d : F)]) ↔
      ramifiedFinitePlaces a b = ramifiedFinitePlaces c d ∧
        ramifiedRealPlaces a b = ramifiedRealPlaces c d := by
  simp only [nonempty_algEquiv_iff_forall_isRamifiedAt_iff, Finset.ext_iff,
    mem_ramifiedFinitePlaces, mem_ramifiedRealPlaces]

/-- **A quaternion algebra over a number field which is not ramified anywhere is split.** The
quaternion algebra `ℍ[F,a,b]` is isomorphic to `M₂(F)` if and only if it is ramified at no finite
and at no real place. -/
theorem nonempty_algEquiv_matrix_iff_forall_not_isRamifiedAt :
    Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔
      (∀ v : HeightOneSpectrum (𝓞 F), ¬IsRamifiedAt a b v) ∧
        ∀ w : {w : InfinitePlace F // w.IsReal}, ¬IsRamifiedAtReal a b w := by
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨e⟩ : Nonempty (ℍ[F,((1 : Fˣ) : F),((1 : Fˣ) : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
    (hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix _ _).1 (hilbertSymbol_one_left 1)
  have h : Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔
      Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] ℍ[F,((1 : Fˣ) : F),((1 : Fˣ) : F)]) :=
    ⟨fun ⟨f⟩ ↦ ⟨f.trans e.symm⟩, fun ⟨f⟩ ↦ ⟨f.trans e⟩⟩
  rw [h, nonempty_algEquiv_iff_forall_isRamifiedAt_iff]
  simp [isRamifiedAt_def (a := 1), isRamifiedAtReal_def (a := 1)]

end TauCeti.QuaternionAlgebra
