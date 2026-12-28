/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
public import TauCeti.NumberTheory.NumberField.PlacesOver.Place
public import TauCeti.NumberTheory.Supernatural

/-!
# Local degrees in algebraic extensions of the rationals

The absolute local degree of a finite place is the supernatural least common multiple of the
local degrees at its restrictions to number fields. This retains the multiplicities of all
prime factors even when the local degree is infinite. At each finite level,
`AbsoluteValue.Place.finitePlaceEquiv` transports the restricted place to a
`NumberField.FinitePlace`, whose `NumberField.FinitePlace.localDegree` over ℚ is the
product of ramification index and residue degree.

* `AbsoluteValue.Place.localDegree_eq_ofNat_localDegree_finitePlaceEquiv` recovers this
  product on a number field.
* `AbsoluteValue.Place.isNatural_localDegree_iff` characterises finiteness by stabilisation
  over the directed system of number subfields.
-/

public section

open NumberField
open TauCeti (Supernatural)
open TauCeti.IntermediateField (FiniteSubextension)

namespace AbsoluteValue.Place

variable {L : Type*} [Field L] [CharZero L] (w : Place L) (hw : IsNonarchimedean w.val)

/-- The positive local degree at the restriction of a finite place to a number subfield. -/
noncomputable def localDegreeAt (E : FiniteSubextension ℚ L) : ℕ+ :=
  letI := E.property
  letI := NumberField.of_module_finite ℚ E.val
  let v := finitePlaceEquiv E.val ⟨w.under E.val, isNonarchimedean_under_of_liesOver _ hw⟩
  ⟨v.localDegree ℚ, v.localDegree_pos⟩

/-- At a finite level the degree is the usual local degree over ℚ. -/
@[simp]
theorem val_localDegreeAt (E : FiniteSubextension ℚ L) :
    letI := E.property
    letI := NumberField.of_module_finite ℚ E.val
    (w.localDegreeAt hw E : ℕ) =
      (finitePlaceEquiv E.val ⟨w.under E.val,
        isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ :=
  (rfl)

/-- The supernatural absolute local degree of a finite place, computed on the algebraic
part of the field over ℚ. -/
noncomputable def localDegree : Supernatural :=
  ⨆ E : FiniteSubextension ℚ L, Supernatural.ofNat (w.localDegreeAt hw E)

/-- The local degree is the least common multiple over all number subfields. -/
theorem localDegree_def :
    w.localDegree hw = ⨆ E : FiniteSubextension ℚ L, Supernatural.ofNat (w.localDegreeAt hw E) :=
  (rfl)

/-- The exponent of a prime in the local degree is the supremum of the corresponding
valuations of the finite-level degrees. -/
@[simp]
theorem localDegree_apply (ℓ : Nat.Primes) :
    w.localDegree hw ℓ =
      ⨆ E : FiniteSubextension ℚ L, (padicValNat ℓ (w.localDegreeAt hw E) : ℕ∞) := by
  simp [localDegree_def]

/-- If `E` is contained in `F`, the local degree at `E` divides the local degree at `F`. -/
theorem localDegreeAt_dvd_of_le {E F : FiniteSubextension ℚ L} (h : E ≤ F) :
    w.localDegreeAt hw E ∣ w.localDegreeAt hw F := by
  have := E.property
  have := F.property
  have := NumberField.of_module_finite ℚ E.val
  have := NumberField.of_module_finite ℚ F.val
  let := (IntermediateField.inclusion (E := E.val) (F := F.val) h).toAlgebra
  have hEF : E.val.toSubalgebra ≤ F.val.toSubalgebra := h
  have : IsScalarTower E.val F.val L := Subalgebra.inclusion.isScalarTower_right hEF L
  rw [PNat.dvd_iff, val_localDegreeAt, val_localDegreeAt]
  exact w.localDegree_finitePlaceEquiv_under_dvd E.val F.val hw

/-- The finite-level degrees are monotone in the divisibility order. -/
theorem monotone_ofNat_localDegreeAt :
    Monotone (fun E ↦ Supernatural.ofNat (w.localDegreeAt hw E)) :=
  fun _ _ h ↦ Supernatural.ofNat_le_ofNat_iff.mpr (w.localDegreeAt_dvd_of_le hw h)

/-- A supernatural number bounds the local degree if and only if it bounds every
finite-level degree. -/
theorem localDegree_le_iff {n : Supernatural} :
    w.localDegree hw ≤ n ↔ ∀ E, Supernatural.ofNat (w.localDegreeAt hw E) ≤ n := by
  rw [localDegree_def, iSup_le_iff]

/-- Each finite-level degree divides the absolute local degree. -/
theorem ofNat_localDegreeAt_le (E : FiniteSubextension ℚ L) :
    Supernatural.ofNat (w.localDegreeAt hw E) ≤ w.localDegree hw := by
  rw [localDegree_def]
  exact le_iSup (fun F ↦ Supernatural.ofNat (w.localDegreeAt hw F)) E

/-- A positive integer divides the local degree if and only if it divides the local degree
at some finite level. -/
theorem ofNat_le_localDegree_iff (n : ℕ+) :
    Supernatural.ofNat n ≤ w.localDegree hw ↔
      ∃ E : FiniteSubextension ℚ L, n ∣ w.localDegreeAt hw E := by
  rw [localDegree_def, (Supernatural.isNatural_ofNat n).le_iSup_iff
    (w.monotone_ofNat_localDegreeAt hw).directed_le]
  simp only [Supernatural.ofNat_le_ofNat_iff]

/-- The local degree is finite exactly when it is attained by every sufficiently large
number subfield. -/
theorem isNatural_localDegree_iff :
    (w.localDegree hw).IsNatural ↔ ∃ E : FiniteSubextension ℚ L,
      ∀ F ≥ E, Supernatural.ofNat (w.localDegreeAt hw F) = w.localDegree hw := by
  rw [Supernatural.isNatural_def]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨E, hE⟩ := (w.ofNat_le_localDegree_iff hw n).mp hn.le
    refine ⟨E, fun F hF ↦ (w.ofNat_localDegreeAt_le hw F).antisymm ?_⟩
    rw [← hn, Supernatural.ofNat_le_ofNat_iff]
    exact hE.trans (w.localDegreeAt_dvd_of_le hw hF)
  · rintro ⟨E, hE⟩
    exact ⟨_, hE E le_rfl⟩

/-- The degree at a number field embedded in the ambient field divides the absolute
local degree. The number field can live in a different universe. -/
theorem ofNat_localDegree_finitePlaceEquiv_under_le (K : Type*) [Field K] [NumberField K]
    [Algebra K L] (hw : IsNonarchimedean w.val) :
    Supernatural.ofNat
      ⟨(finitePlaceEquiv K ⟨w.under K, isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ,
        FinitePlace.localDegree_pos _⟩ ≤ w.localDegree hw := by
  let f := IsScalarTower.toAlgHom ℚ K L
  have := NumberField.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv
  let := f.equivFieldRange.toAlgHom.toAlgebra
  have : IsScalarTower K f.fieldRange L :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (f.equivFieldRange_apply_coe x).symm
  apply le_trans _ (w.ofNat_localDegreeAt_le hw ⟨f.fieldRange, inferInstance⟩)
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  rw [val_localDegreeAt]
  exact w.localDegree_finitePlaceEquiv_under_dvd K f.fieldRange hw

/-- Restriction to a subfield can only decrease the local degree for divisibility. -/
theorem localDegree_under_le (K : Type*) [Field K] [CharZero K] [Algebra K L]
    (hw : IsNonarchimedean w.val) :
    (w.under K).localDegree (isNonarchimedean_under_of_liesOver _ hw) ≤ w.localDegree hw := by
  rw [localDegree_le_iff]
  intro E
  have := E.property
  have := NumberField.of_module_finite ℚ E.val
  apply le_trans _ (w.ofNat_localDegree_finitePlaceEquiv_under_le E.val hw)
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  rw [val_localDegreeAt]
  simp only [under_under, PNat.mk_coe, dvd_refl]

/-- On a number field the supernatural local degree recovers the ordinary local degree. -/
@[simp high]
theorem localDegree_eq_ofNat_localDegree_finitePlaceEquiv {K : Type*} [Field K] [NumberField K]
    (v : Place K) (hv : IsNonarchimedean v.val) :
    v.localDegree hv = Supernatural.ofNat
      ⟨(finitePlaceEquiv K ⟨v, hv⟩).localDegree ℚ, FinitePlace.localDegree_pos _⟩ := by
  refine le_antisymm ?_ (by simpa only [under_self] using
    v.ofNat_localDegree_finitePlaceEquiv_under_le K hv)
  rw [localDegree_le_iff]
  intro E
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  rw [val_localDegreeAt]
  simp only [PNat.mk_coe]
  simpa only [under_self] using v.localDegree_finitePlaceEquiv_under_dvd E.val K hv

/-- On a number field the exponent at ℓ is the valuation of the ordinary local degree. -/
-- Evaluate before the number-field comparison introduces a positive-integer constructor.
@[simp↓ high]
theorem localDegree_apply_eq_padicValNat_localDegree_finitePlaceEquiv {K : Type*} [Field K]
    [NumberField K] (v : Place K) (hv : IsNonarchimedean v.val) (ℓ : Nat.Primes) :
    v.localDegree hv ℓ = (padicValNat ℓ ((finitePlaceEquiv K ⟨v, hv⟩).localDegree ℚ) : ℕ∞) := by
  rw [localDegree_eq_ofNat_localDegree_finitePlaceEquiv]
  exact Supernatural.ofNat_apply _ _

/-- Every finite place of ℚ has absolute local degree one. -/
@[simp high + 1]
theorem localDegree_rat (v : Place ℚ) (hv : IsNonarchimedean v.val) : v.localDegree hv = 1 := by
  rw [localDegree_eq_ofNat_localDegree_finitePlaceEquiv, ← Supernatural.ofNat_one]
  apply congrArg Supernatural.ofNat
  exact Subtype.ext (FinitePlace.localDegree_self _)

end AbsoluteValue.Place
