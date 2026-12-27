/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.NumberTheory.NumberField.PlacesOver.Place
public import TauCeti.NumberTheory.Supernatural.Directed
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Local degrees in algebraic extensions of the rationals

The absolute local degree of a finite place is the supernatural least common multiple of the
local degrees at its restrictions to number fields. This retains the multiplicities of all
prime factors even when the local degree is infinite. We use the normalisation on ℚ of
`AbsoluteValue.Place` for restriction and `NumberField.FinitePlace.localDegree` for the
finite-level products of ramification index and residue degree.

* `AbsoluteValue.Place.localDegree_eq_finrank_padic` identifies the number field case with
  the degree of the completion over the corresponding field of p-adic numbers.
* `AbsoluteValue.Place.isNatural_localDegree_iff` characterises finiteness by stabilisation
  over the directed system of number subfields.
* By `IsCyclotomicExtension.eventually_pow_dvd_ramificationIdx_mul_inertiaDeg`, containing
  the roots of unity of all powers of a prime forces its exponent to be infinite at every
  finite place. In particular, for an algebraic closure of ℚ use
  `w.localDegree_eq_top_of_hasEnoughRootsOfUnity (fun _ _ ↦ inferInstance) hw`.
-/

public section

open AbsoluteValue NumberField
open TauCeti (Supernatural)
open TauCeti.IntermediateField (FiniteSubextension)

namespace NumberField.FinitePlace

variable {L : Type*} [Field L] [NumberField L]

/-- Passage to the normalised place commutes with restriction to a number field. -/
@[simp]
theorem toPlace_under (K : Type*) [Field K] [NumberField K] [Algebra K L] (w : FinitePlace L) :
    (w.under K).toPlace = w.toPlace.under K := by
  apply Place.eq_of_isEquiv
  apply (w.under K).isEquiv_toPlace.symm.trans
  rw [Place.val_under, ← AbsoluteValue.LiesOver.under_eq (w.relativeAbsValue K) (w.under K).val]
  have h := (w.isEquiv_relativeAbsValue (K := K)).symm.trans w.isEquiv_toPlace
  exact AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun x ↦ by
    rw [AbsoluteValue.under_apply, AbsoluteValue.under_apply]
    exact h.lt_one_iff

/-- Local degrees multiply in a tower of number fields. -/
theorem localDegree_tower (k K : Type*) [Field k] [Field K] [NumberField K]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (w : FinitePlace L) :
    w.localDegree k = (w.under K).localDegree k * w.localDegree K := by
  have : w.maximalIdeal.asIdeal.LiesOver (w.under K).maximalIdeal.asIdeal :=
    inferInstanceAs (w.LiesOver (w.under K))
  rw [localDegree_def, Ideal.ramificationIdx_tower (w.under K).maximalIdeal.asIdeal,
    Ideal.inertiaDeg_tower (w.under K).maximalIdeal.asIdeal, mul_mul_mul_comm,
    localDegree_def, localDegree_def]

end NumberField.FinitePlace

namespace AbsoluteValue.Place

universe u

variable {L : Type u} [Field L] [CharZero L] (w : Place L) (hw : IsNonarchimedean w.val)

/-- A finite place lies over a unique rational prime. By `AbsoluteValue.under_under`,
this prime is unchanged by restriction to any subfield. -/
theorem existsUnique_under_eq_padic (hw : IsNonarchimedean w.val) :
    ∃! p : ℕ, ∃ _ : Fact p.Prime, w.val.under ℚ = Rat.AbsoluteValue.padic p := by
  obtain ⟨p, hp, h⟩ := w.isNonarchimedean_iff.mp hw
  refine ⟨p, ⟨hp, h⟩, ?_⟩
  rintro q ⟨hq, hq'⟩
  exact (Rat.AbsoluteValue.equiv_padic_of_bounded
    (Rat.AbsoluteValue.IsStandard.padic p).isNontrivial
    fun n ↦ by exact_mod_cast Rat.AbsoluteValue.padic_le_one p n).unique
      ⟨hq, by rw [← h, hq']; exact .rfl⟩ ⟨hp, .rfl⟩

/-- Restricting a finite place and passing to its norm-normalised representative commute. -/
@[simp]
theorem under_finitePlaceEquiv {F : Type*} [Field F] [NumberField F]
    (K : Type*) [Field K] [NumberField K] [Algebra K F]
    (v : {v : Place F // IsNonarchimedean v.val}) :
    (finitePlaceEquiv F v).under K =
      finitePlaceEquiv K ⟨v.val.under K, isNonarchimedean_under_of_liesOver _ v.property⟩ := by
  apply FinitePlace.toPlace_injective
  simp

/-- The positive local degree at the restriction of a finite place to a number subfield. -/
noncomputable def localDegreeAt (E : FiniteSubextension ℚ L) : ℕ+ :=
  letI := E.property
  letI := NumberField.of_module_finite ℚ E.val
  let v := finitePlaceEquiv E.val ⟨w.under E.val, isNonarchimedean_under_of_liesOver _ hw⟩
  ⟨v.localDegree ℚ, v.localDegree_pos⟩

/-- At a finite level the degree is the usual local degree over ℚ. -/
@[simp]
theorem localDegreeAt_eq (E : IntermediateField ℚ L) [NumberField E] :
    (w.localDegreeAt hw ⟨E, inferInstance⟩ : ℕ) =
      (finitePlaceEquiv E ⟨w.under E, isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ :=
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
theorem localDegree_apply (ℓ : Nat.Primes) :
    w.localDegree hw ℓ =
      ⨆ E : FiniteSubextension ℚ L, (padicValNat ℓ (w.localDegreeAt hw E) : ℕ∞) := by
  simp [localDegree_def]

/-- Absolute local degrees of number fields increase for divisibility in towers. -/
theorem localDegree_finitePlaceEquiv_under_dvd (K F : Type*) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] (hw : IsNonarchimedean w.val) :
    (finitePlaceEquiv K ⟨w.under K, isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ ∣
      (finitePlaceEquiv F ⟨w.under F, isNonarchimedean_under_of_liesOver _ hw⟩).localDegree ℚ := by
  rw [FinitePlace.localDegree_tower ℚ K (L := F), under_finitePlaceEquiv]
  simp only [under_under]
  exact dvd_mul_right _ _

/-- Finite-level degrees form a directed system for divisibility. -/
theorem localDegreeAt_dvd_of_le {E F : FiniteSubextension ℚ L} (h : E ≤ F) :
    w.localDegreeAt hw E ∣ w.localDegreeAt hw F := by
  have := E.property
  have := F.property
  have := NumberField.of_module_finite ℚ E.val
  have := NumberField.of_module_finite ℚ F.val
  let := (IntermediateField.inclusion (E := E.val) (F := F.val) h).toAlgebra
  have : IsScalarTower E.val F.val L := IsScalarTower.of_algebraMap_eq fun x ↦
    (IntermediateField.coe_inclusion h x).symm
  rw [PNat.dvd_iff, localDegreeAt_eq, localDegreeAt_eq]
  exact w.localDegree_finitePlaceEquiv_under_dvd E.val F.val hw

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
  have h : Monotone (fun E ↦ Supernatural.ofNat (w.localDegreeAt hw E)) :=
    fun _ _ hEF ↦ Supernatural.ofNat_le_ofNat_iff.mpr (w.localDegreeAt_dvd_of_le hw hEF)
  rw [localDegree_def, (Supernatural.isNatural_ofNat n).le_iSup_iff h.directed_le]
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
  rw [localDegreeAt_eq]
  exact w.localDegree_finitePlaceEquiv_under_dvd K f.fieldRange hw

/-- Restriction to a subfield can only decrease the local degree for divisibility. -/
theorem localDegree_under_le (K : Type*) [Field K] [CharZero K] [Algebra K L]
    (hw : IsNonarchimedean w.val) :
    (w.under K).localDegree (isNonarchimedean_under_of_liesOver _ hw) ≤ w.localDegree hw := by
  rw [localDegree_def]
  refine iSup_le fun E ↦ ?_
  have := E.property
  have := NumberField.of_module_finite ℚ E.val
  apply le_trans _ (w.ofNat_localDegree_finitePlaceEquiv_under_le E.val hw)
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  rw [localDegreeAt_eq]
  simp only [under_under, PNat.mk_coe, dvd_refl]

/-- On a number field the supernatural local degree recovers the ordinary local degree. -/
theorem localDegree_eq_of_numberField {K : Type*} [Field K] [NumberField K]
    (v : Place K) (hv : IsNonarchimedean v.val) :
    v.localDegree hv = Supernatural.ofNat
      ⟨(finitePlaceEquiv K ⟨v, hv⟩).localDegree ℚ, FinitePlace.localDegree_pos _⟩ := by
  refine le_antisymm ?_ (by simpa only [under_self] using
    v.ofNat_localDegree_finitePlaceEquiv_under_le K hv)
  rw [localDegree_def]
  refine iSup_le fun E ↦ ?_
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  rw [localDegreeAt_eq]
  simp only [PNat.mk_coe]
  simpa only [under_self] using v.localDegree_finitePlaceEquiv_under_dvd E.val K hv

section Completion

open Rat.HeightOneSpectrum
open scoped AdicCompletionExtension

variable {K : Type*} [Field K] [NumberField K] (v : Place K) (hv : IsNonarchimedean v.val)
  {p : ℕ} [Fact p.Prime]

/-- The ideal of a finite place lies over the prime of ℚ at `p` exactly when the normalised
absolute value restricts to the `p`-adic absolute value. -/
theorem liesOver_iff_under_eq_padic :
    (finitePlaceEquiv K ⟨v, hv⟩).maximalIdeal.asIdeal.LiesOver
      ((primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal ↔
        v.val.under ℚ = Rat.AbsoluteValue.padic p := by
  let u := finitePlaceEquiv K ⟨v, hv⟩
  have hu : v.val.under ℚ = (u.under ℚ).val := by
    have he := AbsoluteValue.LiesOver.under_eq (u.relativeAbsValue ℚ) (u.under ℚ).val
    rw [← FinitePlace.val_toPlace] at he
    simpa only [u, toPlace_finitePlaceEquiv] using he
  rw [hu, ← Nat.Primes.finitePlace_mk_val_eq_padic ⟨p, Fact.out⟩, Ideal.liesOver_iff]
  have hinj (a b : FinitePlace ℚ) : a.val = b.val ↔ a = b := Subtype.val_inj
  rw [hinj, ← FinitePlace.maximalIdeal_inj, eq_comm]
  simp only [u, FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_under,
    IsDedekindDomain.HeightOneSpectrum.ext_iff, IsDedekindDomain.HeightOneSpectrum.under_asIdeal]

/-- At a place of a number field above `p`, the absolute local degree is the dimension of
the completion over the `p`-adic numbers. -/
theorem localDegree_eq_finrank_padic (hp : v.val.under ℚ = Rat.AbsoluteValue.padic p) :
    let u := (finitePlaceEquiv K ⟨v, hv⟩).maximalIdeal
    have := (v.liesOver_iff_under_eq_padic hv).mpr hp
    letI := u.finitePadicExtensionOfLiesOver p
    v.localDegree hv = Supernatural.ofNat
      ⟨Module.finrank ℚ_[p] (u.adicCompletion K), Module.finrank_pos⟩ := by
  let u := (finitePlaceEquiv K ⟨v, hv⟩).maximalIdeal
  have : Finite (𝓞 K ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
  have := (v.liesOver_iff_under_eq_padic hv).mpr hp
  rw [localDegree_eq_of_numberField]
  apply congrArg Supernatural.ofNat
  apply Subtype.ext
  simp only [FinitePlace.localDegree_def,
    IsDedekindDomain.HeightOneSpectrum.finrank_padic_eq_finrank_adicCompletion,
    IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion]

end Completion

/-- If the field contains the roots of unity of all ℓ-power orders, the exponent of ℓ
in every local degree is infinite. -/
theorem localDegree_apply_eq_top_of_hasEnoughRootsOfUnity (ℓ : Nat.Primes)
    (h : ∀ r : ℕ, HasEnoughRootsOfUnity L ((ℓ : ℕ) ^ r)) (hw : IsNonarchimedean w.val) :
    w.localDegree hw ℓ = ⊤ := by
  let v := finitePlaceEquiv ℚ ⟨w.under ℚ, isNonarchimedean_under_of_liesOver _ hw⟩
  apply top_unique
  rw [← ENat.iSup_natCast]
  refine iSup_le fun j ↦ ?_
  obtain ⟨r, hr⟩ :=
    (IsCyclotomicExtension.eventually_pow_dvd_ramificationIdx_mul_inertiaDeg.{u}
      ℓ.property j v.maximalIdeal).exists
  have : NeZero ((ℓ : ℕ) ^ r) := ⟨pow_ne_zero _ ℓ.property.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := (h r).prim
  let E := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {(ℓ : ℕ) ^ r} ℚ E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.numberField {(ℓ : ℕ) ^ r} ℚ E
  let u := finitePlaceEquiv E ⟨w.under E, isNonarchimedean_under_of_liesOver _ hw⟩
  have huv : u.under ℚ = v := by simp [u, v]
  have : u.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := by
    rw [← huv]
    exact inferInstanceAs (u.LiesOver (u.under ℚ))
  rw [← Supernatural.ofNat_prime_pow_le_iff]
  apply le_trans _ (w.ofNat_localDegree_finitePlaceEquiv_under_le E hw)
  refine Supernatural.ofNat_le_ofNat_iff.mpr (PNat.dvd_iff.mpr ?_)
  simp only [PNat.pow_coe, Nat.Primes.coe_pnat_nat, PNat.mk_coe, FinitePlace.localDegree_def]
  exact hr E u.maximalIdeal.asIdeal

/-- In a field containing all roots of unity, in particular an algebraic closure of ℚ,
the local degree of every finite place has infinite exponent at every prime. -/
theorem localDegree_eq_top_of_hasEnoughRootsOfUnity
    (h : ∀ (n : ℕ) [NeZero n], HasEnoughRootsOfUnity L n) (hw : IsNonarchimedean w.val) :
    w.localDegree hw = ⊤ := by
  ext ℓ
  have : NeZero (ℓ : ℕ) := ⟨ℓ.property.ne_zero⟩
  rw [Supernatural.top_apply]
  exact w.localDegree_apply_eq_top_of_hasEnoughRootsOfUnity ℓ (fun _ ↦ h _) hw

end AbsoluteValue.Place
