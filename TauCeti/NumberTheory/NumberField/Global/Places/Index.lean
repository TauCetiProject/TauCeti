/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Relrank
public import TauCeti.NumberTheory.NumberField.Global.Places.Admissible
public import TauCeti.NumberTheory.NumberField.LocalGlobal.GaloisLocalDegree
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree

/-!
# The index of a set of places in an extension of number fields

Let `L / K` be an extension of number fields and `S` a finite set of places of `K`.
`Place.degreeIndex L S` is the greatest common divisor of the numbers `[L : K] / [L_w : K_v]`, where
`v` runs through `S` and `w` through the places of `L` over `v`. For a Galois extension this number
depends only on `v`, and it is the number of places over `v`
(`Place.finrank_div_localDegree`). Iakovenko uses the index to describe the classes that are trivial
at every place, with values in the tori of Kottwitz's global gerbs.

The index becomes small in a larger field: each finite Galois extension `K / F` and each finite set
of places have a finite Galois `E / K` and a larger admissible set of places for `E` whose index
divides `[E : K]` (`FiniteGaloisIntermediateField.exists_isAdmissible_degreeIndex_dvd_relfinrank`).

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §10.
* S. Iakovenko, *Representations of the Kottwitz gerbes*, Lemma 10.2, p. 30.
-/

public section

open Filter.TendstoCofinite IsDedekindDomain Module NumberField
open scoped AdicCompletionExtension

namespace TauCeti.GlobalNumberFields.Place

variable {K : Type*} (L : Type*) [Field K] [Field L] [NumberField L] [Algebra K L]

/-- The greatest common divisor of the numbers `[L : K] / [L_w : K_v]` over all places `w` of `L`
whose place `v` of `K` lies in `S`. It is `0` for the empty set. -/
noncomputable def degreeIndex (S : Finset (Place K)) : ℕ :=
  (finite_preimage (under K : Place L → Place K) S.finite_toSet).toFinset.gcd
    fun w ↦ finrank K L / localDegree K w

variable {L}

/-- The divisors of the index are the common divisors of the numbers `[L : K] / [L_w : K_v]`. -/
theorem dvd_degreeIndex_iff {S : Finset (Place K)} {d : ℕ} :
    d ∣ degreeIndex L S ↔ ∀ w : Place L, under K w ∈ S → d ∣ finrank K L / localDegree K w := by
  simp [degreeIndex, Finset.dvd_gcd_iff]

/-- The index divides `[L : K] / [L_w : K_v]` for each place `w` over `S`. -/
theorem degreeIndex_dvd {S : Finset (Place K)} {w : Place L} (hw : under K w ∈ S) :
    degreeIndex L S ∣ finrank K L / localDegree K w :=
  dvd_degreeIndex_iff.mp dvd_rfl w hw

variable (L) in
/-- A larger set of places has a smaller index, in the sense of divisibility. -/
theorem degreeIndex_dvd_of_subset {S T : Finset (Place K)} (h : S ⊆ T) :
    degreeIndex L T ∣ degreeIndex L S :=
  dvd_degreeIndex_iff.mpr fun _ hw ↦ degreeIndex_dvd (h hw)

/-- The index is one if some place of `L` over `S` has the full local degree `[L : K]`. -/
theorem degreeIndex_eq_one {S : Finset (Place K)} {w : Place L} (hw : under K w ∈ S)
    (h : localDegree K w = finrank K L) : degreeIndex L S = 1 := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  have hd := degreeIndex_dvd hw
  rwa [h, Nat.div_self finrank_pos, Nat.dvd_one] at hd

/-- In a Galois extension, the number of places over `v` times the local degree at one of them is
the global degree. -/
theorem ncard_preimage_mul_localDegree [IsGalois K L] (w : Place L) :
    (under K ⁻¹' {under K w} : Set (Place L)).ncard * localDegree K w = finrank K L := by
  classical
  rw [← mapDomain_localDegree K L (under K w), mapDomain_apply,
    Set.ncard_eq_toFinset_card _ (finite_preimage_singleton (under K) (under K w)),
    Finset.sum_const_nat]
  intro v hv
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq (K := K) (v := w) (w := v)
    (by simpa [eq_comm] using hv)
  exact localDegree_smul K σ w

/-- In a Galois extension, `[L : K] / [L_w : K_v]` is the number of places over `v`. -/
theorem finrank_div_localDegree [IsGalois K L] (w : Place L) :
    finrank K L / localDegree K w = (under K ⁻¹' {under K w} : Set (Place L)).ncard := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  have h := ncard_preimage_mul_localDegree (K := K) w
  refine Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero fun h0 ↦ ?_) h.symm
  exact (finrank_pos (R := K) (M := L)).ne (by rw [← h, h0, mul_zero])

end TauCeti.GlobalNumberFields.Place

open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.Place

/-- **The index divides the relative degree in a larger field.** Let `K` be a finite Galois
extension of the number field `F` in an extension `Ω` that has enough roots of unity of every order,
and let `S` be a finite set of places of `F`. There are a finite Galois extension `E` of `F` in `Ω`
that contains `K`, and a finite set `T ⊇ S` of places that is admissible for `E`, such that
`degreeIndex E T` divides `[E : K]`. -/
theorem FiniteGaloisIntermediateField.exists_isAdmissible_degreeIndex_dvd_relfinrank
    {F : Type*} [Field F] [NumberField F] {Ω : Type*} [Field Ω] [Algebra F Ω]
    (K : FiniteGaloisIntermediateField F Ω)
    (hΩ : ∀ (m : ℕ) [NeZero m], HasEnoughRootsOfUnity Ω m) (S : Finset (Place F)) :
    ∃ E ≥ K, ∃ T ⊇ S, IsAdmissible E T ∧
      degreeIndex E T ∣ K.toIntermediateField.relfinrank E.toIntermediateField := by
  classical
  -- Choose `E` so that `[K : F]` divides the local degree at one finite place `v`, and add `v`.
  obtain ⟨v⟩ := (inferInstance : Nonempty (HeightOneSpectrum (𝓞 F)))
  obtain ⟨E, hKE, hE⟩ := K.exists_le_forall_dvd_finrank_adicCompletion hΩ
    (finrank_pos (R := F) (M := K)).ne' {v}
  obtain ⟨T, hST, hT⟩ := exists_isAdmissible_superset E (insert (.inl v) S)
  refine ⟨E, hKE, T, (Finset.subset_insert _ _).trans hST, hT, ?_⟩
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (R := 𝓞 F) (B := 𝓞 E) v
  have := HeightOneSpectrum.under_eq_iff_liesOver.mp hw
  have hwT : under F (.inl w : Place E) ∈ T := by
    rw [under_inl, hw]; exact hST (Finset.mem_insert_self _ _)
  refine (degreeIndex_dvd hwT).trans ?_
  have hd : finrank F K ∣ localDegree F (.inl w : Place E) := by
    have := hE v (Finset.mem_singleton_self v) w
    rw [HeightOneSpectrum.finrank_adicCompletion] at this
    simpa [FinitePlace.localDegree_def, FinitePlace.maximalIdeal_mk] using this
  have hm := IntermediateField.finrank_bot_mul_relfinrank
    (show K.toIntermediateField ≤ E.toIntermediateField from hKE)
  have hn := ncard_preimage_mul_localDegree (K := F) (.inl w : Place E)
  rw [finrank_div_localDegree]
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, Nat.eq_of_mul_eq_mul_left (finrank_pos (R := F) (M := K)) ?_⟩
  rw [hm, ← hn, hc]; ring
