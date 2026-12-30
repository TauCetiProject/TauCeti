/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Cyclotomic
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
import TauCeti.Order.WellFounded.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Exceptional places for most Frobenii

A sequence of places can be avoided by most Frobenii when the Frobenius elements at its
successive places lie in decreasing closed sets whose intersection has empty interior.
For a number field and a prime `ℓ`, such a sequence can be chosen with distinct places of prime
norm away from `ℓ`. At its `n`-th place the Frobenius elements fix the `ℓ ^ n`-th roots of unity.
Changing a system of polynomials only at these places therefore does not change its attached
representations, by `TauCeti.ContinuousRep.isAttached_congr_of_eqOn_compl` (in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic`) applied to the
range of the sequence.
-/

public section

open Filter IsDedekindDomain NumberField Topology

namespace TauCeti.GaloisRep

variable (F : Type*) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- There is a sequence of Frobenius data at distinct places away from `ℓ` such that at its
`n`-th place every geometric Frobenius is trivial on the `ℓ ^ n`-th roots of unity. Most Frobenius
data have places outside the sequence. -/
theorem exists_cyclotomic_frobenius_sequence :
    ∃ a : ℕ → FrobeniusDatum F, Function.Injective (fun n ↦ (a n).place) ∧
      (∀ n, (ℓ : 𝓞 F) ∉ (a n).place.asIdeal) ∧
      (∀ n (y : FrobeniusDatum F), y.place = (a n).place →
        localCyclotomicCharacter ℓ F y.frob ∈ unitsPrincipal ℓ n) ∧
      ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
        y.place ∉ Set.range (fun n ↦ (a n).place) := by
  let χ := localCyclotomicCharacter ℓ F
  let S n : Set (Field.absoluteGaloisGroup F) := χ ⁻¹' (unitsPrincipal ℓ n : Set ℤ_[ℓ]ˣ)
  have hS n g : g ∈ S n ↔ χ g ∈ unitsPrincipal ℓ n := by
    simp only [S, Set.mem_preimage, SetLike.mem_coe]
  have hχc : Continuous χ := localCyclotomicCharacter_continuous ℓ F
  have hSopen n : IsOpen (S n) := (isOpen_unitsPrincipal ℓ n).preimage hχc
  have hℓ : ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ w.asIdeal :=
    (finite_setOf_mem_asIdeal (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero :
      (ℓ : 𝓞 F) ≠ 0)).eventually_cofinite_notMem
  have : Nonempty (FrobeniusDatum F) := nonempty_of_neBot (mostFrobenii F)
  obtain ⟨a, ha⟩ := exists_forall_of_forall_exists_Iio
    (fun n (prev : Set.Iio n → FrobeniusDatum F) x ↦
      (∀ i, (prev i).place ≠ x.place) ∧ (ℓ : 𝓞 F) ∉ x.place.asIdeal ∧ χ x.frob ∈ unitsPrincipal ℓ n)
    (fun f n _ ↦ by
      have hprev := ((Set.finite_lt_nat n).image (fun i ↦ (f i).place)).eventually_cofinite_notMem
      have hSne : (S n).Nonempty :=
        ⟨1, (hS n 1).mpr (by simpa only [map_one] using (unitsPrincipal ℓ n).one_mem)⟩
      obtain ⟨x, ⟨hxprev, hxℓ⟩, hxS⟩ :=
        (hSopen n).exists_frobeniusDatum_mem hSne (hprev.and hℓ)
      exact ⟨x, (fun i hi ↦ hxprev ⟨i, i.property, hi⟩), hxℓ, (hS n _).mp hxS⟩)
  have hw (n : ℕ) (y : FrobeniusDatum F) (hy : y.place = (a n).place) :
      localCyclotomicCharacter ℓ F y.frob ∈ unitsPrincipal ℓ n := by
    rw [← FrobeniusDatum.localCyclotomicCharacter_frob_eq_of_place_eq (ha n).2.1 hy.symm]
    exact (ha n).2.2
  have hker : (⋂ n, S n) = (χ.ker : Set (Field.absoluteGaloisGroup F)) := by
    ext g
    simp only [Set.mem_iInter, hS, ← Subgroup.mem_iInf, iInf_unitsPrincipal_eq_bot,
      Subgroup.mem_bot, SetLike.mem_coe, MonoidHom.mem_ker]
  have hthin : interior (⋂ n, S n) = ∅ := by
    rw [hker]
    exact interior_ker_localCyclotomicCharacter_eq_empty ℓ F
  refine ⟨a, Function.Injective.of_lt_imp_ne fun i j hij ↦ (ha j).1 ⟨i, hij⟩,
    fun n ↦ (ha n).2.1, hw, ?_⟩
  rw [mostFrobenii_def]
  exact eventually_notMem_range_mostFrobeniiOf
    (fun m n h g hg ↦ (hS m g).mpr (unitsPrincipal_antitone ℓ h ((hS n g).mp hg)))
    (fun n ↦ (isClosed_unitsPrincipal ℓ n).preimage hχc) hthin
    fun n y hy ↦ (hS n _).mpr (hw n y hy)

end TauCeti.GaloisRep
