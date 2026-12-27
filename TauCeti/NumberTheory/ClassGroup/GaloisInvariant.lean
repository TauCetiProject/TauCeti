/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.ClassGroup.Extension
import TauCeti.RingTheory.ClassGroup.Galois

/-!
# Galois-invariant ideal classes of prime-power order

Let `K/F` be a Galois extension of number fields of degree `d`, and let `p` be a prime not
dividing `d`. Extension of ideal classes `i : Cl(F) → Cl(K)` and the relative norm
`N : Cl(K) → Cl(F)` satisfy `N (i y) = y ^ d` (`ClassGroup.relNorm_extendedHom`) and
`i (N c) = ∏_{g ∈ Gal(K/F)} g c` (`ClassGroup.extendedHom_relNorm`), which is `c ^ d` when `c` is
fixed by `Gal(K/F)`; moreover every extended class is fixed by `Gal(K/F)`, as extension commutes
with algebra maps (`ClassGroup.map_comp_extendedHom`). As `d` is prime to `p`, raising to the power
`d` is injective on classes of `p`-power order. So `Cl(K)` has a nontrivial Galois-invariant class
of `p`-power order exactly when `Cl(F)` has a nontrivial class of `p`-power order, that is, when
`p` divides the class number of `F`.

For a CM field `K`, its maximal real subfield `K⁺` and an odd prime `p`, this says that `p` does
not divide the class number of `K⁺` exactly when complex conjugation fixes no nontrivial class of
`p`-power order in `Cl(K)`.

## Main results

* `TauCeti.not_dvd_classNumber_iff_forall_fixed_mem_primaryComponent_eq_one`: for a Galois
  extension `K/F` of degree prime to `p`, the prime `p` does not divide the class number of `F`
  exactly when the trivial class is the only Galois-invariant class of `p`-power order in `Cl(K)`.
* `TauCeti.NumberField.IsCMField.not_dvd_classNumber_maximalRealSubfield_iff`: for a CM field `K`
  and an odd prime `p`, the prime `p` does not divide the class number of `K⁺` exactly when complex
  conjugation fixes no nontrivial class of `p`-power order in `Cl(K)`.
-/

public section

open NumberField

namespace TauCeti

section Galois

variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
  [IsGalois F K] {p : ℕ} [hp : Fact p.Prime]

/-- **Galois-invariant ideal classes of prime-power order.** Let `K/F` be a Galois extension of
number fields whose degree is prime to the prime `p`. Then `p` does not divide the class number of
`F` exactly when the trivial class is the only class of `p`-power order in `Cl(K)` fixed by every
element of `Gal(K/F)`. -/
theorem not_dvd_classNumber_iff_forall_fixed_mem_primaryComponent_eq_one
    (hpK : ¬ p ∣ Module.finrank F K) :
    ¬ p ∣ classNumber F ↔ ∀ c ∈ CommGroup.primaryComponent (ClassGroup (𝓞 K)) p,
      (∀ g : Gal(K/F), classGroupAction Gal(K/F) K g c = c) → c = 1 := by
  have hcard : Nat.card (ClassGroup (𝓞 F)) = classNumber F :=
    (RingEquiv.refl (𝓞 F)).natCard_classGroup_eq_classNumber
  constructor
  · intro hF c hc hfix
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hc
    -- The norm of `c` has `p`-power order dividing the class number of `F`, so it is trivial.
    have hN : ClassGroup.relNorm (𝓞 F) c = 1 := by
      refine (pow_eq_one_iff_of_coprime
        (((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hF).pow_left k)).mp ⟨?_, ?_⟩
      · rw [← map_pow, hk, map_one]
      · rw [← hcard]
        exact pow_card_eq_one'
    -- Extending the norm of `c` gives the product of its conjugates, which is `c ^ [K : F]`.
    have hprod := ClassGroup.extendedHom_relNorm (𝓞 F) Gal(K/F) c
    simp only [← classGroupAction_eq_mulEquiv, hfix, Finset.prod_const, Finset.card_univ, hN,
      map_one] at hprod
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at hprod
    exact (pow_eq_one_iff_of_coprime
      (((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpK).pow_left k)).mp ⟨hk, hprod.symm⟩
  · intro h hF
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := ClassGroup (𝓞 F)) p (by rwa [hcard])
    -- The extension of a class `y` of order `p` is a Galois-invariant class of `p`-power order.
    have hc : ClassGroup.extendedHom (𝓞 F) (𝓞 K) y ∈
        CommGroup.primaryComponent (ClassGroup (𝓞 K)) p :=
      CommGroup.mem_primaryComponent.mpr
        ⟨1, by rw [pow_one, ← map_pow, ← hy, pow_orderOf_eq_one, map_one]⟩
    have hfix (g : Gal(K/F)) : classGroupAction Gal(K/F) K g
        (ClassGroup.extendedHom (𝓞 F) (𝓞 K) y) = ClassGroup.extendedHom (𝓞 F) (𝓞 K) y := by
      -- `g` acts on classes through the `𝓞 F`-algebra automorphism `g'` of `𝓞 K` it induces.
      let g' := MulSemiringAction.toAlgEquiv (𝓞 F) (𝓞 K) g
      rw [classGroupAction_eq_mulEquiv, ClassGroup.mulEquiv_apply]
      exact (DFunLike.congr_fun (ClassGroup.map_congr (g := (g'.toAlgHom : 𝓞 K →+* 𝓞 K)) rfl _
        g'.injective) _).trans
          (DFunLike.congr_fun (ClassGroup.map_comp_extendedHom g'.toAlgHom g'.injective) y)
    -- It is trivial, so `y ^ [K : F]`, its norm, is trivial, and `p` divides `[K : F]`.
    have h1 := congrArg (ClassGroup.relNorm (𝓞 F)) (h _ hc hfix)
    rw [ClassGroup.relNorm_extendedHom, map_one,
      ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K] at h1
    exact hpK (hy ▸ orderOf_dvd_of_pow_eq_one h1)

end Galois

section CMField

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {p : ℕ} [hp : Fact p.Prime]

/-- **Ideal classes fixed by complex conjugation.** Let `K` be a CM field and `p` an odd prime.
Then `p` does not divide the class number of the maximal real subfield of `K` exactly when
complex conjugation fixes no class of `p`-power order in `Cl(K)` other than the trivial class. -/
theorem NumberField.IsCMField.not_dvd_classNumber_maximalRealSubfield_iff (hodd : p ≠ 2) :
    ¬ p ∣ classNumber (maximalRealSubfield K) ↔
      ∀ c ∈ CommGroup.primaryComponent (ClassGroup (𝓞 K)) p,
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K)) c =
          c → c = 1 := by
  -- `Gal(K/K⁺) = {1, c}` acts on ideal classes through complex conjugation `c`.
  have hτ : classGroupAction Gal(K/maximalRealSubfield K) K (IsCMField.complexConj K) =
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K)) := by
    rw [classGroupAction_apply, RingEquiv.classGroupEquiv_def,
      MulSemiringAction.toRingEquiv_algEquiv]
  have hpK : ¬ p ∣ Module.finrank (maximalRealSubfield K) K := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]
    exact fun h ↦ hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  rw [not_dvd_classNumber_iff_forall_fixed_mem_primaryComponent_eq_one hpK]
  refine forall₂_congr fun c _ ↦ imp_congr_left ⟨fun h ↦ by rw [← hτ]; exact h _, fun h g ↦ ?_⟩
  rcases IsCMField.eq_one_or_eq_complexConj g with rfl | rfl
  · rw [map_one, MulAut.one_apply]
  · rw [hτ, h]

end CMField

end TauCeti
