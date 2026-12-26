/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.Galois.CompatibleRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Basic

/-!
# Compatible radicals of primes over cyclotomic fields

In a cyclotomic field of level `m`, every prime `p` away from `m` has order one at each
prime above it. The valuative criterion
`Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one` therefore applies to every
`X ^ n - p`, even when `n` is divisible by `p`. It follows that any two systems of
compatible roots of `p` are conjugate over the cyclotomic field.

This is the root-choice argument for fractional point counts in Groechenig, Wyss and
Ziegler, *Mirror symmetry for moduli spaces of Higgs bundles via p-adic integration*,
§2.5, proof of Theorem 2.18. Fixing the cyclotomic field keeps the finite character
values unchanged.
-/

public section

open Polynomial NumberField IsDedekindDomain

namespace IsCyclotomicExtension.Rat

variable {m p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [CharZero K]
  [IsCyclotomicExtension {m} ℚ K]

/-- Over a cyclotomic field of level prime to `p`, every positive-degree binomial
`X ^ n - p` is irreducible. -/
theorem irreducible_X_pow_sub_C_of_not_dvd (hm : ¬ p ∣ m) {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X ^ n - C (p : K)) := by
  have : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  have : NeZero m := ⟨fun h ↦ hm (h ▸ dvd_zero _)⟩
  obtain ⟨⟨P, hP, hPp⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(p : ℤ)}) (by simp [hp.out.ne_zero]) P⟩
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  have hord : (w.valuation K).ord (p : K) = 1 := by
    rw [Valuation.ord_eq_iff_valuation_eq_exp_neg _ (by simp [hp.out.ne_zero])]
    have hv := w.intValuation_natCast_eq_exp_neg_ramificationIdx
      (p := p) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simpa [← w.valuation_of_algebraMap (K := K),
      ramificationIdx_eq_of_not_dvd p K w.asIdeal hm] using hv
  exact (w.valuation K).X_pow_sub_C_irreducible_of_gcd_ord_eq_one hn
    (by rw [hord, Int.gcd_one_right])

open TauCeti

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]

/-- A single automorphism over the cyclotomic field transports all compatible roots of
a prime away from its level. There is no restriction on the denominators. -/
theorem exists_algEquiv_compatibleRoots_of_not_dvd (hm : ¬ p ∣ m)
    {s t : compatibleRoots Ωˣ} (hs : (s.val 1 : Ω) = p) (ht : (t.val 1 : Ω) = p) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ n, σ (s.val n) = (t.val n : Ω) := by
  refine (compatibleRoots.exists_algEquiv_iff_forall_isConjRoot
    (K := K) (by rw [hs]; exact isAlgebraic_natCast p)).mpr fun n ↦ ?_
  have hmin (u : compatibleRoots Ωˣ) (hu : (u.val 1 : Ω) = p) :
      minpoly K (u.val n : Ω) = X ^ (n : ℕ) - C (p : K) :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_not_dvd K hm n.ne_zero)
      (by simp [hu]) (monic_X_pow_sub_C _ n.ne_zero)).symm
  exact isConjRoot_def.mpr ((hmin s hs).trans (hmin t ht).symm)

end IsCyclotomicExtension.Rat

namespace TauCeti.compatibleRoots

/-- Any two compatible systems of roots of a prime are related by a field automorphism
fixing every `m`-th root of unity, provided the prime does not divide `m`. In particular
this fixes the values of every character of order dividing `m`. -/
theorem exists_ringEquiv_fixing_rootsOfUnity {Ω : Type*} [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] {m p : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m)
    {s t : compatibleRoots Ωˣ} (hs : (s.val 1 : Ω) = p) (ht : (t.val 1 : Ω) = p) :
    ∃ σ : Ω ≃+* Ω, (∀ z : Ω, z ^ m = 1 → σ z = z) ∧
      ∀ n, σ (s.val n) = (t.val n : Ω) := by
  have : NeZero m := ⟨fun h ↦ hm (h ▸ dvd_zero _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  let K := IntermediateField.adjoin ℚ {z : Ω | z ^ m = 1}
  have := hζ.isCyclotomicExtension_rat_adjoin_nth_roots
  obtain ⟨σ, hσ⟩ := IsCyclotomicExtension.Rat.exists_algEquiv_compatibleRoots_of_not_dvd K hm hs ht
  exact ⟨σ.toRingEquiv, fun z hz ↦ σ.commutes ⟨z, IntermediateField.subset_adjoin ℚ _ hz⟩, hσ⟩

end TauCeti.compatibleRoots
