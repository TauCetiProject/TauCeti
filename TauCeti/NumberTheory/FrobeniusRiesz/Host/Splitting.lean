/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
public import TauCeti.NumberTheory.FrobeniusRiesz.SmallPrimeSplitting
import TauCeti.Data.ZMod.OrderOf
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.FrobeniusRiesz.AuxiliaryPrimeSplitting
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Quadratic.Galois
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Field
import TauCeti.NumberTheory.NumberField.CMField.Extension

/-!
# Splitting in dyadic hosts over their maximal real subfields

The second auxiliary prime `d` ramifies in the imaginary quadratic subfield of
an admissible host, so splitting over the maximal real subfield does not follow
from that quadratic field. Instead it follows from the real dyadic layer once
that layer detects the first nonzero binary digit of `d + 1`. At the other small
primes one can use the quadratic subfield directly.

The cyclic host splitting argument is that of Levent Alpöge's
`UpperTheory.Top.IsChiField` in [`ExistsPageN.lean`][source], with the layer
threshold expressed in terms of the two-adic valuation of `d + 1`.

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean
-/

public section

open IntermediateField IsCyclotomicExtension.Rat NumberField Module
open scoped NumberField

namespace TauCeti.FrobeniusRiesz

open Multiquadratic

/-- An auxiliary prime `p ≡ 3 mod 4` supplies an imaginary quadratic subfield of
discriminant `-p` in a dyadic host. -/
theorem exists_quadraticSubfield_dyadicHost {N n : ℕ} [NeZero N] {L : Type*} [Field L]
    [NumberField L] [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L) (Q : Finset ℕ)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : Q, (p : ℕ) ∣ N)
    (p : Q) (hp : p.val.Prime) (hp₄ : p.val % 4 = 3) :
    ∃ K : IntermediateField ℚ L, K ≤ dyadicHost M Q h₂ hQ ∧
      finrank ℚ K = 2 ∧ discr K = -(p.val : ℤ) := by
  have hodd : Odd p.val := Nat.odd_iff.mpr (by omega)
  have hD := isPrimeDiscriminant_oddPrimeDiscriminant hp hodd
  obtain ⟨r, -, hr⟩ := exists_mem_sq_eq_of_isPrimeDiscriminant (NeZero.pos N)
    (IsCyclotomicExtension.zeta_spec N ℚ L) (mem_adjoin_simple_self ℚ _) hD
    (by simpa using hQ p)
  refine ⟨ℚ⟮r⟯, adjoin_simple_le_iff.2 ?_, ?_, ?_⟩
  · apply (mem_dyadicHost_iff M Q h₂ hQ).2
    intro u hu
    let : Fact p.val.Prime := ⟨hp⟩
    have hfix := (mem_fixingSubgroup_adjoin_sqrt_oddPrimeDiscriminant_iff hodd (hQ p) hr
      ((galEquivZMod N L).symm u)).2 (by simpa only [MulEquiv.apply_symm_apply] using
        ((mem_dyadicHostSubgroup_iff M Q h₂ hQ u).mp hu).2.2 p)
    rw [IntermediateField.mem_fixingSubgroup_iff] at hfix
    exact hfix r (mem_adjoin_simple_self ℚ r)
  · apply TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
      (a := -(p.val : ℚ))
    · simpa [oddPrimeDiscriminant_of_mod_four_eq_three hp₄] using hr
    · exact not_isSquare_of_neg (neg_neg_of_pos (by exact_mod_cast hp.pos))
  · rw [← oddPrimeDiscriminant_of_mod_four_eq_three hp₄]
    exact discr_adjoin_singleton_eq_primeDiscriminant hD
      (by simpa [primeDiscriminantRadicand_oddPrimeDiscriminant hodd] using hr)

/-- A dyadic host with an auxiliary prime is CM: it is a subfield of a cyclotomic CM field
and contains an imaginary quadratic field. -/
theorem isCMField_dyadicHost {N n : ℕ} [NeZero N] {L : Type*} [Field L]
    [NumberField L] [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L) (Q : Finset ℕ)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : Q, (p : ℕ) ∣ N)
    (p : Q) (hp : p.val.Prime) (hp₄ : p.val % 4 = 3) :
    IsCMField (dyadicHost M Q h₂ hQ) := by
  obtain ⟨K, hKE, hK, hD⟩ := exists_quadraticSubfield_dyadicHost M Q h₂ hQ p hp hp₄
  let : Algebra K (dyadicHost M Q h₂ hQ) := (IntermediateField.inclusion hKE).toAlgebra
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero
    (hD ▸ neg_neg_of_pos (by exact_mod_cast hp.pos)) hK
  have : IsTotallyComplex (dyadicHost M Q h₂ hQ) := isTotallyComplex_of_algebra K _
  have h₄ : 4 ∣ N := (pow_dvd_pow 2 (show 2 ≤ n + 2 by omega)).trans h₂
  let : IsCMField L := IsCyclotomicExtension.isCMField (n := N) ℚ L
    (lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_of_dvd (NeZero.pos N) h₄))
  exact IsCMField.of_algebra _ L

end TauCeti.FrobeniusRiesz

namespace TauCeti.IsAdmissibleAuxiliaryPair

open FrobeniusRiesz

variable {B : ℝ} {a q d : ℕ}

private theorem ncard_primesOver_dyadicHost_at_d (h : IsAdmissibleAuxiliaryPair B a q d)
    {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L) (h₂ : 2 ^ (n + 2) ∣ N)
    (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    (hn : multiplicity 2 (d + 1) ≤ n + 1)
    [IsCMField (dyadicHost M {q, d} h₂ hQ)]
    (w : Ideal (𝓞 (maximalRealSubfield (dyadicHost M {q, d} h₂ hQ))))
    (hw : w ∈ (Ideal.span {(d : ℤ)}).primesOver _) :
    (w.primesOver (𝓞 (dyadicHost M {q, d} h₂ hQ))).ncard = 2 := by
  let E := dyadicHost M {q, d} h₂ hQ
  let s := multiplicity 2 (d + 1)
  let m := (2 : ℕ) ^ (s + 1)
  let : Fact q.Prime := ⟨h.q_prime⟩
  have hqN := hQ ⟨q, by simp⟩
  have hm₂ : m ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (by dsimp [s]; omega)
  have hm := Nat.dvd_ordCompl_of_dvd_not_dvd (hm₂.trans h₂) fun hd ↦
    h.d_ne_two ((Nat.dvd_prime Nat.prime_two).mp (h.d_prime.dvd_of_dvd_pow hd)
      |>.resolve_left h.d_prime.ne_one)
  have hd₄ : d % 4 = 3 := by have := h.d_mod_eight; omega
  have hs : 3 ≤ s := h.three_le_d_multiplicity
  have hord : orderOf (d : ZMod m) = 2 := by
    rw [ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three hd₄ (by omega : 2 ≤ s + 1)]
    have he : s + 1 - s = 1 := by omega
    rw [he, max_self, pow_one]
  have hnot₁ : (d : ZMod m) ≠ 1 := fun hd ↦ by simp [hd] at hord
  have hnegone (k : ℕ) : (d : ZMod k) = -1 ↔ k ∣ d + 1 := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hnot₂ : (d : ZMod m) ≠ -1 := fun hh ↦ (Nat.not_succ_le_self s) <|
    (Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.succ_ne_zero d)).mp ((hnegone m).mp hh)
  have hchar : quadraticChar (ZMod q) (d : ZMod q) = -1 := by
    rw [(hnegone q).mpr h.q_dvd]
    simpa only [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff, not_not]
      using h.q_mod_four
  have : w.IsPrime := hw.1
  have : w.LiesOver (Ideal.span {(d : ℤ)}) := hw.2
  obtain ⟨P, hP, hPw⟩ := (inferInstance : Nonempty (w.primesOver (𝓞 E))).some
  have : P.IsPrime := hP
  have : P.LiesOver w := hPw
  have : P.LiesOver (Ideal.span {(d : ℤ)}) := Ideal.LiesOver.trans P w _
  have hsplit := P.ncard_primesOver_eq_two_of_auxiliary_congruences h.d_prime hqN hm
    h.q_mod_four hchar (hord ▸ pow_orderOf_eq_one _) hnot₁ hnot₂
  have hmem {σ : Gal(L/ℚ)} (hσ : σ ∈ E.fixingSubgroup) :
      galEquivZMod N L σ ∈ dyadicHostSubgroup M {q, d} h₂ hQ := by
    simpa only [E, fixingSubgroup_dyadicHost, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] using hσ
  refine (P.over_def w) ▸ hsplit (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
  · have hsquare := ((mem_dyadicHostSubgroup_iff M {q, d} h₂ hQ _).mp (hmem hσ)).2.2
    exact (quadraticChar_one_iff_isSquare (Units.ne_zero _)).mpr
      ((hsquare ⟨q, by simp⟩).map (Units.coeHom (ZMod q)))
  · have hsign := ((mem_dyadicHostSubgroup_iff M {q, d} h₂ hQ _).mp (hmem hσ)).2.1
    rw [← ZMod.unitsMap_comp hm₂ h₂, MonoidHom.comp_apply]
    rcases hsign with h₁ | h₂'
    · exact Or.inl (by simp [h₁])
    · exact Or.inr (by simp [h₂', ZMod.unitsMap_val, ZMod.cast_neg hm₂, ZMod.cast_one hm₂])

/-- In the dyadic host of an admissible pair, every place of the maximal real subfield
above `d`, `q`, `2`, or a prime at most `B` splits. The bound `v₂(d + 1) ≤ n + 1` applies
only to the exceptional prime `d`. No exact formula for the ambient level is required. -/
theorem ncard_primesOver_dyadicHost_eq_two (h : IsAdmissibleAuxiliaryPair B a q d)
    {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] (M : IntermediateField ℚ L) (h₂ : 2 ^ (n + 2) ∣ N)
    (hQ : ∀ p : ({q, d} : Finset ℕ), (p : ℕ) ∣ N)
    {p : ℕ} (hp : p ≠ 0)
    (hsmall : (p = d ∧ multiplicity 2 (d + 1) ≤ n + 1) ∨ p = 2 ∨ p = q ∨ (p : ℝ) ≤ B)
    {w : Ideal (𝓞 (maximalRealSubfield (dyadicHost M {q, d} h₂ hQ)))}
    (hw : w ∈ (Ideal.span {(p : ℤ)}).primesOver _) :
    (w.primesOver (𝓞 (dyadicHost M {q, d} h₂ hQ))).ncard = 2 := by
  have hd₄ : d % 4 = 3 := by have := h.d_mod_eight; omega
  let v : ({q, d} : Finset ℕ) := ⟨d, by simp⟩
  let := isCMField_dyadicHost M {q, d} h₂ hQ v h.d_prime hd₄
  rcases hsmall with ⟨rfl, hn⟩ | hsmall
  · exact h.ncard_primesOver_dyadicHost_at_d M h₂ hQ hn w hw
  · obtain ⟨K, hKE, hK, hD⟩ :=
      exists_quadraticSubfield_dyadicHost M {q, d} h₂ hQ v h.d_prime hd₄
    let : Algebra K (dyadicHost M {q, d} h₂ hQ) := (IntermediateField.inclusion hKE).toAlgebra
    exact h.ncard_primesOver_eq_two_of_small_prime hK hD hp hsmall hw

end TauCeti.IsAdmissibleAuxiliaryPair
