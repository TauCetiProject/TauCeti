/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.Frobenius
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Arithmetic Frobenius in the cyclotomic host

At a rational prime not dividing `q₁(s) * d`, the host is unramified, since it is contained in
the rational cyclotomic field of that order. Its arithmetic Frobenius is independent of the
prime above `p`: the Galois group is abelian. The resulting congruence for its powers holds
modulo the rational prime itself, not just modulo a prime of the host above it.

See Neukirch, *Algebraic Number Theory*, Chapter I, §9 for arithmetic Frobenius. The signed
cyclotomic congruence of `New.Parameters.natCast_dvd_pow_sub_galOfPlaceInt_star` in
`New/Derivatives/Field/PrimeDecomposition.lean` of lsernau/grh-lean (`72fead1`) uses this
congruence with the Frobenius written in cyclotomic and quadratic coordinates.
-/

public section

open Ideal NumberField IntermediateField
open scoped NumberField Pointwise

namespace TauCeti.OneSidedBound.Parameters

/-- The cyclotomic host is unramified above every rational prime not dividing its ambient
cyclotomic level `q₁(s) * d`. -/
theorem isUnramifiedAt_hostField (P : Parameters) (s : ℕ) {p : ℕ}
    (hp : ¬ p ∣ P.q₁ s * P.d) (Q : Ideal (𝓞 (P.hostField s))) [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  let m := P.q₁ s * P.d
  have hm : m ≠ 0 := (Nat.mul_pos (P.q₁_pos s) P.prime_d.pos).ne'
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hξ : IsPrimitiveRoot ξ m := Complex.isPrimitiveRoot_exp m hm
  let L := ℚ⟮ξ⟯
  let : IsCyclotomicExtension {m} ℚ L := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField L := IsCyclotomicExtension.numberField {m} ℚ L
  let f : P.hostField s →ₐ[ℚ] L := inclusion (P.hostField_le_cyclotomic s hξ)
  let := f.toAlgebra
  let : IsScalarTower ℚ (P.hostField s) L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  refine TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn
    (S := 𝓞 L) (I := Q.under (𝓞 ℚ)) ?_ Q
  intro W hW hWo
  apply IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem L m
    (p := Q.under (𝓞 ℚ)) _ W
  rw [mem_under, map_natCast]
  simpa only [map_natCast] using
    (Q.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) (m : ℤ)).not.mpr
      (Int.natCast_dvd_natCast.not.mpr hp)

/-- Away from the ambient cyclotomic level, an arithmetic Frobenius at one prime above `p`
is a Frobenius at every prime above `p`. Its `n`th power acts on the full ring of integers
modulo `p` by raising to `p ^ n`. -/
theorem natCast_dvd_pow_sub_frobenius (P : Parameters) (s : ℕ) {p : ℕ}
    (hp : ¬ p ∣ P.q₁ s * P.d) {Q : Ideal (𝓞 (P.hostField s))} [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] {σ : P.hostField s ≃ₐ[ℚ] P.hostField s}
    (hσ : IsArithFrobAt ℤ σ Q) (n : ℕ) (x : 𝓞 (P.hostField s)) :
    (p : 𝓞 (P.hostField s)) ∣ x ^ (p ^ n) - (σ ^ n) • x := by
  have : Q.IsMaximal := ‹Q.IsPrime›.isMaximal hσ.ne_bot
  have : Fact p.Prime := ⟨Q.prime_of_isMaximal_of_liesOver⟩
  refine (TauCeti.NumberField.natCast_dvd_iff_forall_mem_primesOver
    (P.isUnramifiedAt_hostField s hp) _).mpr fun W ⟨hW, hWo⟩ ↦ ?_
  obtain ⟨τ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) Q W
    (P.hostField s ≃ₐ[ℚ] P.hostField s)
  have : IsMulCommutative (P.hostField s ≃ₐ[ℚ] P.hostField s) :=
    IsAbelianGalois.toIsMulCommutative (K := ℚ)
  have hτσ := isMulCommutative_iff.mp ‹IsMulCommutative _› τ σ
  have hconj : τ * σ * τ⁻¹ = σ := by rw [hτσ, mul_assoc, mul_inv_cancel, mul_one]
  have hσ' : IsArithFrobAt ℤ σ (τ • Q) := hconj ▸ hσ.conj τ
  have h := hσ'.mk_pow_smul n x
  rw [Ideal.natCard_quotient_under_of_liesOver (n := p) (τ • Q), ← map_pow] at h
  exact Ideal.Quotient.eq.mp h.symm

/-- Outside the ambient cyclotomic level, the residue-field size is `p` raised to the order
of an arithmetic Frobenius at any prime above `p`. -/
theorem absNorm_eq_pow_orderOf_frobenius (P : Parameters) (s : ℕ) {p : ℕ}
    (hp : ¬ p ∣ P.q₁ s * P.d) {Q : Ideal (𝓞 (P.hostField s))} [Q.IsPrime]
    [Q.LiesOver (span {(p : ℤ)})] {σ : P.hostField s ≃ₐ[ℚ] P.hostField s}
    (hσ : IsArithFrobAt ℤ σ Q) : Ideal.absNorm Q = p ^ orderOf σ := by
  have := P.isUnramifiedAt_hostField s hp Q
  rw [← Q.inertiaDeg_eq_orderOf hσ, ← Ideal.absNorm_pow_inertiaDeg (span {(p : ℤ)}) Q]
  simp

/-- Away from the ambient cyclotomic level, the power map on the integers modulo `p`
lifts to a unique rational automorphism of the host. -/
theorem existsUnique_frobenius_congruence (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ P.q₁ s * P.d) :
    ∃! σ : P.hostField s ≃ₐ[ℚ] P.hostField s,
      ∀ x : 𝓞 (P.hostField s), (p : 𝓞 (P.hostField s)) ∣ x ^ p - σ • x := by
  have : (span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))
  obtain ⟨Q, hQ, hQo⟩ := (inferInstance : Nonempty ((span {(p : ℤ)}).primesOver
    (𝓞 (P.hostField s)))).some
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver Q (p := p)
  have hσ₁ (x : 𝓞 (P.hostField s)) : (p : 𝓞 (P.hostField s)) ∣ x ^ p - σ • x := by
    simpa only [pow_one] using P.natCast_dvd_pow_sub_frobenius s hp hσ 1 x
  refine ⟨σ, hσ₁, fun τ hτ ↦ ?_⟩
  have hτ' : IsArithFrobAt ℤ τ Q := by
    intro x
    rw [MulSemiringAction.toAlgHom_apply, Ideal.natCard_quotient_under_of_liesOver (n := p) Q]
    simpa only [neg_sub] using Q.neg_mem (Q.mem_of_dvd (hτ x) (by
      simpa only [map_natCast] using
        (Ideal.mem_of_liesOver Q (span {(p : ℤ)}) (p : ℤ)).mp (mem_span_singleton_self _)))
  have := P.isUnramifiedAt_hostField s hp Q
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt (by simpa using hτ') (by simpa using hσ)

end TauCeti.OneSidedBound.Parameters
