/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.ArtinRepresentation.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Local polynomials of Artin representations

The local polynomial is the reverse characteristic polynomial of arithmetic Frobenius on
inertia invariants. It therefore includes the ramified factors, where the space of invariants
can be smaller than the original representation. Changing the Frobenius lift has no effect on
invariants, and changing the prime above the given finite place conjugates the operator.

See J. W. Cogdell, *On Artin L-functions*, p. 12 (local factors and their properties).
-/

public noncomputable section

open NumberField IsDedekindDomain Polynomial TauCeti.GaloisRep
open scoped Pointwise

namespace TauCeti.ArtinRep

variable {F : Type*} [Field F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

local notation "O" => integralClosure (𝓞 F) (AlgebraicClosure F)

/-- The subspace fixed by inertia at a prime of the integral closure in `F^alg`. -/
abbrev inertiaInvariants (ρ : ArtinRep F V) (Q : Ideal O) : Submodule ℂ V :=
  Representation.invariants ((ρ.toRepresentation.comp (decompositionGroup F Q).subtype).comp
    (Q.inertia (decompositionGroup F Q)).subtype)

/-- The restricted representation has the same fixed vectors as the ambient inertia subgroup. -/
theorem mem_inertiaInvariants_iff (ρ : ArtinRep F V) {Q : Ideal O} {x : V} :
    x ∈ ρ.inertiaInvariants Q ↔ ∀ s ∈ inertiaGroup F Q, ρ.toRepresentation s x = x := by
  constructor
  · intro hx s hs
    exact (Representation.mem_invariants _ _).mp hx
      ⟨⟨s, Q.inertia_le_stabilizer hs⟩, hs⟩
  · intro hx
    exact (Representation.mem_invariants _ _).mpr fun s ↦ hx s.val.val s.property

/-- The Frobenius operator on the inertia invariants at a chosen prime. -/
def frobeniusOnInertiaInvariants (ρ : ArtinRep F V) {Q : Ideal O} [Q.IsPrime]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    Module.End ℂ (ρ.inertiaInvariants Q) :=
  Representation.toInvariants (ρ.toRepresentation.comp (decompositionGroup F Q).subtype)
    (Q.inertia (decompositionGroup F Q)) ⟨σ, hσ.mem_stabilizer⟩

/-- On the underlying vector the restricted Frobenius is the original action. -/
@[simp] theorem coe_frobeniusOnInertiaInvariants_apply (ρ : ArtinRep F V) {Q : Ideal O}
    [Q.IsPrime] {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (x : ρ.inertiaInvariants Q) : (ρ.frobeniusOnInertiaInvariants hσ x : V) =
      ρ.toRepresentation σ x := (rfl)

/-- The Frobenius operator on inertia invariants is independent of the lift at a fixed prime. -/
theorem frobeniusOnInertiaInvariants_eq (ρ : ArtinRep F V) {Q : Ideal O} [Q.IsPrime]
    {σ τ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hτ : IsArithFrobAtIntegralPrime τ Q) :
    ρ.frobeniusOnInertiaInvariants hσ = ρ.frobeniusOnInertiaInvariants hτ := by
  ext x : 1
  apply Subtype.ext
  simp only [coe_frobeniusOnInertiaInvariants_apply]
  have h : ρ.toRepresentation (σ * τ⁻¹) (ρ.toRepresentation τ x) =
      ρ.toRepresentation τ x := by
    simpa only [coe_frobeniusOnInertiaInvariants_apply] using
      (ρ.mem_inertiaInvariants_iff.mp (ρ.frobeniusOnInertiaInvariants hτ x).property)
        _ (hσ.mul_inv_mem_inertia hτ)
  simpa only [← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one] using h

/-- Transport the inertia invariants to a conjugate prime using the representing operator. -/
private theorem map_inertiaInvariants (ρ : ArtinRep F V) (Q : Ideal O)
    (g : Field.absoluteGaloisGroup F) :
    (ρ.inertiaInvariants Q).map (ρ.toRepresentation g) = ρ.inertiaInvariants (g • Q) := by
  ext y
  rw [Submodule.mem_map, mem_inertiaInvariants_iff]
  have hI : inertiaGroup F (g • Q) = (inertiaGroup F Q).map (MulAut.conj g) :=
    Ideal.inertia_smul g Q
  constructor
  · rintro ⟨x, hx, rfl⟩ s hs
    rw [hI] at hs
    obtain ⟨t, ht, he⟩ := Subgroup.mem_map.mp hs
    have he' : g * t * g⁻¹ = s := he
    have h := ρ.mem_inertiaInvariants_iff.mp hx t ht
    rw [← he', ← mul_apply_eq_comp, ← map_mul, mul_assoc (g * t), inv_mul_cancel, mul_one]
    rw [map_mul, mul_apply_eq_comp, h]
  · intro hy
    refine ⟨ρ.toRepresentation g⁻¹ y, ρ.mem_inertiaInvariants_iff.mpr ?_, by
      simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]⟩
    intro t ht
    have h := hy (MulAut.conj g t) (by
      rw [hI]
      exact Subgroup.mem_map.mpr ⟨t, ht, rfl⟩)
    simpa only [MulAut.conj_apply, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
      inv_mul_cancel, one_mul] using congrArg (ρ.toRepresentation g⁻¹) h

/-- Conjugating the prime and the Frobenius lift preserves the characteristic polynomial. -/
private theorem charpoly_frobeniusOnInertiaInvariants_conj (ρ : ArtinRep F V) {Q : Ideal O}
    [Q.IsPrime] {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (g : Field.absoluteGaloisGroup F) :
    (ρ.frobeniusOnInertiaInvariants (hσ.conj g)).charpoly =
      (ρ.frobeniusOnInertiaInvariants hσ).charpoly := by
  let u : LinearMap.GeneralLinearGroup ℂ V := ρ.toRepresentation.toHomUnits g
  let e := u.toLinearEquiv.ofSubmodules _ _ (map_inertiaInvariants ρ Q g)
  rw [← e.charpoly_conj (ρ.frobeniusOnInertiaInvariants hσ)]
  congr 1
  ext x : 1
  obtain ⟨y, rfl⟩ := e.surjective x
  apply Subtype.ext
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, coe_frobeniusOnInertiaInvariants_apply]
  have he (z : ρ.inertiaInvariants Q) : (e z : V) = ρ.toRepresentation g z := rfl
  simp only [he, coe_frobeniusOnInertiaInvariants_apply, ← mul_apply_eq_comp, ← map_mul,
    mul_assoc, inv_mul_cancel, mul_one]

/-- The restricted Frobenius has finite order, since the Artin representation has finite image. -/
theorem isOfFinOrder_frobeniusOnInertiaInvariants (ρ : ArtinRep F V) {Q : Ideal O}
    [Q.IsPrime] {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    IsOfFinOrder (ρ.frobeniusOnInertiaInvariants hσ) := by
  let q : Field.absoluteGaloisGroup F ⧸ ρ.ker := σ
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite q).exists_pow_eq_one
  have hker : σ ^ n ∈ ρ.ker := by
    apply (QuotientGroup.eq_one_iff (σ ^ n)).mp
    simpa only [q, ← QuotientGroup.mk_pow] using hpow
  have h : ρ.toRepresentation (σ ^ n) = 1 := by
    rw [← ρ.ker_toRepresentation, MonoidHom.mem_ker] at hker
    exact hker
  let S := Q.inertia (decompositionGroup F Q)
  let σ' : decompositionGroup F Q := ⟨σ, hσ.mem_stabilizer⟩
  let μ := Representation.toInvariants (ρ.toRepresentation.comp (decompositionGroup F Q).subtype) S
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  -- The restricted operator is the value of the representation `μ` on the same lift.
  change μ σ' ^ n = 1
  rw [← map_pow]
  ext x : 1
  apply Subtype.ext
  exact LinearMap.congr_fun h x

/-- The characteristic roots of the restricted Frobenius are roots of unity. -/
theorem isOfFinOrder_of_isRoot_charpoly_frobeniusOnInertiaInvariants (ρ : ArtinRep F V)
    {Q : Ideal O} [Q.IsPrime] {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobAtIntegralPrime σ Q) {z : ℂ}
    (hz : ((ρ.frobeniusOnInertiaInvariants hσ).charpoly).IsRoot z) : IsOfFinOrder z := by
  let A := ρ.frobeniusOnInertiaInvariants hσ
  obtain ⟨n, hn, hAn⟩ := (ρ.isOfFinOrder_frobeniusOnInertiaInvariants hσ).exists_pow_eq_one
  obtain ⟨x, hx⟩ := ((A.hasEigenvalue_iff_isRoot_charpoly z).mpr hz).exists_hasEigenvector
  have he := hx.pow_apply n
  rw [hAn, one_apply_eq_self] at he
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (smul_left_injective ℂ hx.2)
    (he.symm.trans (one_smul ℂ x).symm)⟩

variable [NumberField F]

/-- There is a prime above a finite place together with an arithmetic Frobenius lift. -/
private theorem exists_prime_frobenius (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (Q : Ideal O) (_hQ : Q.IsPrime), Q.under (𝓞 F) = v.asIdeal ∧
      ∃ σ : Field.absoluteGaloisGroup F, IsArithFrobAtIntegralPrime σ Q := by
  obtain ⟨Q, _, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal O)
    (by simp)
  have : Q.IsPrime := hQ
  refine ⟨Q, hQ, hQv, exists_isArithFrobAtIntegralPrime_of_ne_bot Q ?_⟩
  rintro rfl
  exact v.ne_bot (hQv.symm.trans (Ideal.under_bot _ _))

/-- The Artin local polynomial `det(1 - T Φ | Vᴵ)` at a finite place, with `Φ` arithmetic
Frobenius and `I` inertia. The choices in this definition are eliminated by
`localPolynomial_eq_reverse_charpoly`. -/
def localPolynomial (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) : ℂ[X] := by
  classical
  let Q := (exists_prime_frobenius v).choose
  letI : Q.IsPrime := (exists_prime_frobenius v).choose_spec.choose
  let h := (exists_prime_frobenius v).choose_spec.choose_spec.2
  exact (ρ.frobeniusOnInertiaInvariants h.choose_spec).charpoly.reverse

/-- Compute the local polynomial using any prime above the place and any arithmetic Frobenius
lift at that prime. -/
theorem localPolynomial_eq_reverse_charpoly (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F))
    {Q : Ideal O} [Q.IsPrime] (hQ : Q.under (𝓞 F) = v.asIdeal) {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ρ.localPolynomial v = (ρ.frobeniusOnInertiaInvariants hσ).charpoly.reverse := by
  classical
  unfold localPolynomial
  let P := (exists_prime_frobenius v).choose
  have : P.IsPrime := (exists_prime_frobenius v).choose_spec.choose
  obtain ⟨g, hg⟩ := exists_smul_eq_of_under_eq P Q
    ((exists_prime_frobenius v).choose_spec.choose_spec.1.trans hQ.symm)
  let h := (exists_prime_frobenius v).choose_spec.choose_spec.2
  have hc := charpoly_frobeniusOnInertiaInvariants_conj ρ h.choose_spec g
  obtain rfl := hg
  exact congrArg Polynomial.reverse
    (hc.symm.trans (congrArg LinearMap.charpoly
      (frobeniusOnInertiaInvariants_eq ρ (h.choose_spec.conj g) hσ)))

/-- The Artin local polynomial has constant term one, including at a ramified place. -/
@[simp] theorem localPolynomial_coeff_zero (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) :
    (ρ.localPolynomial v).coeff 0 = 1 := by
  obtain ⟨Q, hQ, hv, σ, hσ⟩ := exists_prime_frobenius v
  have : Q.IsPrime := hQ
  rw [ρ.localPolynomial_eq_reverse_charpoly v hv hσ, coeff_zero_reverse]
  exact (ρ.frobeniusOnInertiaInvariants hσ).charpoly_monic

/-- The degree of the Artin local polynomial is the dimension of inertia invariants at any
prime above the given finite place. -/
theorem natDegree_localPolynomial (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F))
    {Q : Ideal O} [Q.IsPrime] (hQ : Q.under (𝓞 F) = v.asIdeal) :
    (ρ.localPolynomial v).natDegree = Module.finrank ℂ (ρ.inertiaInvariants Q) := by
  have hne : Q ≠ ⊥ := fun h ↦ v.ne_bot (hQ.symm.trans (h ▸ Ideal.under_bot _ _))
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q hne
  let A := ρ.frobeniusOnInertiaInvariants hσ
  obtain ⟨n, hn, hpow⟩ := (ρ.isOfFinOrder_frobeniusOnInertiaInvariants hσ).exists_pow_eq_one
  have hdet : LinearMap.det A ≠ 0 := by
    have hp : A ^ n = 1 := hpow
    have he := congrArg (fun f : Module.End ℂ (ρ.inertiaInvariants Q) ↦ LinearMap.det f) hp
    rw [map_pow, map_one] at he
    exact fun h ↦ zero_ne_one (by simpa only [h, zero_pow hn.ne'] using he)
  have h0 : A.charpoly.coeff 0 ≠ 0 := fun h ↦ hdet (by
    rw [LinearMap.det_eq_sign_charpoly_coeff, h, mul_zero])
  rw [ρ.localPolynomial_eq_reverse_charpoly v hQ hσ, reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (.inr h0), Nat.sub_zero, LinearMap.charpoly_natDegree]

end TauCeti.ArtinRep
