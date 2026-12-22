/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RepresentationTheory.CharacterTable.Table
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Int.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RepresentationTheory.CharacterTable.Values

/-!
# Characters modulo a prime

Let `k` be an algebraically closed field of characteristic zero and `p` a prime. The ring of
algebraic integers `integralClosure ℤ k` has ring homomorphisms `φ` to fields of characteristic `p`
(`TauCeti.exists_ringHom_integralClosure_charP`), and the values of characters of finite groups can
be reduced along them.

## Main results

* `TauCeti.exists_ringHom_integralClosure_charP`: a reduction `φ` exists for every prime `p`.
* `TauCeti.isIntegral_apply_of_mem_irreducibleCharacters`: irreducible characters have algebraic
  integer values.
* `Representation.map_character_pow_char_pow`: the Frobenius congruence
  `φ (χ(g)) ^ p ^ n = φ (χ(g ^ p ^ n))`.
* `TauCeti.eq_of_map_eq_sign_mul_of_mem_irreducibleCharacters`: if `p` does not divide `|G|`, two
  irreducible characters of `G` with the same reduction up to sign are equal.
* `TauCeti.map_eq_sign_mul_of_sub_smul_eq_nsmul_character`: if `f - ε β` is `p` times a character
  for a sign `ε`, then `f` and `ε β` have the same reduction.
-/

public section

open Module

universe u

variable {k : Type*} [Field k]

namespace TauCeti

/-- **Algebraic integers can be reduced modulo every prime**: for a field `k` of characteristic
zero and a prime `p`, the ring of algebraic integers of `k` maps to a field of characteristic
`p`. -/
theorem exists_ringHom_integralClosure_charP (k : Type u) [Field k] [CharZero k] (p : ℕ)
    [hp : Fact p.Prime] :
    ∃ (F : Type u) (_ : Field F) (_ : CharP F p), Nonempty (integralClosure ℤ k →+* F) := by
  let R := integralClosure ℤ k
  have hinj : Function.Injective (algebraMap ℤ R) := FaithfulSMul.algebraMap_injective ℤ R
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.1 hp.out).irreducible
  obtain ⟨M, hM, hMp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R)
    (Ideal.span {(p : ℤ)}) (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hpM : (p : R) ∈ M := by
    have h : (p : ℤ) ∈ M.under ℤ := hMp ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using h
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  refine ⟨R ⧸ M, inferInstance, ?_, ⟨Ideal.Quotient.mk M⟩⟩
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk M)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hpM

end TauCeti

section Reduction

variable [IsAlgClosed k] {G : Type*} [Group G] [Finite G]
  {F : Type*} [CommRing F] (φ : integralClosure ℤ k →+* F)
  (p : ℕ) [CharP F p]

/-- **The Frobenius congruence for character values.** Reducing modulo a prime `p`, the `p ^ n`-th
power of the value of a character at `g` is its value at `g ^ p ^ n`. -/
theorem Representation.map_character_pow_char_pow [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) (g : G) (n : ℕ)
    {x y : integralClosure ℤ k} (hx : (x : k) = ρ.character g)
    (hy : (y : k) = ρ.character (g ^ p ^ n)) : φ x ^ p ^ n = φ y := by
  have hsplits := IsAlgClosed.splits (ρ g).charpoly
  have hg : g ^ Nat.card G = 1 := pow_card_eq_one'
  -- The eigenvalues of `ρ g` are algebraic integers.
  obtain ⟨s, hs⟩ : ∃ s : Multiset (integralClosure ℤ k),
      s.map (integralClosure ℤ k).val = (ρ g).charpoly.roots := by
    have hlift : CanLift k (integralClosure ℤ k) (integralClosure ℤ k).val (IsIntegral ℤ) :=
      ⟨fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    refine (Multiset.canLift (integralClosure ℤ k).val (IsIntegral ℤ)).prf _ fun μ hμ ↦ ?_
    exact IsIntegral.of_pow Nat.card_pos
      ((ρ.pow_eq_one_of_mem_roots_charpoly hg hμ).symm ▸ isIntegral_one)
  have hx' : x = s.sum := by
    refine Subtype.ext ?_
    rw [hx, Representation.character, Module.End.trace_eq_sum_roots_charpoly_of_splits hsplits,
      ← hs]
    exact (map_multiset_sum (integralClosure ℤ k).val s).symm
  have hy' : y = (s.map (· ^ p ^ n)).sum := by
    refine Subtype.ext ?_
    let b := Module.Free.chooseBasis k V
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits (LinearMap.toMatrix b b (ρ g)).charpoly) (Polynomial.X ^ p ^ n)
    rw [Polynomial.aeval_X_pow, LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace,
      LinearMap.charpoly_toMatrix, ← map_pow, ← hs] at h
    rw [hy, Representation.character, h]
    refine Eq.trans ?_ (map_multiset_sum (integralClosure ℤ k).val _).symm
    simp [Multiset.map_map]
  rw [hx', hy', map_multiset_sum, map_multiset_sum, multiset_sum_pow_char_pow, Multiset.map_map,
    Multiset.map_map]
  simp

namespace TauCeti

omit [IsAlgClosed k] in
/-- The values of an irreducible character of a finite group are algebraic integers. -/
theorem isIntegral_apply_of_mem_irreducibleCharacters {β : G → k}
    (hβ : β ∈ irreducibleCharacters k G) (g : G) : IsIntegral ℤ (β g) := by
  obtain ⟨n, ρ, -, rfl⟩ := mem_irreducibleCharacters_iff.1 hβ
  exact ρ.isIntegral_char Nat.card_pos.ne' pow_card_eq_one'

variable {p}

omit [Finite G] in
/-- **Irreducible characters are determined by their reduction modulo `p` up to sign** when `p`
does not divide the order of the group: the reductions of two distinct irreducible characters are
orthogonal, while each has norm `|G|`, which is nonzero modulo `p`. -/
theorem eq_of_map_eq_sign_mul_of_mem_irreducibleCharacters (hG : ¬ p ∣ Nat.card G) {β β' : G → k}
    (hβ : β ∈ irreducibleCharacters k G) (hβ' : β' ∈ irreducibleCharacters k G) (ε : ℤˣ)
    (h : ∀ g, ∀ x x' : integralClosure ℤ k, (x : k) = β g → (x' : k) = β' g →
      φ x = ((ε : ℤ) : F) * φ x') : β = β' := by
  by_contra hne
  have : Finite G := Nat.finite_of_card_ne_zero fun h0 ↦ hG (h0 ▸ dvd_zero p)
  let _ : Fintype G := Fintype.ofFinite G
  let b : G → integralClosure ℤ k := fun g ↦
    ⟨β g, isIntegral_apply_of_mem_irreducibleCharacters hβ g⟩
  let b' : G → integralClosure ℤ k := fun g ↦
    ⟨β' g, isIntegral_apply_of_mem_irreducibleCharacters hβ' g⟩
  have h1 : ∑ g, b g * b g⁻¹ = (Nat.card G : integralClosure ℤ k) := Subtype.ext <| by
    simpa [b] using sum_mul_inv_self_of_mem_irreducibleCharacters hβ
  have h2 : ∑ g, b' g * b g⁻¹ = 0 := Subtype.ext <| by
    simpa [b, b'] using sum_mul_inv_eq_zero_of_mem_irreducibleCharacters hβ' hβ (Ne.symm hne)
  have h3 := congrArg φ h1
  have h4 : ∀ g, φ (b g) = ((ε : ℤ) : F) * φ (b' g) := fun g ↦ h g _ _ rfl rfl
  have h5 := congrArg φ h2
  simp only [map_sum, map_mul, map_zero] at h3 h5
  rw [Finset.sum_congr rfl fun g _ ↦ by rw [h4 g, mul_assoc], ← Finset.mul_sum, h5, mul_zero,
    map_natCast] at h3
  exact hG ((CharP.cast_eq_zero_iff F p _).1 h3.symm)

omit [IsAlgClosed k] in
/-- If `f - ε β` is `p` times a character, for a sign `ε`, then `f` and `ε β` have the same
reduction modulo `p`. -/
theorem map_eq_sign_mul_of_sub_smul_eq_nsmul_character {f β : G → k} {ε : ℤˣ} {W : FDRep k G}
    (h : f - ((ε : ℤ) : k) • β = p • W.character) {g : G} {x y : integralClosure ℤ k}
    (hx : (x : k) = f g) (hy : (y : k) = β g) : φ x = ((ε : ℤ) : F) * φ y := by
  let w : integralClosure ℤ k :=
    ⟨W.character g, Representation.isIntegral_char W.ρ Nat.card_pos.ne' pow_card_eq_one'⟩
  have key : x = ((ε : ℤ) : integralClosure ℤ k) * y + p * w := Subtype.ext <| by
    have hg := congrFun h g
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at hg
    push_cast
    rw [hx, hy]
    linear_combination hg
  rw [key, map_add, map_mul, map_mul, map_intCast, map_natCast, CharP.cast_eq_zero, zero_mul,
    add_zero]

end TauCeti

end Reduction
