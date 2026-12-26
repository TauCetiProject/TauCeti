/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Central
import TauCeti.Algebra.Group.Coprime
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.NumberTheory.LSeries.PrimesInAP
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Centrality of the rank-two congruence defect over localizations of `ℤ`

Let `A` be a localization of `ℤ`, for example `ℤ[1/p]`. For every unit `u` of `A` and every ideal
`I`, the matrix `diag(u, u⁻¹)` commutes with the principal congruence subgroup `Γ₂(I)` modulo
Serre's relative elementary subgroup `Eˢ(A, I)`. If `A` has a unit of infinite order, it follows
that `Γ₂(I) / Eˢ(A, I)` is central in `SL₂(A) / Eˢ(A, I)`.

The argument is Serre's, with Dirichlet's theorem on primes in arithmetic progressions as its only
arithmetic input. The class of `x ∈ Γ₂(I)` with first row `(a, b)` does not change when `a` is
replaced by `a + b t` with `t ∈ I`. So `a` may be taken to be `± q` for an odd prime `q`, and then
`u ^ (q - 1) ≡ 1` modulo `a`, so that `diag(u, u⁻¹) ^ ((q - 1) / 2)` centralizes the class of `x`.
For every prime `ℓ` the prime `q` can be chosen with `ℓ ∤ (q - 1) / 2`, because the sign of `a` is
free and `1` and `-1` are distinct modulo `2 ℓ`. So `diag(u, u⁻¹)` itself centralizes the class.

## Main results

* `TauCeti.natCast_dvd_units_pow_sub_one_of_isLocalization_int`: Fermat's little theorem for the
  units of a localization of `ℤ`.
* `Ideal.commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int`:
  `⁅diag(u, u⁻¹), x⁆ ∈ Eˢ(A, I)` for `x ∈ Γ₂(I)`.
* `Ideal.commutator_top_ker_map_quotientMk_le_of_isLocalization_int`: `⁅SL₂(A), Γ₂(I)⁆ ≤ Eˢ(A, I)`
  when `A` has a unit of infinite order.
* `Ideal.commutator_top_ker_map_quotientMk_le_of_isLocalization_away`: the case of `ℤ[1/m]` with
  `m ≠ 1, -1`.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, Lemmas 1–4 and Proposition 3, pp. 493–496, and Proposition 4, pp. 496–497.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup
open scoped commutatorElement

namespace TauCeti

variable {A : Type*} [CommRing A] (M : Submonoid ℤ) [IsLocalization M A]
include M

/-- A nontrivial localization of `ℤ` has characteristic zero and is a domain. -/
private theorem charZero_and_isDomain [Nontrivial A] : CharZero A ∧ IsDomain A := by
  have hM : M ≤ nonZeroDivisors ℤ := le_nonZeroDivisors_of_noZeroDivisors fun h₀ ↦
    not_isUnit_zero (M₀ := A) (by simpa using IsLocalization.map_units A (⟨0, h₀⟩ : M))
  exact ⟨charZero_of_injective_algebraMap (IsLocalization.injective A hM),
    IsLocalization.isDomain_of_le_nonZeroDivisors A hM⟩

/-- **Fermat's little theorem in a localization of `ℤ`**: `u ^ (q - 1) ≡ 1` modulo a prime `q`, for
every unit `u`. -/
theorem natCast_dvd_units_pow_sub_one_of_isLocalization_int {q : ℕ} (hq : q.Prime)
    (u : Aˣ) : (q : A) ∣ (u : A) ^ (q - 1) - 1 := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have := (charZero_and_isDomain (A := A) M).1
  set I : Ideal A := Ideal.span {(q : A)} with hI
  have hI₀ : I ≠ ⊥ := by simpa [hI, Ideal.span_singleton_eq_bot] using hq.ne_zero
  rw [← Ideal.mem_span_singleton, ← hI, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one,
    sub_eq_zero]
  have hqI : (q : A ⧸ I) = 0 := by
    simpa [hI] using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (q : A))
  obtain ⟨w, hw⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization A M hI₀
    (Ideal.Quotient.mk I u)
  -- the class of `u` is that of an integer `w`, and `w ^ q ≡ w` modulo `q`
  have := Fact.mk hq
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ w ^ q - w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have hpow : Ideal.Quotient.mk I u ^ q = Ideal.Quotient.mk I u := by
    rw [← hw, ← map_pow, ← sub_eq_zero, ← map_sub, hc]
    simp [hqI]
  refine (u.isUnit.map (Ideal.Quotient.mk I)).mul_right_cancel ?_
  rw [← pow_succ, Nat.sub_add_cancel hq.one_le, hpow, one_mul]

end TauCeti

namespace Ideal

section IsLocalization

variable {A : Type*} [CommRing A] (M : Submonoid ℤ) [IsLocalization M A]
include M

/-- An element `a` of a localization `A` of `ℤ` that is invertible modulo a nonzero ideal `B` is
congruent modulo `B`, up to sign, to an odd prime `q` with `ℓ ∤ (q - 1) / 2`. -/
private theorem exists_prime_units_mul_sub_mem {B : Ideal A} (hB : B ≠ ⊥) {a a' : A}
    (ha : a * a' - 1 ∈ B) {ℓ : ℕ} (hℓ : ℓ ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ¬ ℓ ∣ (q - 1) / 2 ∧ ∃ ε : ℤˣ, ((ε * q : ℤ) : A) - a ∈ B := by
  have hsurj := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization A M hB
  obtain ⟨z, hz⟩ := hsurj (Ideal.Quotient.mk B a)
  obtain ⟨z', hz'⟩ := hsurj (Ideal.Quotient.mk B a')
  -- `B ∩ ℤ` is generated by a positive integer `m`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B.under ℤ = Ideal.span {(m : ℤ)} := by
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (B.under ℤ)).principal
    exact ⟨g.natAbs, by rw [hg, Int.span_natAbs]⟩
  have hmem {n : ℤ} : (m : ℤ) ∣ n ↔ (n : A) ∈ B := by
    rw [← Ideal.mem_span_singleton, ← hm, Ideal.mem_comap, eq_intCast]
  have hm₀ : m ≠ 0 := by
    rintro rfl
    refine hB ?_
    rw [← IsLocalization.map_under M A B, hm]
    simp
  have hcast (n : ℤ) : algebraMap ℤ (A ⧸ B) n = Ideal.Quotient.mk B (n : A) := by simp
  rw [hcast, Ideal.Quotient.eq] at hz hz'
  have hcop : IsCoprime z m := by
    obtain ⟨c, hc⟩ : (m : ℤ) ∣ z * z' - 1 := by
      rw [hmem]
      convert B.add_mem (B.add_mem (B.mul_mem_right (z' : A) hz) (B.mul_mem_left a hz')) ha using 1
      push_cast
      ring
    exact ⟨z', -c, by linear_combination hc⟩
  obtain ⟨q, hq, hodd, hℓq, ε, hε⟩ := Nat.exists_prime_units_mul_modEq_and_not_dvd_half hm₀ hℓ hcop
  refine ⟨q, hq, hodd, hℓq, ε, ?_⟩
  have := B.add_mem (hmem.1 hε.symm.dvd) hz
  push_cast at this ⊢
  simpa using this

/-- The case of a nonzero upper right entry in
`Ideal.commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int`. -/
private theorem commute_mk_diag2nUnit_of_apply_zero_one_ne_zero [IsDomain A]
    (u : Aˣ) {I : Ideal A} (hI : I ≠ ⊥) {x : SpecialLinearGroup (Fin 2) A}
    (hx : x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker) (hb : x 0 1 ≠ 0) :
    Commute (QuotientGroup.mk' I.serreElementarySubgroup (diag2nUnit zero_ne_one u))
      (QuotientGroup.mk' I.serreElementarySubgroup x) := by
  set π := QuotientGroup.mk' I.serreElementarySubgroup with hπ
  rw [← Subgroup.mem_centralizer_singleton_iff]
  -- it suffices to find, for every prime `ℓ`, an exponent `n` prime to `ℓ`
  refine TauCeti.mem_of_forall_prime_exists_pow_mem fun ℓ hℓ ↦ ?_
  have hB : I * Ideal.span {x 0 1} ≠ ⊥ :=
    mul_ne_zero hI (by simpa [Ideal.span_singleton_eq_bot] using hb)
  have ha : x 0 0 * (1 + x 1 1 - x 0 0 * x 1 1) - 1 ∈ I * Ideal.span {x 0 1} := by
    refine Ideal.mem_mul_span_singleton.2 ⟨-(x 1 0) * (x 0 0 - 1), I.mul_mem_left _
      (apply_self_sub_one_mem_of_mem_ker_map_quotientMk hx 0), ?_⟩
    linear_combination (x 0 0 - 1) * x.fin_two_mul_sub_mul_eq_one
  -- a column operation of level `I` replaces the upper left entry by `ε q`, with `q` prime
  obtain ⟨q, hq, hodd, hℓq, ε, hε⟩ := exists_prime_units_mul_sub_mem M hB ha hℓ.ne_one
  obtain ⟨t, htI, ht⟩ := Ideal.mem_mul_span_singleton.1 hε
  have heI := transvection_one_zero_mem_serreElementarySubgroup htI
  set e := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t with he
  have hxe : (x * e) 0 0 = ((ε * q : ℤ) : A) := by
    simp [he, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast at ht
    linear_combination ht
  refine ⟨(q - 1) / 2, hℓq, ?_⟩
  -- `u ^ (q - 1) ≡ 1` modulo `q`, so `diag(v, v⁻¹)` commutes with `x e` for `v = u ^ ((q - 1) / 2)`
  have hdvd : (x * e) 0 0 ∣ ((u ^ ((q - 1) / 2) : Aˣ) : A) ^ 2 - 1 := by
    have hfermat := TauCeti.natCast_dvd_units_pow_sub_one_of_isLocalization_int M hq u
    rw [hxe, Units.val_pow_eq_pow_val, ← pow_mul,
      Nat.div_mul_cancel (hodd.tsub_odd odd_one).two_dvd, Int.cast_mul, Int.cast_natCast]
    exact ((ε.isUnit.map (Int.castRingHom A)).mul_left_dvd).2 hfermat
  have hmem := commutatorElement_diag2nUnit_mem_serreElementarySubgroup
    (mul_mem hx (serreElementarySubgroup_le_ker_map heI)) hdvd
  have hpow : π (diag2nUnit zero_ne_one u) ^ ((q - 1) / 2) =
      π (diag2nUnit zero_ne_one (u ^ ((q - 1) / 2))) := by
    rw [← map_pow]
    exact congrArg π
      (map_pow (MonoidHom.mk' (diag2nUnit zero_ne_one) (diag2nUnit_mul zero_ne_one)) u _).symm
  have hπe : π (x * e) = π x := by
    rw [map_mul, hπ, QuotientGroup.mk'_apply _ e, (QuotientGroup.eq_one_iff e).2 heI, mul_one]
  rw [Subgroup.mem_centralizer_singleton_iff, hpow, ← hπe]
  exact QuotientGroup.commute_mk_iff.2 hmem

/-- **Diagonal matrices centralize the rank-two congruence defect** (Serre). Let `A` be a
localization of `ℤ`. For every unit `u` of `A`, the matrix `diag(u, u⁻¹)` commutes with the
principal congruence subgroup of level `I` modulo Serre's relative elementary subgroup at
level `I`. -/
theorem commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int
    (u : Aˣ) {I : Ideal A} {x : SpecialLinearGroup (Fin 2) A}
    (hx : x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker) :
    ⁅diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u, x⁆ ∈ I.serreElementarySubgroup := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have hx₁ : x = 1 := Subtype.ext (Subsingleton.elim _ _)
    rw [hx₁, commutatorElement_one_right]
    exact one_mem _
  obtain ⟨_, _⟩ := TauCeti.charZero_and_isDomain (A := A) M
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [ker_map_quotientMk_bot, Subgroup.mem_bot] at hx
    rw [hx, commutatorElement_one_right]
    exact one_mem _
  rw [← QuotientGroup.commute_mk_iff]
  by_cases hb : x 0 1 = 0
  · -- a column operation of level `I` makes the upper right entry nonzero
    obtain ⟨t, htI, ht₀⟩ := I.ne_bot_iff.1 hI
    have heI := transvection_zero_one_mem_serreElementarySubgroup htI
    set e := transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t with he
    have ha : x 0 0 ≠ 0 := fun h ↦ by simpa [h, hb] using x.fin_two_mul_sub_mul_eq_one
    have hxe : (x * e) 0 1 ≠ 0 := by
      simpa [he, Matrix.mul_apply, Fin.sum_univ_two, hb] using ⟨ha, ht₀⟩
    have h := commute_mk_diag2nUnit_of_apply_zero_one_ne_zero M u hI
      (mul_mem hx (serreElementarySubgroup_le_ker_map heI)) hxe
    rwa [map_mul _ x e, QuotientGroup.mk'_apply _ e, (QuotientGroup.eq_one_iff e).2 heI,
      mul_one] at h
  · exact commute_mk_diag2nUnit_of_apply_zero_one_ne_zero M u hI hx hb

/-- **Centrality of the rank-two congruence defect over a localization of `ℤ`** (Serre). Let `A`
be a localization of `ℤ` with a unit of infinite order, for example `ℤ[1/p]`. For every ideal
`I`, the principal congruence subgroup of level `I` is central in `SL₂(A)` modulo Serre's relative
elementary subgroup at level `I`. -/
theorem commutator_top_ker_map_quotientMk_le_of_isLocalization_int {u : Aˣ}
    (hu : ¬ IsOfFinOrder u) (I : Ideal A) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup := by
  have : Nontrivial A := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hu (isOfFinOrder_of_finite u)
  obtain ⟨_, _⟩ := TauCeti.charZero_and_isDomain (A := A) M
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  refine commutator_top_ker_map_quotientMk_le_serreElementarySubgroup hu
    (g₀ := diag2nUnit zero_ne_one u) (fun hc ↦ hu ?_) (fun J hJ ↦ ⟨J, hJ, fun x hx ↦
      commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int M u hx⟩) I
  -- a scalar matrix `diag(u, u⁻¹)` has `u ^ 2 = 1`
  obtain ⟨r, -, hr⟩ := SpecialLinearGroup.mem_center_iff.1 hc
  have h₀ : r = u := by simpa using congrFun (congrFun hr 0) 0
  have h₁ : r = (u⁻¹ : Aˣ) := by simpa using congrFun (congrFun hr 1) 1
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
  rw [sq, mul_eq_one_iff_eq_inv]
  exact Units.ext (h₀.symm.trans h₁)

end IsLocalization

/-- **Centrality of the rank-two congruence defect over `ℤ[1/m]`** (Serre). Let `m` be an integer
other than `1` and `-1`. For every ideal `I` of `ℤ[1/m]`, the principal congruence subgroup of
level `I` is central in `SL₂(ℤ[1/m])` modulo Serre's relative elementary subgroup at level `I`. For
`m = 0` the ring `ℤ[1/m]` is trivial. -/
theorem commutator_top_ker_map_quotientMk_le_of_isLocalization_away {A : Type*} [CommRing A]
    (m : ℤ) [IsLocalization.Away m A] (hm : ¬ IsUnit m) (I : Ideal A) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup := by
  rcases subsingleton_or_nontrivial A with _ | _
  · refine Subgroup.commutator_le.2 fun g _ x _ ↦ ?_
    have hx₁ : x = 1 := Subtype.ext (Subsingleton.elim _ _)
    rw [hx₁, commutatorElement_one_right]
    exact one_mem _
  have hm₀ : m ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero (M₀ := A)
      (by simpa using IsLocalization.Away.algebraMap_isUnit (S := A) (0 : ℤ))
  have hinj : Function.Injective (algebraMap ℤ A) := IsLocalization.injective A
    (powers_le_nonZeroDivisors_of_noZeroDivisors hm₀)
  refine commutator_top_ker_map_quotientMk_le_of_isLocalization_int (Submonoid.powers m)
    (u := (IsLocalization.Away.algebraMap_isUnit m).unit) (fun h ↦ hm ?_) I
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h' : algebraMap ℤ A (m ^ n) = algebraMap ℤ A 1 := by
    simpa using congrArg Units.val h
  exact (isUnit_pow_iff hn.ne').1 (hinj h' ▸ isUnit_one)

end Ideal
