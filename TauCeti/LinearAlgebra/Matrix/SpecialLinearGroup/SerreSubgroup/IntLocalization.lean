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
import TauCeti.RingTheory.Localization.Defs
import TauCeti.RingTheory.Localization.Int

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

* `Ideal.commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int`:
  `⁅diag(u, u⁻¹), x⁆ ∈ Eˢ(A, I)` for `x ∈ Γ₂(I)`.
* `Ideal.commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int`:
  `⁅SL₂(A), Γ₂(I)⁆ ≤ Eˢ(A, I)` when `A` has a unit of infinite order.
* `Ideal.commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_away`:
  the case of `ℤ[1/m]` with `m ≠ 1, -1`.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, Lemmas 1–4 and Proposition 3, pp. 493–496, and Proposition 4, pp. 496–497.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup
open scoped commutatorElement

namespace Ideal

section IsLocalization

variable {A : Type*} [CommRing A] (M : Submonoid ℤ) [IsLocalization M A]
include M

/-- The case of a nonzero upper right entry in
`Ideal.commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int`. -/
private theorem commute_mk_diag2nUnit_of_apply_zero_one_ne_zero [IsDomain A]
    (u : Aˣ) {I : Ideal A} (hI : I ≠ ⊥) {x : SpecialLinearGroup (Fin 2) A}
    (hx : x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker) (hb : x 0 1 ≠ 0) :
    Commute (↑(diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) u) :
        SpecialLinearGroup (Fin 2) A ⧸ I.serreElementarySubgroup)
      (x : SpecialLinearGroup (Fin 2) A ⧸ I.serreElementarySubgroup) := by
  rw [← Subgroup.mem_centralizer_singleton_iff]
  -- it suffices to find, for every prime `ℓ`, an exponent `n` prime to `ℓ`
  refine TauCeti.mem_of_forall_prime_exists_pow_mem fun ℓ hℓ ↦ ?_
  have hB : I * Ideal.span {x 0 1} ≠ ⊥ :=
    mul_ne_zero hI (by simpa [Ideal.span_singleton_eq_bot] using hb)
  have ha : IsUnit (Ideal.Quotient.mk (I * Ideal.span {x 0 1}) (x 0 0)) := by
    refine .of_mul_eq_one (Ideal.Quotient.mk _ (1 + x 1 1 - x 0 0 * x 1 1)) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    refine Ideal.mem_mul_span_singleton.2 ⟨-(x 1 0) * (x 0 0 - 1), I.mul_mem_left _
      (apply_self_sub_one_mem_of_mem_ker_map_quotientMk hx 0), ?_⟩
    linear_combination (x 0 0 - 1) * x.fin_two_mul_sub_mul_eq_one
  -- a column operation of level `I` replaces the upper left entry by `ε q`, with `q` prime
  obtain ⟨q, hq, hodd, hℓq, ε, hε⟩ :=
    exists_prime_units_mul_sub_mem_and_not_dvd_half M hB ha hℓ.ne_one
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
  rw [Subgroup.mem_centralizer_singleton_iff, ← QuotientGroup.mk_pow, diag2nUnit_pow,
    ← QuotientGroup.mk_mul_of_mem x heI]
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
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial M A)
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
    rwa [QuotientGroup.mk_mul_of_mem x heI] at h
  · exact commute_mk_diag2nUnit_of_apply_zero_one_ne_zero M u hI hx hb

/-- **Centrality of the rank-two congruence defect over a localization of `ℤ`** (Serre). Let `A`
be a localization of `ℤ` with a unit of infinite order, for example `ℤ[1/p]`. For every ideal
`I`, the principal congruence subgroup of level `I` is central in `SL₂(A)` modulo Serre's relative
elementary subgroup at level `I`. -/
theorem commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int {u : Aˣ}
    (hu : ¬ IsOfFinOrder u) (I : Ideal A) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup := by
  have : Nontrivial A := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hu (isOfFinOrder_of_finite u)
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  refine commutator_top_ker_map_quotientMk_le_serreElementarySubgroup hu
    (g₀ := diag2nUnit zero_ne_one u) (fun hc ↦ hu ?_) (fun J hJ ↦ ⟨J, hJ, fun x hx ↦
      commutatorElement_diag2nUnit_mem_serreElementarySubgroup_of_isLocalization_int M u hx⟩) I
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (diag2nUnit_mem_center_iff _).1 hc⟩

end IsLocalization

/-- **Centrality of the rank-two congruence defect over `ℤ[1/m]`** (Serre). Let `m` be an integer
other than `1` and `-1`. For every ideal `I` of `ℤ[1/m]`, the principal congruence subgroup of
level `I` is central in `SL₂(ℤ[1/m])` modulo Serre's relative elementary subgroup at level `I`. For
`m = 0` the ring `ℤ[1/m]` is trivial. -/
theorem commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_away
    {A : Type*} [CommRing A] (m : ℤ) [IsLocalization.Away m A] (hm : ¬ IsUnit m) (I : Ideal A) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup := by
  rcases subsingleton_or_nontrivial A with _ | _
  · refine Subgroup.commutator_le.2 fun g _ x _ ↦ ?_
    have hx₁ : x = 1 := Subtype.ext (Subsingleton.elim _ _)
    rw [hx₁, commutatorElement_one_right]
    exact one_mem _
  have hinj : Function.Injective (algebraMap ℤ A) := IsLocalization.injective A
    (TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial (.powers m) A)
  refine commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int
    (Submonoid.powers m) (u := (IsLocalization.Away.algebraMap_isUnit m).unit) (fun h ↦ hm ?_) I
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h' : algebraMap ℤ A (m ^ n) = algebraMap ℤ A 1 := by
    simpa using congrArg Units.val h
  exact (isUnit_pow_iff hn.ne').1 (hinj h' ▸ isUnit_one)

end Ideal
