/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Gamma.Over
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.CongruenceProperty
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# The congruence subgroup property of `Γ_N(ℤ[1/p])`

Let `p` be an integer other than `1` and `-1`, for example a prime number, and let `N` be a natural
number. Every finite-index subgroup of the principal congruence subgroup `Γ_N(ℤ[1/p])` contains
`Γ_N(ℤ[1/p]) ∩ Γ_m(ℤ[1/p])` for some positive integer `m` prime to `p`. In particular every
homomorphism from `Γ_N(ℤ[1/p])` to a finite group is trivial on the elements that are congruent to
the identity modulo `m`, for some such `m`.

This follows from the congruence subgroup property of `SL₂(ℤ[1/p])`, because `Γ_N(ℤ[1/p])` has
finite index in `SL₂(ℤ[1/p])` for `N ≠ 0`. The corresponding statement for `Γ(N) ≤ SL₂(ℤ)` is false.

For homomorphisms to commutative groups no finiteness is needed, and the level does not depend on
the homomorphism. Let `R` be any localization of `ℤ`. If `v` is a unit of `R` congruent to `1`
modulo `N`, then the commutator subgroup of `Γ_N(R)` contains `Γ_m(R)` for every multiple `m` of
`N (v² - 1)`. For `R = ℤ[1/p]` and `p` prime to `N`, a suitable power of `p` is such a unit.

## Main results

* `TauCeti.GammaOver.exists_subgroupOf_le_of_isLocalization_away`: the congruence subgroup property
  of `Γ_N(ℤ[1/p])`.
* `TauCeti.GammaOver.exists_forall_map_eq_one_of_isLocalization_away`: homomorphisms from
  `Γ_N(ℤ[1/p])` to a finite group factor through a congruence quotient.
* `TauCeti.GammaOver.gammaOver_le_commutator_of_isLocalization_int`: the commutator subgroup of
  `Γ_N(R)`, for a localization `R` of `ℤ`, contains principal congruence subgroups of explicit
  levels.
* `TauCeti.GammaOver.map_eq_one_of_isLocalization_int`: homomorphisms from `Γ_N(R)` to a
  commutative group are trivial on a congruence subgroup that does not depend on the homomorphism.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, §2.6, Corollary 3 of Theorem 2.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, §4.6, where the
  result is applied to characters of `Γ_N(ℤ[1/p])`.
-/

public section

open scoped commutatorElement

namespace TauCeti.GammaOver

variable {N : ℕ} {R : Type*} [CommRing R]

section Away

variable (p : ℤ) [IsLocalization.Away p R]
include p

/-- **The congruence subgroup property of `Γ_N(ℤ[1/p])`.** Let `p` be an integer other than `1` and
`-1`. Every finite-index subgroup of `Γ_N(ℤ[1/p])` contains the matrices of `Γ_N(ℤ[1/p])` that are
congruent to the identity modulo `m`, for some positive integer `m` prime to `p`. -/
theorem exists_subgroupOf_le_of_isLocalization_away (hp : ¬ IsUnit p)
    (K : Subgroup (GammaOver N R)) [K.FiniteIndex] :
    ∃ m : ℕ, 0 < m ∧ IsCoprime (m : ℤ) p ∧ (GammaOver m R).subgroupOf (GammaOver N R) ≤ K := by
  by_cases hN : (N : R) = 0
  · -- then `Γ_N(R)` is trivial
    have h : GammaOver N R = ⊥ := by
      rw [gammaOver_eq_ker, hN, Ideal.span_singleton_zero,
        Matrix.SpecialLinearGroup.ker_map_quotientMk_bot]
    have : Subsingleton (GammaOver N R) := by rw [h]; infer_instance
    exact ⟨1, one_pos, by simpa using isCoprime_one_left, (Subsingleton.elim _ _).le⟩
  have := Ring.HasFiniteQuotients.of_isLocalization R (.powers p)
  have := finiteIndex_gammaOver hN
  have : (K.map (GammaOver N R).subtype).FiniteIndex :=
    ⟨by simpa only [Subgroup.index_map_subtype] using
      mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨m, hm, hmp, h⟩ := (K.map (GammaOver N R).subtype)
    |>.exists_ker_map_quotientMk_le_of_isLocalization_away p hp
  refine ⟨m, hm, hmp, fun g hg ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf, gammaOver_eq_ker] at hg
  simpa using h hg

/-- Every homomorphism from `Γ_N(ℤ[1/p])` to a finite group is trivial on the matrices that are
congruent to the identity modulo `m`, for some positive integer `m` prime to `p`. -/
theorem exists_forall_map_eq_one_of_isLocalization_away (hp : ¬ IsUnit p) {G : Type*} [Group G]
    [Finite G] (f : GammaOver N R →* G) :
    ∃ m : ℕ, 0 < m ∧ IsCoprime (m : ℤ) p ∧
      ∀ g : GammaOver N R, (g : Matrix.SpecialLinearGroup (Fin 2) R) ∈ GammaOver m R → f g = 1 := by
  obtain ⟨m, hm, hmp, h⟩ := exists_subgroupOf_le_of_isLocalization_away p hp f.ker
  exact ⟨m, hm, hmp, fun g hg ↦ MonoidHom.mem_ker.1 (h (Subgroup.mem_subgroupOf.2 hg))⟩

end Away

section Localization

variable (M : Submonoid ℤ) [IsLocalization M R]
include M

/-- **Commutators in `Γ_N(R)`.** Let `R` be a localization of `ℤ`, for example `ℤ[1/p]`, and let `v`
be a unit of `R` congruent to `1` modulo `N`. The commutator subgroup of `Γ_N(R)` contains `Γ_m(R)`
for every multiple `m` of `N (v² - 1)`. -/
theorem gammaOver_le_commutator_of_isLocalization_int {v : Rˣ} (hv : (N : R) ∣ v - 1) {m : ℕ}
    (hm : (N : R) * (v ^ 2 - 1) ∣ (m : R)) :
    GammaOver m R ≤ ⁅GammaOver N R, GammaOver N R⁆ := by
  simp only [gammaOver_eq_ker]
  refine le_trans (Matrix.SpecialLinearGroup.ker_map_quotientMk_mono ?_)
    (Ideal.ker_map_quotientMk_span_mul_le_commutator_of_isLocalization_int M
      (Ideal.mem_span_singleton.2 hv))
  rwa [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_span_singleton, mul_comm]

/-- Let `R` be a localization of `ℤ`, `v` a unit of `R` congruent to `1` modulo `N`, and `m` a
multiple of `N (v² - 1)`. Every homomorphism from `Γ_N(R)` to a commutative group is trivial on the
matrices that are congruent to the identity modulo `m`. -/
theorem map_eq_one_of_isLocalization_int {v : Rˣ} (hv : (N : R) ∣ v - 1) {m : ℕ}
    (hm : (N : R) * (v ^ 2 - 1) ∣ (m : R)) {A : Type*} [CommGroup A] (f : GammaOver N R →* A)
    {g : GammaOver N R} (hg : (g : Matrix.SpecialLinearGroup (Fin 2) R) ∈ GammaOver m R) :
    f g = 1 := by
  have h := gammaOver_le_commutator_of_isLocalization_int M hv hm hg
  rw [← Subgroup.map_subtype_commutator] at h
  obtain ⟨g', h, hg'⟩ := h
  obtain rfl := Subtype.ext hg'
  exact Group.Abelianization.commutator_le_ker f h

end Localization

end TauCeti.GammaOver
