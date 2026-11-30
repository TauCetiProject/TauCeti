/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.RepresentationTheory.BrauerCharacter.CycleTrace

/-!
# Brauer characters of induced representations

The Brauer character of an induced representation can be computed from
the Brauer character of the original representation. The right-coset model gives a permutation
of the coordinates. The lifted characteristic-root calculation keeps the fixed right cosets,
which become the usual left-coset sum by inversion. When the subgroup order is invertible,
the coset sum equals the average of the conjugate values over the full finite group.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1.
-/

public section

namespace TauCeti

open CategoryTheory
universe u v

open TauCeti.Rep (rightCosetFactor_eq_of_fixed)

section
variable {k : Type u} {L : Type*} {G : Type v} [Field k] [Field L] [Group G] {S : Subgroup G}
  [S.FiniteIndex] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]

omit [S.FiniteIndex] [HasEnoughRootsOfUnity k m] in
private theorem brauerCharacter_rightCoset_term
    [DecidableEq (Quotient (QuotientGroup.rightRel S))]
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G}
    (hg : p.Coprime (orderOf g)) (q : Quotient (QuotientGroup.rightRel S)) :
    (if S.rightCosetPerm g q = q then
      ((A.ρ (TauCeti.Rep.rightCosetFactor (S := S) (q.out * g))).charpoly.roots.map
        (rootsOfUnityLift τ)).sum else 0) =
        Function.indTerm (A.ρ.brauerCharacter p τ) g q.out⁻¹ := by
  classical
  rw [S.rightCosetPerm_out, Function.indTerm_apply]
  simp only [inv_inv]
  by_cases hfix : Quotient.mk'' (q.out * g) = q
  · have hmem := (S.rightCosetConj_mem_iff g q).mpr hfix
    have horder : orderOf (⟨q.out * g * q.out⁻¹, hmem⟩ : S) = orderOf g :=
      Subgroup.orderOf_eq_of_coe_eq_conj rfl
    rw [ite_eq_left hfix, dite_eq_left hmem, rightCosetFactor_eq_of_fixed S g q hfix,
      Representation.brauerCharacter_of_coprime p τ _ (horder ▸ hg)]
  · rw [ite_eq_right hfix, dite_eq_right (mt (S.rightCosetConj_mem_iff g q).mp hfix)]

private theorem ind_brauerCharacter_eq_indClassFun_of_coprime
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G}
    (hg : p.Coprime (orderOf g)) (hm : orderOf g ∣ m) :
    (Rep.ind S.subtype A).ρ.brauerCharacter p τ g =
      S.indClassFun (A.ρ.brauerCharacter p τ) g := by
  classical
  let := Fintype.ofFinite (G ⧸ S)
  let : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  let : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
  let e := TauCeti.Rep.indSubtypeEquivPi A
  set f := e.conj ((Rep.ind S.subtype A).ρ g) with hf_def
  let A' (q : Quotient (QuotientGroup.rightRel S)) :=
    A.ρ (TauCeti.Rep.rightCosetFactor (S := S) (q.out * g))
  have hgm := orderOf_dvd_iff_pow_eq_one.mp hm
  have hf (x : Quotient (QuotientGroup.rightRel S) → A)
      (q : Quotient (QuotientGroup.rightRel S)) :
      f x q = A' q (x (S.rightCosetPerm g q)) :=
    TauCeti.Rep.indSubtypeEquivPi_conj_ρ_apply A g x q
  have hpow : f ^ m = 1 := by
    -- Conjugation as a ring equivalence has the same values as `e.conj`, and preserves powers.
    have hring : e.conjRingEquiv ((Rep.ind S.subtype A).ρ g) = f := by
      ext x
      simp [f, LinearEquiv.conj_apply]
    rw [← hring, ← map_pow, ← map_pow, hgm, map_one, map_one]
  -- In the right-coset coordinates this is the lifted characteristic-root sum of `f`.
  rw [Representation.brauerCharacter_of_coprime p τ _ hg, ← LinearEquiv.charpoly_conj e,
    ← hf_def, liftedRootsSum_eq_sum_fixed_of_weightedPerm τ (S.rightCosetPerm g)
      (by rw [← S.rightCosetPerm_pow, hgm, S.rightCosetPerm_one]) A' f hf hpow]
  let φ := A.ρ.brauerCharacter p τ
  trans (∑ q : Quotient (QuotientGroup.rightRel S), Function.indTerm φ g q.out⁻¹)
  · exact Finset.sum_congr rfl fun q _ ↦ brauerCharacter_rightCoset_term p τ A hg q
  exact S.sum_rightCosets_indTerm_eq_indClassFun (A.ρ.brauerCharacter_mem_classFunction p τ) g

/-- The Brauer character of an induced representation is the induced class function of the
original character at elements of order dividing the order of the chosen roots of unity.
The coset formula applies to finite-index subgroups. -/
theorem ind_brauerCharacter_eq_indClassFun
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G} (hm : orderOf g ∣ m) :
    (Rep.ind S.subtype A).ρ.brauerCharacter p τ g =
      S.indClassFun (A.ρ.brauerCharacter p τ) g := by
  classical
  by_cases hg : p.Coprime (orderOf g)
  · exact ind_brauerCharacter_eq_indClassFun_of_coprime p τ A hg hm
  · rw [Representation.brauerCharacter_of_not_coprime p τ _ hg, Subgroup.indClassFun_apply]
    symm
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    split_ifs with h
    · have horder : orderOf (⟨q.out⁻¹ * g * q.out, h⟩ : S) = orderOf g :=
        Subgroup.orderOf_eq_of_coe_eq_conj (by rw [inv_inv])
      exact Representation.brauerCharacter_of_not_coprime p τ _ (horder.symm ▸ hg)
    · rfl

open scoped Classical in
/-- The Brauer character of an induced representation equals the sum of conjugate character
values divided by the subgroup order, when that order is invertible. -/
theorem ind_brauerCharacter_eq_inv_mul_sum [Fintype G]
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G} (hm : orderOf g ∣ m)
    (hS : IsUnit (Nat.card S : L)) :
    (Rep.ind S.subtype A).ρ.brauerCharacter p τ g =
      (Nat.card S : L)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ S then
        A.ρ.brauerCharacter p τ (⟨x⁻¹ * g * x, h⟩ : S) else 0 := by
  rw [ind_brauerCharacter_eq_indClassFun p τ A hm]
  exact S.indClassFun_eq_natCard_inv_mul_sum hS
    (A.ρ.brauerCharacter_mem_classFunction p τ) g

end

end TauCeti
