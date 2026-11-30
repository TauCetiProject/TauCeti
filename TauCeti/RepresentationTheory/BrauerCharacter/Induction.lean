/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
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

open TauCeti.Rep (RightCosets rightCosetConj_mem_iff rightCosetFactor_eq_of_fixed)

section
variable {k : Type u} {L : Type*} {G : Type v} [Field k] [Field L] [Group G] {S : Subgroup G}
  [S.FiniteIndex] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]

omit [S.FiniteIndex] [HasEnoughRootsOfUnity k m] in
private theorem brauerCharacter_rightCoset_term
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G}
    (hg : p.Coprime (orderOf g)) (q : RightCosets S) :
    let := Classical.decEq (RightCosets S)
    let a := TauCeti.Rep.rightCosetFactor (S := S) (q.out * g)
    (if S.rightCosetPerm g q = q then
      ((A.ρ a).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0) =
        Function.indTerm (A.ρ.brauerCharacter p τ) g q.out⁻¹ := by
  classical
  dsimp only
  rw [S.rightCosetPerm_out, Function.indTerm_apply]
  simp only [inv_inv]
  by_cases hfix : Quotient.mk'' (q.out * g) = q
  · have hmem := (rightCosetConj_mem_iff S g q).mpr hfix
    rw [ite_eq_left hfix, dite_eq_left hmem]
    have horder : orderOf (⟨q.out * g * q.out⁻¹, hmem⟩ : S) = orderOf g :=
      (Subgroup.orderOf_mk _ hmem).trans
        ((SemiconjBy.conj_mk q.out g).orderOf_eq q.out).symm
    rw [rightCosetFactor_eq_of_fixed S g q hfix,
      Representation.brauerCharacter_of_coprime p τ _ (horder.symm ▸ hg)]
  · rw [ite_eq_right hfix, dite_eq_right (mt (rightCosetConj_mem_iff S g q).mp hfix)]

omit [S.FiniteIndex] [HasEnoughRootsOfUnity k m] in
private theorem brauerCharacter_mem_classFunction
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] :
    A.ρ.brauerCharacter p τ ∈ ClassFunction L S :=
  ClassFunction.mem_iff.mpr (fun g h => A.ρ.brauerCharacter_conj p τ h g)

private theorem ind_brauerCharacter_eq_indClassFun_of_coprime
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G}
    (hg : p.Coprime (orderOf g)) (hm : orderOf g ∣ m) :
    (Rep.ind S.subtype A).ρ.brauerCharacter p τ g =
      S.indClassFun (A.ρ.brauerCharacter p τ) g := by
  classical
  let := Fintype.ofFinite (G ⧸ S)
  let : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  let : Fintype (RightCosets S) := QuotientGroup.fintypeQuotientRightRel
  let e := TauCeti.Rep.indSubtypeEquivPi A
  let f := e.conj ((Rep.ind S.subtype A).ρ g)
  let A' (q : RightCosets S) := A.ρ (TauCeti.Rep.rightCosetFactor (S := S) (q.out * g))
  have hgm := orderOf_dvd_iff_pow_eq_one.mp hm
  have hf (x : RightCosets S → A) (q : RightCosets S) :
      f x q = A' q (x (S.rightCosetPerm g q)) :=
    TauCeti.Rep.indSubtypeEquivPi_conj_ρ_apply A g x q
  have hpow : f ^ m = 1 := by
    let ρ' := e.conjRingEquiv.toMonoidHom.comp (Rep.ind S.subtype A).ρ
    -- The two conjugation equivalences have the same underlying map.
    change ρ' g ^ m = 1
    rw [← map_pow, hgm, map_one]
  rw [Representation.brauerCharacter_of_coprime p τ _ hg, ← LinearEquiv.charpoly_conj e]
  -- In the right-coset coordinates this is the lifted characteristic-root sum of `f`.
  change (f.charpoly.roots.map (rootsOfUnityLift τ)).sum = _
  rw [liftedRootsSum_eq_sum_fixed_of_weightedPerm τ (S.rightCosetPerm g)
    (by rw [← S.rightCosetPerm_pow, hgm, S.rightCosetPerm_one]) A' f hf hpow]
  let φ := A.ρ.brauerCharacter p τ
  trans (∑ q : RightCosets S, Function.indTerm φ g q.out⁻¹)
  · apply Finset.sum_congr rfl
    intro q _
    have hterm := brauerCharacter_rightCoset_term p τ A hg q
    by_cases h : S.rightCosetPerm g q = q <;>
      simpa only [h, ite_true, ite_false, A', φ] using hterm
  exact S.sum_rightCosets_indTerm_eq_indClassFun
    (brauerCharacter_mem_classFunction p τ A) g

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
        (Subgroup.orderOf_mk _ h).trans (by
          simpa only [inv_inv] using ((SemiconjBy.conj_mk q.out⁻¹ g).orderOf_eq q.out⁻¹).symm)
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
    (brauerCharacter_mem_classFunction p τ A) g

end

end TauCeti
