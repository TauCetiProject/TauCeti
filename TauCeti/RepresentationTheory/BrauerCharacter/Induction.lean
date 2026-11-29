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

At a regular element, the Brauer character of an induced representation can be computed from
the Brauer character of the original representation. The right-coset model gives a permutation
of the coordinates. The lifted characteristic-root calculation keeps the fixed right cosets,
which become the usual left-coset sum by inversion. In characteristic zero the coset sum
equals the average of the conjugate values over the full finite group.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1.
-/

public section

namespace TauCeti

open CategoryTheory
universe u v

section
variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}

private abbrev RightCosets (S : Subgroup G) := Quotient (QuotientGroup.rightRel S)

private noncomputable def rightCosetPerm (S : Subgroup G) (g : G) : Equiv.Perm (RightCosets S) :=
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel S
  e.symm.permCongrHom (MulAction.toPermHom G (G ⧸ S) g⁻¹)

private theorem rightCosetPerm_apply (S : Subgroup G) (g : G) (q : RightCosets S) :
    rightCosetPerm S g q = Quotient.mk'' (q.out * g) := by
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel S
  apply e.injective
  -- The transported permutation acts by left translation after coset inversion.
  change e (e.symm (g⁻¹ • e q)) = _
  rw [Equiv.apply_symm_apply,
    show e q = QuotientGroup.mk q.out⁻¹ from
      QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply q,
    MulAction.Quotient.smul_mk, smul_eq_mul,
    show e (Quotient.mk'' (q.out * g)) = QuotientGroup.mk (q.out * g)⁻¹ from rfl,
    mul_inv_rev]

private theorem rightCosetPerm_pow (S : Subgroup G) {g : G} {m : ℕ} (h : g ^ m = 1) :
    rightCosetPerm S g ^ m = 1 := by
  unfold rightCosetPerm
  dsimp only
  rw [← map_pow, ← map_pow, inv_pow, h, inv_one, map_one, map_one]

private theorem rightCosetConj_mem_iff (S : Subgroup G) (g : G) (q : RightCosets S) :
    q.out * g * q.out⁻¹ ∈ S ↔ Quotient.mk'' (q.out * g) = q := by
  rw [← Quotient.out_eq' q, Quotient.eq'', QuotientGroup.rightRel_apply]
  simp only [Quotient.out_eq', mul_inv_rev, ← mul_assoc]
  exact ⟨fun h => by simpa [mul_assoc] using S.inv_mem h, fun h => by
    simpa [mul_assoc] using S.inv_mem h⟩

private theorem rightCosetFactor_eq_of_fixed (S : Subgroup G) (g : G) (q : RightCosets S)
    (hfix : Quotient.mk'' (q.out * g) = q) :
    TauCeti.Rep.rightCosetFactor (S := S) (q.out * g) =
      ⟨q.out * g * q.out⁻¹, (rightCosetConj_mem_iff S g q).mpr hfix⟩ := by
  apply Subtype.ext
  have h := TauCeti.Rep.rightCosetFactor_mul_out (S := S) (q.out * g)
  rw [hfix] at h
  exact eq_mul_inv_of_mul_eq h

end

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
    (if rightCosetPerm S g q = q then
      ((A.ρ a).charpoly.roots.map (rootsOfUnityLift τ)).sum else 0) =
        Function.indTerm (A.ρ.brauerCharacter p τ) g q.out⁻¹ := by
  classical
  dsimp only
  rw [rightCosetPerm_apply, Function.indTerm_apply]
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

/-- At a `p`-regular element of order dividing the order of the chosen primitive roots, the
Brauer character of an induced representation is the induced class function of the Brauer
character of the original representation. This coset formula applies to finite-index
subgroups and does not require invertibility of the subgroup order. -/
theorem ind_brauerCharacter_eq_indClassFun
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
      f x q = A' q (x (rightCosetPerm S g q)) := by
    rw [rightCosetPerm_apply]
    have he := congrFun (e.apply_symm_apply x) (Quotient.mk'' (q.out * g))
    exact (TauCeti.Rep.indSubtypeEquivPi_ρ_apply A g (e.symm x) q).trans (congrArg (A' q) he)
  have hpow : f ^ m = 1 := by
    let ρ' := e.conjRingEquiv.toMonoidHom.comp (Rep.ind S.subtype A).ρ
    -- The two conjugation equivalences have the same underlying map.
    change ρ' g ^ m = 1
    rw [← map_pow, hgm, map_one]
  rw [Representation.brauerCharacter_of_coprime p τ _ hg, ← LinearEquiv.charpoly_conj e]
  -- In the right-coset coordinates this is the lifted characteristic-root sum of `f`.
  change (f.charpoly.roots.map (rootsOfUnityLift τ)).sum = _
  rw [liftedRootsSum_eq_sum_fixed_of_weightedPerm τ (rightCosetPerm S g)
    (rightCosetPerm_pow S hgm) A' f hf hpow]
  let φ := A.ρ.brauerCharacter p τ
  have hφ : φ ∈ ClassFunction L S :=
    ClassFunction.mem_iff.mpr (fun g h => A.ρ.brauerCharacter_conj p τ h g)
  trans (∑ q : RightCosets S, Function.indTerm φ g q.out⁻¹)
  · apply Finset.sum_congr rfl
    intro q _
    have hterm := brauerCharacter_rightCoset_term p τ A hg q
    by_cases h : rightCosetPerm S g q = q <;>
      simpa only [h, ite_true, ite_false, A', φ] using hterm
  rw [Subgroup.indClassFun_apply]
  apply Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)
  intro q
  rw [← Function.indTerm_apply]
  refine Function.indTerm_eq_of_mk_eq _ hφ _ _ _ ?_
  let eQ := QuotientGroup.quotientRightRelEquivQuotientLeftRel S
  exact (QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply q).symm.trans
    (Quotient.out_eq' (eQ q)).symm

/-- The Brauer character of an induced representation at a `p`-regular element is the group
sum of the conjugate character values divided by the order of the subgroup. The division
takes place in the characteristic-zero coefficient field of the lifted character. -/
theorem ind_brauerCharacter_eq_inv_mul_sum [Fintype G] [CharZero L]
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (A : Rep.{u} k S) [FiniteDimensional k A] {g : G}
    (hg : p.Coprime (orderOf g)) (hm : orderOf g ∣ m) :
    (Rep.ind S.subtype A).ρ.brauerCharacter p τ g =
      let := Classical.decPred (· ∈ S)
      (Nat.card S : L)⁻¹ * ∑ x : G, if h : x * g * x⁻¹ ∈ S then
        A.ρ.brauerCharacter p τ (⟨x * g * x⁻¹, h⟩ : S) else 0 := by
  classical
  dsimp only
  rw [ind_brauerCharacter_eq_indClassFun p τ A hg hm,
    Subgroup.indClassFun_eq_natCard_inv_mul_sum S
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (ClassFunction.mem_iff.mpr (fun g h => A.ρ.brauerCharacter_conj p τ h g))]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv G)
  intro x
  simp

end

end TauCeti
