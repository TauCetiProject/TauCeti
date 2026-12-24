/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Quaternion
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Degree.Bound
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Independence

/-!
# Checks for the degree relations of the Glauberman correspondence

Let `S = C₃` act on `Γ = Q₈` through the automorphism `quaternionCycle`, `i ↦ j ↦ k ↦ i`, as in
`SL(2, 3)`. The fixed subgroup is `C = {±1}`, of index `4`.

* The two-dimensional character `χ₂` of `Q₈` has a correspondent `χ₂*` of degree `1`. So
  `χ₂*(1) = 1` divides `χ₂(1) = 2`, which divides `|Γ : C| χ₂*(1) = 4`, while `χ₂(1)` does not
  divide `χ₂*(1)`.
* The divisibility `Λ(θ)(1) ∣ |Γ : C| θ(1)` of the degree bound cannot be reversed: for `θ = 1`,
  `|Γ : C| θ(1) = 4` does not divide `Λ(θ)(1) = 1`.
-/

public section

open QuaternionGroup

namespace TauCeti.Examples.RepresentationTheory.GlaubermanDegree

open Automorphism CanonicalExtensionQuaternion

/-- The fixed subgroup `{±1}` of `C₃` on `Q₈`. -/
abbrev C : Subgroup (QuaternionGroup 2) :=
  FixedPoints.subgroup quaternionCycleGroup (QuaternionGroup 2)

/-- `|{±1}| = 2`. -/
theorem natCard_C : Nat.card C = 2 := by
  have h : (C : Set (QuaternionGroup 2)) = ({1, a 2} : Finset (QuaternionGroup 2)) := by
    ext g
    rw [SetLike.mem_coe, mem_fixedPoints_subgroup_quaternionCycleGroup_iff]
    simp
  rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- `{±1}` has index `4` in `Q₈`. -/
theorem index_C : C.index = 4 := by
  have h := C.card_mul_index
  rw [natCard_C, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
  omega

/-- `{±1}` is commutative. -/
instance isMulCommutative_C : IsMulCommutative C :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic C := isCyclic_of_prime_card natCard_C
  inferInstance

/-- The two-dimensional character of `Q₈` is invariant under `C₃`. -/
theorem χ₂_mem_invariantIrreducibleCharacters : χ₂ ∈
    invariantIrreducibleCharacters ℂ quaternionCycleGroup (QuaternionGroup 2) :=
  mem_invariantIrreducibleCharacters_iff.2 ⟨χ₂_mem_irreducibleCharacters,
    fun s g ↦ character_quaternionGroupTwoRep_mulAut_apply (s : MulAut (QuaternionGroup 2)) g⟩

/-- **The degrees for `SL(2, 3)`**: `χ₂(1) = 2` and `χ₂*(1) = 1`. -/
theorem χ₂_one_and_cyclicCorrespondent_one : χ₂ 1 = 2 ∧
    cyclicCorrespondent quaternionCycleGroup χ₂ 1 = 1 :=
  ⟨by simp, apply_one_eq_one_of_mem_irreducibleCharacters_of_isMulCommutative
    (cyclicCorrespondent_mem_irreducibleCharacters coprime_card
      χ₂_mem_invariantIrreducibleCharacters)⟩

/-- `χ₂(1) = 2` does not divide `χ₂*(1) = 1`: the divisibility of degrees cannot be reversed. -/
example : ¬ ∃ q : ℕ, cyclicCorrespondent quaternionCycleGroup χ₂ 1 = q * χ₂ 1 := by
  rintro ⟨q, hq⟩
  rw [χ₂_one_and_cyclicCorrespondent_one.1, χ₂_one_and_cyclicCorrespondent_one.2] at hq
  have : 1 = q * 2 := by exact_mod_cast hq
  omega

/-- **`χ₂` is the Glauberman lift of `χ₂*`**, and the degree bound for it reads `2 ∣ 4 · 1`. -/
example (s : GroupCompositionSeries quaternionCycleGroup) :
    s.glaubermanLift (cyclicCorrespondent quaternionCycleGroup χ₂) = χ₂ ∧
      (C.index : ℂ) * cyclicCorrespondent quaternionCycleGroup χ₂ 1 = (2 : ℕ) * χ₂ 1 := by
  refine ⟨?_, ?_⟩
  · rw [s.glaubermanLift_eq_cyclicCorrespondentInv coprime_card
      (cyclicCorrespondent_mem_irreducibleCharacters coprime_card
        χ₂_mem_invariantIrreducibleCharacters),
      cyclicCorrespondentInv_cyclicCorrespondent coprime_card
        χ₂_mem_invariantIrreducibleCharacters]
  · rw [χ₂_one_and_cyclicCorrespondent_one.1, χ₂_one_and_cyclicCorrespondent_one.2, index_C]
    norm_num

/-- **The degree bound cannot be reversed**: for the trivial character `χ` of `Q₈`,
`|Γ : C| χ*(1) = 4` does not divide `χ(1) = 1`. -/
example : ¬ ∃ q : ℕ, (1 : ℂ) = q * ((C.index : ℂ) *
    cyclicCorrespondent quaternionCycleGroup (fun _ : QuaternionGroup 2 ↦ (1 : ℂ)) 1) := by
  rintro ⟨q, hq⟩
  rw [apply_one_eq_one_of_mem_irreducibleCharacters_of_isMulCommutative
    (cyclicCorrespondent_mem_irreducibleCharacters coprime_card
      (mem_invariantIrreducibleCharacters_iff.2 ⟨one_mem_irreducibleCharacters, fun _ _ ↦ rfl⟩)),
    index_C] at hq
  have : 1 = q * 4 := by exact_mod_cast (by simpa using hq : (1 : ℂ) = q * 4)
  omega

end TauCeti.Examples.RepresentationTheory.GlaubermanDegree
