/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.GroupTheory.CoprimeAction.FixedPoints
public import TauCeti.Examples.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Quaternion
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Family

/-!
# Checks for the Glauberman correspondence

These examples compute the Glauberman correspondent `χ*` in two cases, for every family `π`
satisfying the laws of `TauCeti.IsGlaubermanFamily`.

* `S = C₃` acting on `Γ = Q₈` through `quaternionCycle`, `i ↦ j ↦ k ↦ i`, as in `SL(2, 3)`. The
  fixed subgroup is `C = {±1}`, and the correspondent of the two-dimensional character `χ₂` is the
  sign character of `C`. It is not the restriction of `χ₂`, which is twice the sign character.
* `S = C₂` swapping the factors of `Γ = A × A`, for a finite group `A` of odd order. The fixed
  subgroup is the diagonal, and for a linear character `ψ` of `A` the correspondent of
  `(a, b) ↦ ψ(a) ψ(b)` takes the value `ψ(a)²` at `(a, a)`, which differs from
  `ψ(a)` unless `ψ(a) = 1`.
-/

public section

open QuaternionGroup SemidirectProduct

namespace TauCeti.Examples.RepresentationTheory.GlaubermanFamily

variable {π : ∀ (Γ S : Type) [Group Γ] [Group S] [MulDistribMulAction S Γ],
  (Γ → ℂ) → FixedPoints.subgroup S Γ → ℂ}

section Quaternion

open Automorphism CanonicalExtensionQuaternion NormalizedExtensionQuaternion

/-- The values `-1` and `1` of the canonical extension of `χ₂` at the generator `s` of `C₃` and at
`-s`, for an action written as any homomorphism equal to the inclusion of `C₃` in `MulAut Q₈`. -/
theorem canonicalExtension_apply_of_eq_subtype
    {φ : quaternionCycleGroup →* MulAut (QuaternionGroup 2)} (hφ : φ = quaternionCycleGroup.subtype)
    {ψ : QuaternionGroup 2 ⋊[φ] quaternionCycleGroup → ℂ} (hψ : IsCanonicalExtension φ χ₂ ψ) :
    ψ (inr cycleGen) = -1 ∧ ψ (inr cycleGen * inl (a 2)) = 1 := by
  subst hφ
  rw [isCanonicalExtension_iff_eq.1 hψ, Representation.char_mul_comm]
  exact ⟨character_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _),
    character_inl_a_two_mul_inr_cycleGen _ naturalRep_inl (det_naturalRep_inr _)⟩

/-- **`χ₂* = sgn` for `SL(2, 3)`**: every Glauberman family sends the two-dimensional character of
`Q₈` to the character of `{±1}` with values `1` and `-1`. -/
example (hπ : IsGlaubermanFamily π)
    (z : FixedPoints.subgroup quaternionCycleGroup (QuaternionGroup 2))
    (hz : (z : QuaternionGroup 2) = a 2) :
    π (QuaternionGroup 2) quaternionCycleGroup χ₂ 1 = 1 ∧
      π (QuaternionGroup 2) quaternionCycleGroup χ₂ z = -1 := by
  have hφ : MulDistribMulAction.toMulAut quaternionCycleGroup (QuaternionGroup 2) =
      quaternionCycleGroup.subtype := by
    refine MonoidHom.ext fun s ↦ MulEquiv.ext fun g ↦ ?_
    rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
      Subgroup.smul_def, MulAut.smul_def, Subgroup.subtype_apply]
  have hinv (s : quaternionCycleGroup) (g : QuaternionGroup 2) : χ₂ (s • g) = χ₂ g := by
    rw [Subgroup.smul_def, MulAut.smul_def]
    exact character_quaternionGroupTwoRep_mulAut_apply _ g
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension
    (φ := MulDistribMulAction.toMulAut quaternionCycleGroup (QuaternionGroup 2))
    coprime_card χ₂_mem_irreducibleCharacters hinv
  obtain ⟨h1, h2⟩ := canonicalExtension_apply_of_eq_subtype hφ hψ
  obtain ⟨ε, hε⟩ := hπ.exists_sign_mul_apply coprime_card χ₂_mem_irreducibleCharacters hψ
  -- `C = {±1}` is commutative, so the correspondent has degree `1`; this fixes the sign.
  have : IsMulCommutative (FixedPoints.subgroup quaternionCycleGroup (QuaternionGroup 2)) := by
    refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    rcases (mem_fixedPoints_subgroup_quaternionCycleGroup_iff _).1 x.property with hx | hx <;>
    rcases (mem_fixedPoints_subgroup_quaternionCycleGroup_iff _).1 y.property with hy | hy <;>
    simp [hx, hy]
  have hdeg := apply_one_eq_one_of_mem_irreducibleCharacters_of_isMulCommutative
    ((hπ.bijOn _ _ coprime_card).mapsTo
      (mem_invariantIrreducibleCharacters_iff.2 ⟨χ₂_mem_irreducibleCharacters, hinv⟩))
  have hgen : Subgroup.zpowers cycleGen = ⊤ := Subgroup.zpowers_mk_self_eq_top _
  have e1 := hε _ hgen 1
  have e2 := hε _ hgen z
  rw [OneMemClass.coe_one, map_one, mul_one, h1, hdeg, mul_one] at e1
  rw [hz, h2, ← e1] at e2
  exact ⟨hdeg, by linear_combination e2⟩

end Quaternion

section Swap

open TauCeti.Examples.GroupTheory.CoprimeActionFixedPoints

variable {A : Type} [Group A]

/-- **The swap on `A × A`**: for `A` of odd order and a linear character `ψ` of `A`, every
Glauberman family sends `(a, b) ↦ ψ(a) ψ(b)` to `(a, a) ↦ ψ(a)²`. -/
example [Finite A] (hA : Odd (Nat.card A)) (hπ : IsGlaubermanFamily π) (ψ : A →* ℂˣ)
    (x : FixedPoints.subgroup (swapGroup A) (A × A)) :
    π (A × A) (swapGroup A) (fun y ↦ (ψ y.1 : ℂ) * ψ y.2) x = (ψ (x : A × A).1 : ℂ) ^ 2 := by
  have hcop : (Nat.card (A × A)).Coprime (Nat.card (swapGroup A)) := by
    rw [Nat.card_prod]
    exact (Nat.Coprime.mul_left hA.coprime_two_right hA.coprime_two_right).coprime_dvd_right
      natCard_swapGroup_dvd
  have hS : IsPGroup 2 (swapGroup A) := .of_card_dvd_pow (n := 1) natCard_swapGroup_dvd
  -- `(a, b) ↦ ψ(a) ψ(b)` is a linear character `f`, and it is invariant under the swap.
  let f : A × A →* ℂˣ := ψ.comp (MonoidHom.fst A A) * ψ.comp (MonoidHom.snd A A)
  have hf (y : A × A) : (f y : ℂ) = ψ y.1 * ψ y.2 := by simp [f]
  have hinv : (fun y ↦ (f y : ℂ)) ∈ invariantIrreducibleCharacters ℂ (swapGroup A) (A × A) := by
    refine (coe_mem_invariantIrreducibleCharacters_zpowers_iff (swapAut A)
      ⟨_, f.coe_mem_irreducibleCharacters⟩).2 (Subtype.ext (funext fun y ↦ ?_))
    rw [MulAut.smul_irreducibleCharacters_apply, MulAut.inv_def]
    simp [hf, mul_comm]
  -- Its restriction to the diagonal is irreducible, of multiplicity `1`, which is odd.
  have hres := (f.comp (FixedPoints.subgroup (swapGroup A) (A × A)).subtype)
    |>.coe_mem_irreducibleCharacters
  have hmult : (Nat.card (FixedPoints.subgroup (swapGroup A) (A × A)) : ℂ)⁻¹ *
      ∑ᶠ t : FixedPoints.subgroup (swapGroup A) (A × A),
        (f t : ℂ) * (f.comp (FixedPoints.subgroup (swapGroup A) (A × A)).subtype) t⁻¹ =
          (1 : ℕ) := by
    let _ := Fintype.ofFinite (FixedPoints.subgroup (swapGroup A) (A × A))
    rw [finsum_eq_sum_of_fintype, Nat.cast_one]
    exact (congrArg _ (sum_mul_inv_self_of_mem_irreducibleCharacters hres)).trans
      (inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  have h := (not_dvd_restrict_pairing_iff_eq_glaubermanCorrespondent hS hcop hinv hres hmult).1
    (by decide)
  simp only [← hf]
  rw [hπ.apply_eq_glaubermanCorrespondent hcop hinv, ← h]
  dsimp only
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hf,
    ← (mem_fixedPoints_subgroup_swapGroup_iff _).1 x.property, sq]

end Swap

end TauCeti.Examples.RepresentationTheory.GlaubermanFamily
