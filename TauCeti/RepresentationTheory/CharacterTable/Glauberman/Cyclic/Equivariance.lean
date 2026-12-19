/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# Equivariance of the cyclic Glauberman correspondence

Suppose a group `B` acts by automorphisms on a finite group `Γ`, and `A` is a finite cyclic
normal subgroup of `B` of order coprime to `|Γ|`. Glauberman's cyclic correspondence commutes
with `B`: twisting an `A`-invariant irreducible character by `b ∈ B` twists its correspondent
by the same element on `C_Γ(A)`. There is no finiteness or coprimality assumption on `B`.

This equivariance allows cyclic correspondences for normal factors to be composed while
preserving invariance under an ambient group. The inverse correspondence is equivariant too:
an irreducible character of the fixed subgroup invariant under `B ⧸ A` lifts to a
`B`-invariant irreducible character of `Γ`. Thus the cyclic correspondence restricts to a
bijection on these invariant irreducible characters.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Lemma 4, p. 1476.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ B : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group B]
  [MulDistribMulAction B Γ] [Finite Γ] {A : Subgroup B} [A.Normal] [Finite A] [IsCyclic A]

/-- Twisting by an element of an ambient group commutes with the cyclic Glauberman
correspondence for a normal cyclic subgroup of coprime order (Glauberman's Lemma 4).
The action on functions is the left action `χ ↦ (g ↦ χ (b⁻¹ • g))`. -/
theorem cyclicCorrespondent_comp_inv_smul (hcop : (Nat.card Γ).Coprime (Nat.card A))
    {χ : Γ → k} (hχ : χ ∈ invariantIrreducibleCharacters k A Γ) (b : B)
    (t : FixedPoints.subgroup A Γ) :
    cyclicCorrespondent A (fun g => χ (b⁻¹ • g)) t =
      cyclicCorrespondent A χ (b⁻¹ • t) := by
  have hχirr := (mem_invariantIrreducibleCharacters_iff.1 hχ).1
  have hχinv := (mem_invariantIrreducibleCharacters_iff.1 hχ).2
  let β := MulDistribMulAction.toMulAut B Γ b
  let γ : A ≃* A := MulAut.conjNormal b
  have hc : ∀ a : A, ((MulDistribMulAction.toMulAut A Γ) a).trans β =
      β.trans ((MulDistribMulAction.toMulAut A Γ) (γ a)) := by
    intro a
    ext g
    simp [β, γ, MulAut.conjNormal_apply, Subgroup.smul_def, mul_smul]
  let α := SemidirectProduct.congr β γ hc
  let δ := MulDistribMulAction.toMulAut B (FixedPoints.subgroup A Γ) b
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension
    (φ := MulDistribMulAction.toMulAut A Γ) hcop hχirr hχinv
  have hαl (g : Γ) : α.symm (inl g) = inl (β.symm g) := by
    ext <;> simp [α]
  have hαr (a : A) : α.symm (inr a) = inr (γ.symm a) := by
    ext <;> simp [α]
  have hψ' := hψ.comp_mulEquiv_symm α β
    (fun g => by rw [← MulEquiv.eq_symm_apply, hαl, MulEquiv.symm_apply_apply])
    (fun a => ⟨γ.symm a, by rw [← MulEquiv.eq_symm_apply, hαr]⟩)
  have hirr := β.symm.comp_mem_irreducibleCharacters_iff.2 hχirr
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ => ha x
  have hγa : zpowers (γ.symm a) = ⊤ := by
    simpa only [MulEquiv.coe_toMonoidHom, ha',
      Subgroup.map_top_of_surjective γ.symm.toMonoidHom γ.symm.surjective] using
      (γ.symm.toMonoidHom.map_zpowers a).symm
  obtain ⟨ε, hε⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop hχirr
  have heq := (hψ'.cyclicCorrespondent_eq_iff hcop hirr ha').2
    ⟨δ.symm.comp_mem_irreducibleCharacters_iff.2
      (cyclicCorrespondent_mem_irreducibleCharacters hcop hχ), ε, fun x => by
        simp only [Function.comp_apply, map_mul, hαl, hαr]
        exact hε (γ.symm a) hγa (δ.symm x)⟩
  exact congrFun heq t

/-- The cyclic correspondent of an ambient-invariant irreducible character is invariant under
the quotient action on the fixed subgroup. -/
theorem cyclicCorrespondent_mem_invariantIrreducibleCharacters_quotient
    (hcop : (Nat.card Γ).Coprime (Nat.card A)) {χ : Γ → k}
    (hχ : χ ∈ invariantIrreducibleCharacters k B Γ) :
    cyclicCorrespondent A χ ∈
      invariantIrreducibleCharacters k (B ⧸ A) (FixedPoints.subgroup A Γ) := by
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  have hχA : χ ∈ invariantIrreducibleCharacters k A Γ :=
    mem_invariantIrreducibleCharacters_iff.2
      ⟨hχirr, fun a g => hχinv (a : B) g⟩
  refine mem_invariantIrreducibleCharacters_iff.2
    ⟨cyclicCorrespondent_mem_irreducibleCharacters hcop hχA, ?_⟩
  intro q t
  induction q using QuotientGroup.induction_on with
  | H b =>
    have h := cyclicCorrespondent_comp_inv_smul hcop hχA b⁻¹ t
    simp only [inv_inv] at h
    have hfun : (fun g => χ (b • g)) = χ := by
      funext g
      exact hχinv b g
    rw [quotient_smul_fixedPoints_subgroup]
    rw [hfun] at h
    exact h.symm

/-- The inverse cyclic correspondence commutes with twisting by an ambient automorphism.
This is the inverse form of Glauberman's Lemma 4, used when lifting characters down a
normal series. -/
theorem cyclicCorrespondentInv_comp_inv_smul (hcop : (Nat.card Γ).Coprime (Nat.card A))
    {η : FixedPoints.subgroup A Γ → k}
    (hη : η ∈ irreducibleCharacters k (FixedPoints.subgroup A Γ)) (b : B) (g : Γ) :
    cyclicCorrespondentInv A (fun t => η (b⁻¹ • t)) g =
      cyclicCorrespondentInv A η (b⁻¹ • g) := by
  have hχ := cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop hη
  let := MulAction.compHom (irreducibleCharacters k Γ) (MulDistribMulAction.toMulAut B Γ)
  let χ : irreducibleCharacters k Γ :=
    ⟨cyclicCorrespondentInv A η, invariantIrreducibleCharacters_subset_irreducibleCharacters hχ⟩
  have htw : (fun g => cyclicCorrespondentInv A η (b⁻¹ • g)) ∈
      invariantIrreducibleCharacters k A Γ := by
    exact (coe_mem_invariantIrreducibleCharacters_iff (b • χ)).2
      (smul_mem_fixedPoints_of_normal (H := A) b
        ((coe_mem_invariantIrreducibleCharacters_iff χ).1 hχ))
  have heq : cyclicCorrespondent A (fun g => cyclicCorrespondentInv A η (b⁻¹ • g)) =
      (fun t => η (b⁻¹ • t)) := by
    funext t
    rw [cyclicCorrespondent_comp_inv_smul hcop hχ,
      cyclicCorrespondent_cyclicCorrespondentInv hcop hη]
  have h := cyclicCorrespondentInv_cyclicCorrespondent hcop htw
  rw [heq] at h
  exact congrFun h g

/-- Lifting a quotient-invariant irreducible character through the cyclic correspondence
produces an ambient-invariant irreducible character. No finiteness or coprimality of the
ambient group is required. -/
theorem cyclicCorrespondentInv_mem_invariantIrreducibleCharacters_of_quotient
    (hcop : (Nat.card Γ).Coprime (Nat.card A)) {η : FixedPoints.subgroup A Γ → k}
    (hη : η ∈ invariantIrreducibleCharacters k (B ⧸ A) (FixedPoints.subgroup A Γ)) :
    cyclicCorrespondentInv A η ∈ invariantIrreducibleCharacters k B Γ := by
  rw [mem_invariantIrreducibleCharacters_iff] at hη
  refine mem_invariantIrreducibleCharacters_iff.2
    ⟨(mem_invariantIrreducibleCharacters_iff.1
      (cyclicCorrespondentInv_mem_invariantIrreducibleCharacters hcop hη.1)).1, ?_⟩
  intro b g
  have hfun : (fun t => η (b • t)) = η := by
    funext t
    simpa only [quotient_smul_fixedPoints_subgroup] using hη.2 (QuotientGroup.mk b) t
  have h := cyclicCorrespondentInv_comp_inv_smul hcop hη.1 b⁻¹ g
  simpa only [inv_inv, hfun] using h.symm

/-- The cyclic correspondence for a normal subgroup restricts to a bijection between the
ambient-invariant irreducible characters and the quotient-invariant irreducible characters
of its fixed subgroup. This is the bijection used at a step of a normal series. -/
theorem cyclicCorrespondent_bijOn_invariantIrreducibleCharacters_quotient
    (hcop : (Nat.card Γ).Coprime (Nat.card A)) :
    Set.BijOn (cyclicCorrespondent A) (invariantIrreducibleCharacters k B Γ)
      (invariantIrreducibleCharacters k (B ⧸ A) (FixedPoints.subgroup A Γ)) := by
  have hinv : Set.InvOn (cyclicCorrespondentInv A) (cyclicCorrespondent A)
      (invariantIrreducibleCharacters k A Γ) (irreducibleCharacters k (FixedPoints.subgroup A Γ)) :=
    ⟨fun _ hχ => cyclicCorrespondentInv_cyclicCorrespondent hcop hχ,
      fun _ hη => cyclicCorrespondent_cyclicCorrespondentInv hcop hη⟩
  have hinv' := hinv.mono
    (fun χ (hχ : χ ∈ invariantIrreducibleCharacters k B Γ) =>
      mem_invariantIrreducibleCharacters_iff.2
        ⟨(mem_invariantIrreducibleCharacters_iff.1 hχ).1,
          fun a g => (mem_invariantIrreducibleCharacters_iff.1 hχ).2 (a : B) g⟩)
    (invariantIrreducibleCharacters_subset_irreducibleCharacters (S := B ⧸ A))
  exact hinv'.bijOn
    (fun _ hχ => cyclicCorrespondent_mem_invariantIrreducibleCharacters_quotient hcop hχ)
    (fun _ hη => cyclicCorrespondentInv_mem_invariantIrreducibleCharacters_of_quotient hcop hη)

end TauCeti
