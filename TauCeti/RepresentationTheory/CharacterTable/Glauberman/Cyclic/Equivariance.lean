/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Transport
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

The transport lemmas `TauCeti.cyclicCorrespondent_comp_mulEquiv_symm` and
`TauCeti.cyclicCorrespondentInv_comp_mulEquiv_symm` also allow compatible automorphisms of the
acting group and the group acted on. They apply to cyclic quotient factors of a normal series,
where an ambient operator acts by conjugation on the quotient.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Lemma 4, p. 1476.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

section Transport

variable {k Γ A : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group A]
  [MulDistribMulAction A Γ] [Finite Γ] [Finite A] [IsCyclic A]

omit [Finite Γ] [Finite A] [IsCyclic A] in
/-- If `β` intertwines the action of `a` with that of `γ a`, then `β⁻¹` intertwines the action
of `a` with that of `γ⁻¹ a`. -/
private theorem symm_smul_of_trans_eq (β : Γ ≃* Γ) (γ : A ≃* A)
    (hc : ∀ a : A, ((MulDistribMulAction.toMulAut A Γ) a).trans β =
      β.trans ((MulDistribMulAction.toMulAut A Γ) (γ a))) (a : A) (g : Γ) :
    β.symm (a • g) = γ.symm.toMonoidHom a • β.symm g := by
  apply β.injective
  simpa using (congrArg (fun e : Γ ≃* Γ => e (β.symm g)) (hc (γ.symm a))).symm

omit [Finite Γ] [Finite A] [IsCyclic A] in
/-- If `δ` is `β` on the fixed subgroup, then `δ⁻¹` is `β⁻¹` there. -/
private theorem coe_symm_of_coe_eq (β : Γ ≃* Γ)
    (δ : FixedPoints.subgroup A Γ ≃* FixedPoints.subgroup A Γ)
    (hδ : ∀ t, (δ t : Γ) = β (t : Γ)) (t : FixedPoints.subgroup A Γ) :
    β.symm (t : Γ) = (δ.symm t : Γ) := by
  apply β.injective
  rw [← hδ, δ.apply_symm_apply, β.apply_symm_apply]

/-- The cyclic correspondence commutes with compatible automorphisms of the group acted on,
the acting group, and its fixed subgroup. The compatibility with the acting group allows an
automorphism to permute the operators, as happens for conjugation on a normal factor. -/
theorem cyclicCorrespondent_comp_mulEquiv_symm
    (hcop : (Nat.card Γ).Coprime (Nat.card A))
    (β : Γ ≃* Γ) (γ : A ≃* A)
    (hc : ∀ a : A, ((MulDistribMulAction.toMulAut A Γ) a).trans β =
      β.trans ((MulDistribMulAction.toMulAut A Γ) (γ a)))
    (δ : FixedPoints.subgroup A Γ ≃* FixedPoints.subgroup A Γ)
    (hδ : ∀ t, (δ t : Γ) = β (t : Γ))
    {χ : Γ → k} (hχ : χ ∈ invariantIrreducibleCharacters k A Γ) :
    cyclicCorrespondent A (χ ∘ β.symm) = cyclicCorrespondent A χ ∘ δ.symm :=
  funext fun t ↦ cyclicCorrespondent_comp_mulEquiv_apply hcop γ.symm.surjective
    (symm_smul_of_trans_eq β γ hc) hχ (coe_symm_of_coe_eq β δ hδ t)

/-- The inverse cyclic correspondence commutes with compatible automorphisms. In particular,
this transports an irreducible character through a cyclic quotient of a normal series. -/
theorem cyclicCorrespondentInv_comp_mulEquiv_symm
    (hcop : (Nat.card Γ).Coprime (Nat.card A))
    (β : Γ ≃* Γ) (γ : A ≃* A)
    (hc : ∀ a : A, ((MulDistribMulAction.toMulAut A Γ) a).trans β =
      β.trans ((MulDistribMulAction.toMulAut A Γ) (γ a)))
    (δ : FixedPoints.subgroup A Γ ≃* FixedPoints.subgroup A Γ)
    (hδ : ∀ t, (δ t : Γ) = β (t : Γ))
    {η : FixedPoints.subgroup A Γ → k}
    (hη : η ∈ irreducibleCharacters k (FixedPoints.subgroup A Γ)) :
    cyclicCorrespondentInv A (η ∘ δ.symm) = cyclicCorrespondentInv A η ∘ β.symm :=
  cyclicCorrespondentInv_comp_mulEquiv hcop γ.symm.surjective (symm_smul_of_trans_eq β γ hc) hη
    fun x _ hx ↦ congrArg η (Subtype.ext ((coe_symm_of_coe_eq β δ hδ x).symm.trans hx))

end Transport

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
  exact congrFun (cyclicCorrespondent_comp_mulEquiv_symm hcop
    (MulDistribMulAction.toMulAut B Γ b) (MulAut.conjNormal b)
    (toMulAut_trans_conjNormal b)
    (MulDistribMulAction.toMulAut B (FixedPoints.subgroup A Γ) b)
    (fun t => coe_smul_fixedPoints_subgroup b t) hχ) t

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
  exact congrFun (cyclicCorrespondentInv_comp_mulEquiv_symm hcop
    (MulDistribMulAction.toMulAut B Γ b) (MulAut.conjNormal b)
    (toMulAut_trans_conjNormal b)
    (MulDistribMulAction.toMulAut B (FixedPoints.subgroup A Γ) b)
    (fun t => coe_smul_fixedPoints_subgroup b t) hη) g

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
