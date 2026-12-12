/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Values
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.GroupTheory.SemidirectProduct.CyclicCoset
import TauCeti.RepresentationTheory.CharacterTable.Coset.Orthogonality
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.CharacterTable.Gallagher

/-!
# The sign of the canonical extension on a generator coset

Let a finite cyclic group `S` act on a finite group `Γ` with coprime orders, let
`C = FixedPoints.subgroup S Γ` be the fixed-point subgroup, and let `ψ` be the canonical extension
(`TauCeti.IsCanonicalExtension`) to `Γ ⋊ S` of an `S`-invariant irreducible character `χ` of `Γ`,
over an algebraically closed field of characteristic zero. Glauberman's Theorem 3 says that there
are a unique sign `ε = ±1` and a unique irreducible character `χ*` of `C` with
`ψ (a t) = ε χ*(t)` for every generator `a` of `S` and every `t ∈ C`
(`TauCeti.IsCanonicalExtension.existsUnique_sign_mul_irreducibleCharacter`). For
`SL(2, 3) = Q₈ ⋊ C₃` and the two-dimensional character of `Q₈`, `ε = -1` and `χ*` is the sign
character of `C = {±1}`.

The proof follows Glauberman. Fix a generator `a`; the function `f : t ↦ ψ (a t)` is a class
function on `C`, since `a` commutes with `C`.

* `f` has norm `1`. As `ψ` restricts irreducibly to `Γ`, its self-pairing over the coset `a Γ` is
  `|Γ|` (`Representation.sum_character_mul_mul_character_mul_inv_eq_card`). Each element of the
  coset is conjugate under `Γ` to some `a t` with `t ∈ C`, with class sizes `|Γ : C|` times those
  in `C` (`TauCeti.natCard_nsmul_sum_inr_mul_inl_eq_of_coprime`), so the self-pairing over `a C`
  is `|C|`. A power `j` coprime to `|S|` with `a ^ j = a⁻¹` gives `ψ ((a t)⁻¹) = ψ (a t⁻¹)`
  (`TauCeti.IsCanonicalExtension.apply_inr_pow_mul_inl`), so this is the norm of `f`
  (`TauCeti.IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_natCard`).
* `f` is a virtual character of `C`. The map `(t, s) ↦ inl t * inr s` is a homomorphism
  `C × S → Γ ⋊ S`, so `ψ` pulls back to a character of `C × S`. Pairing it in the first variable
  with an irreducible character `β` of `C` leaves a virtual character of `S`
  (`TauCeti.inv_natCard_mul_sum_mul_apply_mem_virtualCharacters`) whose value at `a` is the
  pairing of `β` with `f`. That virtual character is fixed by the power maps coprime to `|S|`, so
  it is integer-valued (`TauCeti.exists_int_eq_of_forall_apply_pow_eq`).
* A virtual character of norm `1` is `±` an irreducible character
  (`TauCeti.exists_eq_irreducibleCharacter_or_neg`).

The pair `(ε, χ*)` does not depend on the generator: another generator is `a ^ j` with `j` coprime
to `|S|`, and `ψ (a ^ j t) = ψ (a t)`. It is unique because irreducible characters have positive
degree.

## Main results

* `TauCeti.IsCanonicalExtension.apply_inr_inv_mul_inl`: `ψ (s⁻¹ t) = ψ (s t)` for `t ∈ C`.
* `TauCeti.IsCanonicalExtension.inv_natCard_mul_sum_mem_virtualCharacters`: pairing the coset
  functions `t ↦ ψ (s t)` with an irreducible character of `C` gives a virtual character of `S`.
* `TauCeti.IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_natCard`: the
  norm identity `∑_{t ∈ C} ψ (a t) ψ (a t⁻¹) = |C|`.
* `TauCeti.IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_zero`: the
  canonical extensions of distinct invariant irreducible characters are orthogonal on `a C`.
* `TauCeti.IsCanonicalExtension.exists_sign_mul_irreducibleCharacter`: for a generator `a`,
  `t ↦ ψ (a t)` is `±` an irreducible character of `C`.
* `TauCeti.IsCanonicalExtension.existsUnique_sign_mul_irreducibleCharacter`: Glauberman's sign
  and cyclic correspondent, unique and the same for every generator.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 3, p. 1472.
* B. Hartley and A. Turull, *On characters of coprime operator groups and the Glauberman character
  correspondence*, J. reine angew. Math. 451 (1994), 175–219, Proposition 3.2, p. 182.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [Finite S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- On the fixed points, the canonical extension takes the same values on the cosets of `inr s`
and `inr s⁻¹`: `s⁻¹ = s ^ (|S| - 1)` and `|S| - 1` is coprime to `|S|`. -/
theorem IsCanonicalExtension.apply_inr_inv_mul_inl
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) (s : S) {t : Γ}
    (ht : t ∈ FixedPoints.subgroup S Γ) :
    ψ (inr s⁻¹ * inl t) = ψ (inr s * inl t) := by
  have hs : s ^ (Nat.card S - 1) = s⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul Nat.card_pos.ne', pow_card_eq_one'])
  have hj : (Nat.card S - 1).Coprime (Nat.card S) :=
    (Nat.coprime_self_sub_left Nat.card_pos).2 (Nat.coprime_one_left _)
  rw [← hs, hψ.apply_inr_pow_mul_inl hcop hχ hj ((FixedPoints.mem_subgroup S Γ _).1 ht s)]

/-- On the coset of `inr s`, the canonical extension takes the same value at `(inr s * inl t)⁻¹`
as at `inr s * inl t⁻¹`, for `t ∈ C`. -/
private theorem IsCanonicalExtension.apply_inv_inr_mul_inl
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) (s : S) {t : Γ}
    (ht : t ∈ FixedPoints.subgroup S Γ) :
    ψ ((inr s * inl t)⁻¹) = ψ (inr s * inl t⁻¹) := by
  rw [mul_inv_rev, ← (commute_inr_inl_of_mem_fixedPoints s ht).inv_inv.eq, ← map_inv, ← map_inv,
    hψ.apply_inr_inv_mul_inl hcop hχ s (inv_mem ht)]

omit [IsAlgClosed k] [CharZero k] [Finite Γ] [Finite S] in
/-- The canonical extension restricted to the coset of `inr s`, read on `C`, is a class function
of `C`: conjugation by `inl c` for `c ∈ C` fixes `inr s`. -/
private theorem IsCanonicalExtension.apply_inr_mul_inl_mem_classFunction {χ : Γ → k}
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) (s : S) :
    (fun t : FixedPoints.subgroup S Γ => ψ (inr s * inl (t : Γ))) ∈
      ClassFunction k (FixedPoints.subgroup S Γ) := by
  obtain ⟨-, -, n, ρ, rfl, -⟩ := isCanonicalExtension_iff.1 hψ
  refine ClassFunction.mem_iff.2 fun t c => ?_
  have hc := commute_inr_inl_of_mem_fixedPoints s c.property
  simp only [coe_mul, coe_inv, map_mul, map_inv]
  rw [← ρ.char_conj (inr s * inl (t : Γ)) (inl (c : Γ))]
  congr 1
  simp only [mul_assoc, hc.symm.left_comm]

/-- **Pairings over the generator coset reduce to `C`.** For `S` generated by `a` and of order
coprime to `|Γ|`, and canonical extensions `ψ₁` and `ψ₂`, the second of an `S`-invariant
irreducible character, the pairing of `ψ₁` and `ψ₂` over the coset `a Γ` is `|Γ : C|` times
`∑_{t ∈ C} ψ₁ (a t) ψ₂ (a t⁻¹)`. -/
private theorem IsCanonicalExtension.natCard_mul_sum_inr_mul_inl_eq [Fintype Γ]
    [Fintype (FixedPoints.subgroup S Γ)] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ₁ χ₂ : Γ → k} {ψ₁ ψ₂ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}
    (hχ₂ : χ₂ ∈ irreducibleCharacters k Γ)
    (hψ₁ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ₁ ψ₁)
    (hψ₂ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ₂ ψ₂) {a : S}
    (ha : zpowers a = ⊤) :
    (Nat.card (FixedPoints.subgroup S Γ) : k) *
        ∑ g : Γ, ψ₁ (inr a * inl g) * ψ₂ (inr a * inl g)⁻¹ =
      Nat.card Γ * ∑ t : FixedPoints.subgroup S Γ,
        ψ₁ (inr a * inl (t : Γ)) * ψ₂ (inr a * inl (t : Γ)⁻¹) := by
  have hinv (t : FixedPoints.subgroup S Γ) := hψ₂.apply_inv_inr_mul_inl hcop hχ₂ a t.property
  obtain ⟨-, -, n₁, ρ₁, rfl, -⟩ := isCanonicalExtension_iff.1 hψ₁
  obtain ⟨-, -, n₂, ρ₂, rfl, -⟩ := isCanonicalExtension_iff.1 hψ₂
  -- Each element of `a Γ` is conjugate under `Γ` to some `a t` with `t ∈ C`.
  have hred := natCard_nsmul_sum_inr_mul_inl_eq_of_coprime
    (F := fun x => ρ₁.character x * ρ₂.character x⁻¹)
    (fun z x => by rw [conj_inv, ρ₁.char_conj, ρ₂.char_conj]) ha hcop
  simp only [nsmul_eq_mul] at hred
  rw [hred]
  exact congrArg _ (Finset.sum_congr rfl fun t _ => by rw [hinv t])

/-- **The norm identity on the generator coset** (Glauberman 1968, proof of Theorem 3). For `S`
generated by `a` and of order coprime to `|Γ|`, the canonical extension `ψ` of an `S`-invariant
irreducible character satisfies `∑_{t ∈ C} ψ (a t) ψ (a t⁻¹) = |C|`. -/
theorem IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_natCard
    [Fintype (FixedPoints.subgroup S Γ)] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {a : S}
    (ha : zpowers a = ⊤) :
    ∑ t : FixedPoints.subgroup S Γ, ψ (inr a * inl (t : Γ)) * ψ (inr a * inl (t : Γ)⁻¹) =
      Nat.card (FixedPoints.subgroup S Γ) := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hred := hψ.natCard_mul_sum_inr_mul_inl_eq hcop hχ hψ ha
  obtain ⟨-, hinl, n, ρ, rfl, -⟩ := isCanonicalExtension_iff.1 hψ
  let N := (rightHom : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* S).ker
  let _ : Fintype N := Fintype.ofFinite N
  -- `ρ` restricts on `N = inl Γ` to the irreducible character `χ`.
  have hθ : (fun n : N => ρ.character n) ∈ irreducibleCharacters k N := by
    have hres : (fun n : N => ρ.character n) = χ ∘ mulEquivKerRightHom.symm := funext fun n => by
      rw [← hinl, Function.comp_apply, Function.comp_apply, ← coe_mulEquivKerRightHom_apply,
        MulEquiv.apply_symm_apply]
    rw [hres]
    exact mulEquivKerRightHom.symm.comp_mem_irreducibleCharacters_iff.2 hχ
  -- The self-pairing of `ρ` over the coset of `inr a` is `|Γ|`.
  have hΓ : ∑ g : Γ, ρ.character (inr a * inl g) * ρ.character (inr a * inl g)⁻¹ =
      Nat.card Γ := by
    rw [← card_ker_rightHom (φ := MulDistribMulAction.toMulAut S Γ),
      ← ρ.sum_character_mul_mul_character_mul_inv_eq_card N hθ (inr a)]
    exact Fintype.sum_equiv mulEquivKerRightHom.toEquiv _ _ fun g => by simp
  rw [hΓ] at hred
  have hΓ0 : (Nat.card Γ : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact mul_left_cancel₀ hΓ0 (by rw [← hred, mul_comm])

/-- **Orthogonality on the generator coset** (Glauberman 1968, proof of Theorem 3). For `S`
generated by `a` and of order coprime to `|Γ|`, the canonical extensions `ψ₁` and `ψ₂` of two
distinct `S`-invariant irreducible characters satisfy `∑_{t ∈ C} ψ₁ (a t) ψ₂ (a t⁻¹) = 0`. -/
theorem IsCanonicalExtension.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_zero
    [Fintype (FixedPoints.subgroup S Γ)] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {χ₁ χ₂ : Γ → k} {ψ₁ ψ₂ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}
    (hχ₁ : χ₁ ∈ irreducibleCharacters k Γ) (hχ₂ : χ₂ ∈ irreducibleCharacters k Γ)
    (hne : χ₁ ≠ χ₂) (hψ₁ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ₁ ψ₁)
    (hψ₂ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ₂ ψ₂) {a : S}
    (ha : zpowers a = ⊤) :
    ∑ t : FixedPoints.subgroup S Γ, ψ₁ (inr a * inl (t : Γ)) * ψ₂ (inr a * inl (t : Γ)⁻¹) = 0 := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hred := hψ₁.natCard_mul_sum_inr_mul_inl_eq hcop hχ₂ hψ₂ ha
  obtain ⟨-, hinl₁, n₁, ρ₁, rfl, -⟩ := isCanonicalExtension_iff.1 hψ₁
  obtain ⟨-, hinl₂, n₂, ρ₂, rfl, -⟩ := isCanonicalExtension_iff.1 hψ₂
  let N := (rightHom : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S →* S).ker
  let _ : Fintype N := Fintype.ofFinite N
  -- `χ₁` and `χ₂` are orthogonal on `N = inl Γ`, so `ρ₁` and `ρ₂` are orthogonal on the coset
  -- `a Γ`.
  have hpair : ∑ n : N, ρ₁.character n * ρ₂.character ↑n⁻¹ = 0 := by
    rw [← sum_mul_inv_eq_zero_of_mem_irreducibleCharacters hχ₁ hχ₂ hne, ← hinl₁, ← hinl₂]
    exact (Fintype.sum_equiv mulEquivKerRightHom.toEquiv _ _ fun g => by simp).symm
  have hΓ : ∑ g : Γ, ρ₁.character (inr a * inl g) * ρ₂.character (inr a * inl g)⁻¹ = 0 := by
    rw [← (ρ₁.forall_sum_character_mul_mul_character_mul_inv_eq_zero_iff ρ₂ N).2 hpair (inr a)]
    exact Fintype.sum_equiv mulEquivKerRightHom.toEquiv _ _ fun g => by simp
  rw [hΓ, mul_zero] at hred
  exact (mul_eq_zero.1 hred.symm).resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')

omit [IsAlgClosed k] [CharZero k] [Finite Γ] in
/-- **Pairing the coset functions with a character of `C`.** Pairing `(t, s) ↦ ψ (s t)` on
`C × S` in the first variable with an irreducible character `β` of `C` gives the virtual character
`s ↦ |C|⁻¹ ∑_{t ∈ C} β(t) ψ (s t⁻¹)` of `S`. -/
theorem IsCanonicalExtension.inv_natCard_mul_sum_mem_virtualCharacters [IsAlgClosed k]
    [CharZero k] [Fintype (FixedPoints.subgroup S Γ)]
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ)
    {β : FixedPoints.subgroup S Γ → k} (hβ : β ∈ irreducibleCharacters k _) :
    (fun s : S => (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      ∑ t, β t * ψ (inr s * inl ((t⁻¹ : FixedPoints.subgroup S Γ) : Γ))) ∈
        virtualCharacters k S := by
  -- Pull `ψ` back along `C × S → Γ ⋊ S`, `(t, s) ↦ inr s * inl t`.
  have hcomm (t : FixedPoints.subgroup S Γ) (s : S) :=
    (commute_inr_inl_of_mem_fixedPoints s t.property).symm
  let h : FixedPoints.subgroup S Γ × S →* Γ ⋊[MulDistribMulAction.toMulAut S Γ] S :=
    (inl.comp (FixedPoints.subgroup S Γ).subtype).noncommCoprod inr hcomm
  have hh (t : FixedPoints.subgroup S Γ) (s : S) : h (t, s) = inr s * inl (t : Γ) :=
    MonoidHom.noncommCoprod_apply' _ _ hcomm (t, s)
  simpa only [Function.comp_apply, hh] using inv_natCard_mul_sum_mul_apply_mem_virtualCharacters
    (comp_mem_virtualCharacters h
      (irreducibleCharacters_subset_virtualCharacters (isCanonicalExtension_iff.1 hψ).1)) hβ

/-- **The pairings of the coset function are integers.** For `a ∈ S` and an irreducible character
`β` of `C`, the pairing of `β` with `t ↦ ψ (a t)` is an integer. -/
private theorem IsCanonicalExtension.exists_characterPairing_eq_intCast
    [Fintype (FixedPoints.subgroup S Γ)] (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) (a : S)
    {β : ClassFunction k (FixedPoints.subgroup S Γ)}
    (hβ : (β : FixedPoints.subgroup S Γ → k) ∈ irreducibleCharacters k _) :
    ∃ z : ℤ, ClassFunction.characterPairing β
      ⟨_, hψ.apply_inr_mul_inl_mem_classFunction a⟩ = z := by
  -- The pairing in the first variable is fixed by the power maps coprime to `|S|`.
  obtain ⟨z, hz⟩ := exists_int_eq_of_forall_apply_pow_eq
    (hψ.inv_natCard_mul_sum_mem_virtualCharacters hβ) (fun j hj s => by
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hψ.apply_inr_pow_mul_inl hcop hχ hj
        ((FixedPoints.mem_subgroup S Γ _).1 (t⁻¹).property s)]) a
  exact ⟨z, by rw [ClassFunction.characterPairing_apply, ← hz]⟩

/-- **Glauberman's sign on a generator coset** (Glauberman 1968, Theorem 3, p. 1472). Let `a`
generate `S`, of order coprime to `|Γ|`, and let `ψ` be the canonical extension of an
`S`-invariant irreducible character of `Γ`. There are a sign `ε` and an irreducible character `β`
of `C` with `ψ (a t) = ε β(t)` for all `t ∈ C`. -/
theorem IsCanonicalExtension.exists_sign_mul_irreducibleCharacter
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {a : S}
    (ha : zpowers a = ⊤) :
    ∃ (ε : ℤˣ) (β : FixedPoints.subgroup S Γ → k), β ∈ irreducibleCharacters k _ ∧
      ∀ t : FixedPoints.subgroup S Γ, ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
  classical
  let _ : Fintype (FixedPoints.subgroup S Γ) := Fintype.ofFinite _
  have hC : (Nat.card (FixedPoints.subgroup S Γ) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let _ : Invertible (Nat.card (FixedPoints.subgroup S Γ) : k) := invertibleOfNonzero hC
  let f : ClassFunction k (FixedPoints.subgroup S Γ) :=
    ⟨_, hψ.apply_inr_mul_inl_mem_classFunction a⟩
  have hf : (f : FixedPoints.subgroup S Γ → k) ∈ virtualCharacters k _ :=
    mem_virtualCharacters_of_forall_exists_characterPairing_eq_intCast fun _ hβ =>
      hψ.exists_characterPairing_eq_intCast hcop hχ a hβ
  have hnorm : ClassFunction.characterPairing f f = 1 := by
    rw [ClassFunction.characterPairing_apply]
    simp only [f, coe_inv]
    rw [hψ.sum_apply_inr_mul_inl_mul_apply_inr_mul_inl_inv_eq_natCard hcop hχ ha,
      inv_mul_cancel₀ hC]
  obtain ⟨i, hi | hi⟩ := exists_eq_irreducibleCharacter_or_neg hf hnorm
  · exact ⟨1, _, irreducibleCharacter_mem k i, fun t => by simpa [f] using congrFun hi t⟩
  · exact ⟨-1, _, irreducibleCharacter_mem k i, fun t => by simpa [f] using congrFun hi t⟩

/-- **Glauberman's sign and cyclic correspondent** (Glauberman 1968, Theorem 3, p. 1472). Let a
finite cyclic group `S` act on `Γ` with coprime orders and let `ψ` be the canonical extension of an
`S`-invariant irreducible character of `Γ`. There is exactly one pair of a sign `ε` and an
irreducible character `β` of `C` with `ψ (a t) = ε β(t)` for every generator `a` of `S` and every
`t ∈ C`. -/
theorem IsCanonicalExtension.existsUnique_sign_mul_irreducibleCharacter [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃! p : ℤˣ × (FixedPoints.subgroup S Γ → k), p.2 ∈ irreducibleCharacters k _ ∧
      ∀ a : S, zpowers a = ⊤ → ∀ t : FixedPoints.subgroup S Γ,
        ψ (inr a * inl (t : Γ)) = ((p.1 : ℤ) : k) * p.2 t := by
  classical
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := S)
  have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ => ha x
  obtain ⟨ε, β, hβ, hεβ⟩ := hψ.exists_sign_mul_irreducibleCharacter hcop hχ ha'
  refine ⟨(ε, β), ⟨hβ, fun b hb t => ?_⟩, fun ⟨ε', β'⟩ ⟨hp, hpa⟩ => ?_⟩
  · -- Another generator is a power `a ^ j` with `j` coprime to `|S|`.
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (ha b)
    have hj : j.Coprime (Nat.card S) := by
      have h := mem_zpowers_pow_iff.1 (hb ▸ mem_top a)
      rwa [← Nat.card_zpowers, ha', card_top] at h
    rw [hψ.apply_inr_pow_mul_inl hcop hχ hj ((FixedPoints.mem_subgroup S Γ _).1 t.property a),
      hεβ]
  · -- Compare with `(ε, β)` at the generator `a`; the signs agree at `t = 1`.
    have hC : (Nat.card (FixedPoints.subgroup S Γ) : k) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    let _ : Invertible (Nat.card (FixedPoints.subgroup S Γ) : k) := invertibleOfNonzero hC
    have h t : ((ε' : ℤ) : k) * β' t = ((ε : ℤ) : k) * β t := (hpa a ha' t).symm.trans (hεβ t)
    obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hp
    obtain ⟨i', rfl⟩ := exists_irreducibleCharacter_eq k hβ
    have hsign : ε' = ε := by
      have h1 := h 1
      rw [irreducibleCharacter_one, irreducibleCharacter_one] at h1
      have hd := characterDegree_pos k i
      have hd' := characterDegree_pos k i'
      have h1' : ((ε' : ℤ) * characterDegree k i : ℤ) = (ε : ℤ) * characterDegree k i' :=
        Int.cast_injective (α := k) (by push_cast; exact h1)
      rcases Int.units_eq_one_or ε' with hp1 | hp1 <;>
        rcases Int.units_eq_one_or ε with hε | hε <;>
        simp only [hp1, hε, Units.val_one, Units.val_neg, one_mul, neg_mul] at h1' ⊢ <;> omega
    have hε : ((ε : ℤ) : k) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero ε)
    refine Prod.ext hsign (funext fun t => mul_left_cancel₀ hε ?_)
    rw [← h t, hsign]

end TauCeti
