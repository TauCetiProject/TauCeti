/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Element
import TauCeti.RepresentationTheory.Cyclic.VirtualCharacter

/-!
# Glauberman's restriction formula off a subgroup

Let a finite cyclic group `S` act on a finite group `Γ` with coprime orders, let
`C = FixedPoints.subgroup S Γ`, and let `B` be a subgroup of `S` such that every `a ∉ B` has the
same fixed points as `S`: `C_Γ(a) = C`. For an `S`-invariant irreducible character `χ` of `Γ`, with
canonical extension `ψ` to `Γ ⋊ S` and cyclic correspondent `χ*`
(`TauCeti.cyclicCorrespondent`), Glauberman's Corollary 5 (a) gives a sign `ε'` and a linear
character `θ₀` of `S` with `θ₀² = 1` such that `ψ (a t) = ε' θ₀(a) χ*(t)` for every `a ∉ B` and
every `t ∈ C`. For a generator `a` this is the defining relation of `χ*`, with `ε' θ₀(a)` the
sign of `χ*`. For `B = 1` the hypothesis says that every nontrivial element of `S` has fixed points
`C`, as for an action of prime order.

The proof follows Glauberman, in two steps.

* **The correspondent is the same off `B`.** By Glauberman's sign at one element
  (`TauCeti.IsCanonicalExtension.exists_sign_mul_irreducibleCharacter_zpowers`), for each `a ∉ B`
  the function `t ↦ ψ (a t)` on `C_Γ(a) = C` is `ε_a μ_a` for a sign `ε_a` and an irreducible
  character `μ_a` of `C`. Pairing `(t, s) ↦ ψ (s t)` on `C × S` with an irreducible character `β`
  of `C` gives a virtual character `φ_β` of `S` with `φ_β(a) = ε_a [β = μ_a]` off `B`. For a
  character `ξ` of `S` with kernel `B`, the virtual characters `φ_β (1 - ξ)` vanish on `B`, and
  their norms add up to the norm `2` of `1 - ξ`. Each one with `β = μ_a` for some `a ∉ B` is
  nonzero of degree `0`, so has norm at least `2`; hence all the `μ_a` coincide, and at a
  generator `μ_a = χ*`.
* **The signs come from a linear character.** Then `φ = φ_{χ*}` is a virtual character of `S`
  with `φ(a) = ε_a = ±1` off `B` and `φ(a⁻¹) = φ(a)`, so
  `TauCeti.exists_sign_mul_monoidHom_of_forall_notMem` writes `ε_a = ε' θ₀(a)`.

## Main results

* `TauCeti.IsCanonicalExtension.exists_sign_mul_cyclicCorrespondent_of_notMem`: for `a ∉ B`,
  `ψ (a t) = ± χ*(t)` on `C`.
* `TauCeti.IsCanonicalExtension.exists_sign_mul_monoidHom_mul_cyclicCorrespondent`:
  **Glauberman's restriction formula (a)**, `ψ (a t) = ε' θ₀(a) χ*(t)` for `a ∉ B`, with
  `θ₀² = 1`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Corollary 5 (a), p. 1474.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [Finite S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- At an element `a` with `C_Γ(a) = C`, the canonical extension on the coset `a C` is a signed
irreducible character of `C`. -/
private theorem IsCanonicalExtension.exists_sign_mul_irreducibleCharacter_of_fixedPoints_eq
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {a : S}
    (ha : FixedPoints.subgroup (zpowers a) Γ = FixedPoints.subgroup S Γ) :
    ∃ (ε : ℤˣ) (μ : FixedPoints.subgroup S Γ → k), μ ∈ irreducibleCharacters k _ ∧
      ∀ t : FixedPoints.subgroup S Γ, ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * μ t := by
  obtain ⟨ε, β, hβ, h⟩ := hψ.exists_sign_mul_irreducibleCharacter_zpowers a
    (hcop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card _)) hχ
  let e := MulEquiv.subgroupCongr ha.symm
  exact ⟨ε, β ∘ e, e.comp_mem_irreducibleCharacters_iff.2 hβ, fun t => h (e t)⟩

omit [IsAlgClosed k] [CharZero k] [Finite Γ] [Finite S] in
/-- On a coset where `ψ (s t) = ε μ(t)` for an irreducible character `μ` of `C`, the pairing with
an irreducible character `β` of `C` is `ε` when `β = μ` and `0` otherwise. -/
private theorem inv_natCard_mul_sum_eq_ite [Fintype (FixedPoints.subgroup S Γ)] [IsAlgClosed k]
    [CharZero k] [DecidableEq (FixedPoints.subgroup S Γ → k)]
    {β μ : FixedPoints.subgroup S Γ → k} (hβ : β ∈ irreducibleCharacters k _)
    (hμ : μ ∈ irreducibleCharacters k _) {s : S} {ε : ℤˣ}
    (h : ∀ t : FixedPoints.subgroup S Γ, ψ (inr s * inl (t : Γ)) = ((ε : ℤ) : k) * μ t) :
    (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
        ∑ t, β t * ψ (inr s * inl ((t⁻¹ : FixedPoints.subgroup S Γ) : Γ)) =
      ((ε : ℤ) : k) * if β = μ then 1 else 0 := by
  simp_rw [h, mul_left_comm (β _), ← Finset.mul_sum, sum_mul_inv_of_mem_irreducibleCharacters hβ hμ]
  have hC : (Nat.card (FixedPoints.subgroup S Γ) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  split_ifs
  · rw [mul_one, mul_left_comm, inv_mul_cancel₀ hC, mul_one]
  · simp

/-- **The sum of the norms.** For a character `ξ` of `S` with kernel `B`, the virtual characters
`φ_β (1 - ξ)` of `S`, for `β` running over the irreducible characters of `C`, have norms adding up
to `2`. -/
private theorem IsCanonicalExtension.sum_characterPairing_eq_two [Fintype S]
    [Fintype (FixedPoints.subgroup S Γ)] [Invertible (Nat.card (FixedPoints.subgroup S Γ) : k)]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {B : Subgroup S}
    (hB : ∀ a ∉ B, FixedPoints.subgroup (zpowers a) Γ = FixedPoints.subgroup S Γ)
    {ξ : S →* kˣ} (hξ1 : ∀ s, (ξ s : k) = 1 ↔ s ∈ B) (hξne : ξ ≠ 1)
    (D : Fin (Nat.card (ConjClasses (FixedPoints.subgroup S Γ))) → ClassFunction k S)
    (hD : ∀ i s, (D i : S → k) s = (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      (∑ t, irreducibleCharacter k i t * ψ (inr s * inl ((t⁻¹ : FixedPoints.subgroup S Γ) : Γ))) *
        (1 - ξ s)) :
    ∑ i, ClassFunction.characterPairing (D i) (D i) = 2 := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (Nat.card (ConjClasses (FixedPoints.subgroup S Γ))) → S → k,
      ∀ i s, φ i s = (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ * ∑ t,
        irreducibleCharacter k i t * ψ (inr s * inl ((t⁻¹ : FixedPoints.subgroup S Γ) : Γ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hinv (i) (s : S) : φ i s⁻¹ = φ i s := by
    simp only [hφ, hψ.apply_inr_inv_mul_inl hcop hχ _ (SetLike.coe_mem _)]
  -- At each `s ∉ B` exactly one `φ_β(s)` is nonzero, and it is a sign.
  have hone (s : S) (hs : s ∉ B) : ∑ i, φ i s * φ i s = 1 := by
    obtain ⟨ε, μ, hμ, h⟩ :=
      hψ.exists_sign_mul_irreducibleCharacter_of_fixedPoints_eq hcop hχ (hB s hs)
    obtain ⟨j, rfl⟩ := exists_irreducibleCharacter_eq k hμ
    simp only [hφ, inv_natCard_mul_sum_eq_ite (irreducibleCharacter_mem k _)
      (irreducibleCharacter_mem k j) h, (irreducibleCharacter_injective k).eq_iff]
    simp [mul_ite, ite_mul, ← Int.cast_mul, ← Units.val_mul]
  have hterm (s : S) : ∑ i, (D i : S → k) s * (D i : S → k) s⁻¹ =
      (1 - ξ s) * (1 - ξ s⁻¹) := by
    simp_rw [hD, ← hφ, hinv]
    by_cases hs : s ∈ B
    · rw [(hξ1 s).2 hs]
      simp
    · rw [← mul_one ((1 - (ξ s : k)) * _), ← hone s hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [ClassFunction.characterPairing_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hterm]
  exact inv_natCard_mul_sum_one_sub_mul_one_sub_inv_eq_two hξne

/-- **The norm at least `2`.** For a character `ξ` of `S` with kernel `B` and `s ∉ B`, write
`ψ (s t) = ε μ(t)` on `C`. Then the virtual character `φ_μ (1 - ξ)` is nonzero at `s` and of
degree `0`, so its norm is a natural number at least `2`. -/
private theorem IsCanonicalExtension.exists_two_le_characterPairing_self
    [Fintype (FixedPoints.subgroup S Γ)] [Invertible (Nat.card S : k)]
    [Invertible (Nat.card (FixedPoints.subgroup S Γ) : k)] [Fintype S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {B : Subgroup S}
    (hB : ∀ a ∉ B, FixedPoints.subgroup (zpowers a) Γ = FixedPoints.subgroup S Γ)
    {ξ : S →* kˣ} (hξ1 : ∀ s, (ξ s : k) = 1 ↔ s ∈ B)
    (D : Fin (Nat.card (ConjClasses (FixedPoints.subgroup S Γ))) → ClassFunction k S)
    (hD : ∀ i s, (D i : S → k) s = (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ *
      (∑ t, irreducibleCharacter k i t * ψ (inr s * inl ((t⁻¹ : FixedPoints.subgroup S Γ) : Γ))) *
        (1 - ξ s))
    (hvirt : ∀ i, (D i : S → k) ∈ virtualCharacters k S) {s : S} (hs : s ∉ B) :
    ∃ (ε : ℤˣ) (i : Fin (Nat.card (ConjClasses (FixedPoints.subgroup S Γ)))) (n : ℕ), 2 ≤ n ∧
      ClassFunction.characterPairing (D i) (D i) = n ∧ ∀ t : FixedPoints.subgroup S Γ,
        ψ (inr s * inl (t : Γ)) = ((ε : ℤ) : k) * irreducibleCharacter k i t := by
  classical
  obtain ⟨ε, μ, hμ, h⟩ :=
    hψ.exists_sign_mul_irreducibleCharacter_of_fixedPoints_eq hcop hχ (hB s hs)
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hμ
  have hDs : (D i : S → k) s = ((ε : ℤ) : k) * (1 - ξ s) := by
    rw [hD, inv_natCard_mul_sum_eq_ite (irreducibleCharacter_mem k i)
      (irreducibleCharacter_mem k i) h]
    simp
  have hD0 : D i ≠ 0 := fun h0 => by
    have := congrArg (fun f : ClassFunction k S => (f : S → k) s) h0
    rw [ZeroMemClass.coe_zero, Pi.zero_apply, hDs] at this
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero ε))
      (sub_ne_zero.2 (Ne.symm fun h => hs ((hξ1 s).1 h))) this
  obtain ⟨n, hn, hn'⟩ :=
    exists_two_le_and_characterPairing_self_eq_natCast (hvirt i) hD0 (by simp [hD])
  exact ⟨ε, i, n, hn, hn', h⟩

/-- **Glauberman's correspondent off `B`** (Glauberman 1968, proof of Corollary 5, p. 1474). Let `S`
be finite cyclic, acting on `Γ` with coprime orders, and `B` a subgroup of `S` such that every
`a ∉ B` has fixed points `C_Γ(a) = C`. For the canonical extension `ψ` of an `S`-invariant
irreducible character `χ` and every `a ∉ B`, there is a sign `ε` with `ψ (a t) = ε χ*(t)` for all
`t ∈ C`. -/
theorem IsCanonicalExtension.exists_sign_mul_cyclicCorrespondent_of_notMem [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {B : Subgroup S}
    (hB : ∀ a ∉ B, FixedPoints.subgroup (zpowers a) Γ = FixedPoints.subgroup S Γ) {a : S}
    (ha : a ∉ B) :
    ∃ ε : ℤˣ, ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (FixedPoints.subgroup S Γ) := Fintype.ofFinite _
  let _ : Invertible (Nat.card S : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  let _ : Invertible (Nat.card (FixedPoints.subgroup S Γ) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  -- A character `ξ` of `S` with kernel `B`.
  have : NeZero (B.index : k) := ⟨Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_monoidHom_ker_eq (M := k) B
  have hξ1 (s : S) : (ξ s : k) = 1 ↔ s ∈ B := by
    rw [← hξ, MonoidHom.mem_ker, Units.val_eq_one]
  have hξne : ξ ≠ 1 := fun h => ha ((hξ1 a).1 (by simp [h]))
  -- The virtual characters `φ_β (1 - ξ)`, indexed by the irreducible characters `β` of `C`.
  have hvirt (i : Fin (Nat.card (ConjClasses (FixedPoints.subgroup S Γ)))) :=
    mul_mem_virtualCharacters (hψ.inv_natCard_mul_sum_mem_virtualCharacters
      (irreducibleCharacter_mem k i)) (sub_mem one_mem_virtualCharacters
        (irreducibleCharacters_subset_virtualCharacters ξ.coe_mem_irreducibleCharacters))
  let D i : ClassFunction k S := ⟨_, virtualCharacters_le_classFunction (hvirt i)⟩
  have hsum := hψ.sum_characterPairing_eq_two hcop hχ hB hξ1 hξne D fun i s => rfl
  have hnorm (s : S) (hs : s ∉ B) := hψ.exists_two_le_characterPairing_self hcop hχ hB hξ1 D
    (fun i s => rfl) hvirt hs
  -- The norms are natural numbers adding up to `2`, so `μ_a` is `μ_g` for a generator `g`.
  choose n hn using fun i => exists_characterPairing_self_eq_natCast (f := D i) (hvirt i)
  have hsumn : ∑ i, n i = 2 := by
    simp_rw [hn] at hsum
    exact_mod_cast hsum
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
  have hgB : g ∉ B := fun h => ha (Subgroup.zpowers_le.2 h (hg a))
  obtain ⟨εa, ia, na, hna, hNa, ha'⟩ := hnorm a ha
  obtain ⟨εg, ig, ng, hng, hNg, hg'⟩ := hnorm g hgB
  have hi : ia = ig := by
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset (f := n) (Finset.subset_univ {ia, ig})
    rw [Finset.sum_pair hne, hsumn] at hle
    have h₁ : n ia = na := by exact_mod_cast (hn ia).symm.trans hNa
    have h₂ : n ig = ng := by exact_mod_cast (hn ig).symm.trans hNg
    omega
  have hcorr : cyclicCorrespondent S χ = irreducibleCharacter k ig :=
    (hψ.cyclicCorrespondent_eq_iff hcop hχ (eq_top_iff.2 fun x _ => hg x)).2
      ⟨irreducibleCharacter_mem k ig, εg, hg'⟩
  exact ⟨εa, fun t => by rw [ha' t, hcorr, hi]⟩

/-- **Glauberman's restriction formula (a)** (Glauberman 1968, Corollary 5 (a), p. 1474). Let `S`
be finite cyclic, acting on `Γ` with coprime orders, and `B` a subgroup of `S` such that every
`a ∉ B` has fixed points `C_Γ(a) = C`. For the canonical extension `ψ` of an `S`-invariant
irreducible character `χ` there are a sign `ε'` and a linear character `θ₀` of `S` with `θ₀² = 1`
such that `ψ (a t) = ε' θ₀(a) χ*(t)` for every `a ∉ B` and every `t ∈ C`. -/
theorem IsCanonicalExtension.exists_sign_mul_monoidHom_mul_cyclicCorrespondent [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {B : Subgroup S}
    (hB : ∀ a ∉ B, FixedPoints.subgroup (zpowers a) Γ = FixedPoints.subgroup S Γ) :
    ∃ (ε : ℤˣ) (θ : S →* kˣ), θ ^ 2 = 1 ∧ ∀ a ∉ B, ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * θ a * cyclicCorrespondent S χ t := by
  classical
  let _ : Fintype (FixedPoints.subgroup S Γ) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
  have hmem := ((hψ.cyclicCorrespondent_eq_iff hcop hχ (eq_top_iff.2 fun x _ => hg x)).1 rfl).1
  -- The pairing `φ` of `(t, s) ↦ ψ (s t)` with `χ*` is the sign `ε_s` at every `s ∉ B`.
  have hφ (s : S) (hs : s ∉ B) : ∃ ε : ℤˣ, ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr s * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t ∧
        (Nat.card (FixedPoints.subgroup S Γ) : k)⁻¹ * ∑ t, cyclicCorrespondent S χ t *
          ψ (inr s * inl ((t⁻¹ : FixedPoints.subgroup S Γ) : Γ)) = ((ε : ℤ) : k) := by
    obtain ⟨ε, h⟩ := hψ.exists_sign_mul_cyclicCorrespondent_of_notMem hcop hχ hB hs
    exact ⟨ε, fun t => ⟨h t, by rw [inv_natCard_mul_sum_eq_ite hmem hmem h]; simp⟩⟩
  obtain ⟨ε, θ, hθ, hεθ⟩ := exists_sign_mul_monoidHom_of_forall_notMem B
    (hψ.inv_natCard_mul_sum_mem_virtualCharacters hmem)
    (fun s => by simp only [hψ.apply_inr_inv_mul_inl hcop hχ _ (SetLike.coe_mem _)]) fun s hs => by
      obtain ⟨εs, h⟩ := hφ s hs
      rw [(h 1).2]
      rcases Int.units_eq_one_or εs with rfl | rfl <;> simp
  refine ⟨ε, θ, hθ, fun a ha t => ?_⟩
  obtain ⟨εa, h⟩ := hφ a ha
  rw [(h t).1, ← (h t).2, hεθ a ha]

end TauCeti
