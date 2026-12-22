/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Transport
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Reduced
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.RepresentationTheory.CharacterTable.ModPrime

/-!
# The cyclic Glauberman correspondence modulo a prime

Let a finite cyclic group `S` act coprimely on `Γ` and let `A ≤ S` be a subgroup of index a power
of a prime `p`. For an `S`-invariant irreducible character `χ` of `Γ`, the correspondents of `χ`
for `S` and for `A` agree modulo `p`, up to one sign, on the fixed subgroup `C_Γ(S) ≤ C_Γ(A)`
(`TauCeti.exists_map_cyclicCorrespondent_eq_sign_mul`). With `A` the subgroup of order prime to
`p`, this reduces the correspondence for `S` to one for a group of smaller order.

The proof compares the canonical extension `ψ` of `χ` at `a x` and at `(a x) ^ q = a ^ q x ^ q`,
where `a` generates `S`, `x ∈ C_Γ(S)` and `q = |S : A|`, so that `a ^ q` generates `A`: modulo `p`,
the second value is the `q`-th power of the first.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 3, p. 1472, for the correspondence itself.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ Δ S A : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group Δ]
  [Group S] [Group A] [MulDistribMulAction S Γ] [MulDistribMulAction A Δ] [Finite Γ] [Finite S]
  [IsCyclic S]

omit [Finite S] [IsCyclic S] in
/-- For a generator `a` of `S` and an injective `j : A →* S`, the power of `a` with exponent
the index of the image of `j` comes from a generator of `A`. -/
private theorem exists_zpowers_eq_top_and_map_eq_pow {a : S} (ha : zpowers a = ⊤) {j : A →* S}
    (hj : Function.Injective j) :
    ∃ b : A, zpowers b = ⊤ ∧ j b = a ^ j.range.index := by
  have hrange : zpowers (a ^ j.range.index) = j.range := by
    simpa using sup_zpowers_pow_index_eq (N := ⊥) (K := j.range) bot_le (by
      rw [← MonoidHom.map_zpowers, ha, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)])
  obtain ⟨b, hb⟩ : a ^ j.range.index ∈ j.range := hrange.le (mem_zpowers _)
  refine ⟨b, Subgroup.map_injective hj ?_, hb⟩
  rw [MonoidHom.map_zpowers, hb, hrange, MonoidHom.range_eq_map]

/-- **Correspondents for a subgroup of `p`-power index agree modulo `p` up to sign.** Let `S` be a
finite cyclic group acting coprimely on `Γ`, let `j : A →* S` be injective with image of index
`p ^ n`, and let `f : Δ ≃* Γ` be compatible with the actions of `A` and `S`. For an `S`-invariant
irreducible character `χ` of `Γ` there is a sign `ε` such that, for every reduction `φ` of the
algebraic integers to a reduced ring of characteristic `p`, the reductions of the correspondent of
`χ` for `S` and of the correspondent of `χ ∘ f` for `A` differ by the factor `ε` on `C_Γ(S)`. -/
theorem exists_map_cyclicCorrespondent_eq_sign_mul {F : Type*} [CommRing F] [IsReduced F]
    (φ : integralClosure ℤ k →+* F) {p : ℕ} [Fact p.Prime] [CharP F p]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {j : A →* S} (hj : Function.Injective j)
    {n : ℕ} (hindex : j.range.index = p ^ n) {f : Δ ≃* Γ}
    (hf : ∀ (s : A) (g : Δ), f (s • g) = j s • f g)
    {χ : Γ → k} (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ ε : ℤˣ, ∀ (x : FixedPoints.subgroup S Γ) (y : FixedPoints.subgroup A Δ), f y = x →
      ∀ u v : integralClosure ℤ k, (u : k) = cyclicCorrespondent S χ x →
        (v : k) = cyclicCorrespondent A (χ ∘ f) y → φ u = ((ε : ℤ) : F) * φ v := by
  have : Finite Δ := .of_equiv _ f.symm.toEquiv
  have : Finite A := .of_injective j hj
  have : IsCyclic A := isCyclic_of_injective j hj
  have hcop' : (Nat.card Δ).Coprime (Nat.card A) := by
    rw [Nat.card_congr f.toEquiv]
    exact hcop.coprime_dvd_right (Subgroup.card_dvd_of_injective j hj)
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  have hχf : χ ∘ f ∈ invariantIrreducibleCharacters k A Δ :=
    mem_invariantIrreducibleCharacters_iff.2 ⟨f.comp_mem_irreducibleCharacters_iff.2 hχirr,
      fun s g ↦ by rw [Function.comp_apply, hf, hχinv, Function.comp_apply]⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension
    (φ := MulDistribMulAction.toMulAut S Γ) hcop hχirr hχinv
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.1 ‹IsCyclic S›
  obtain ⟨b, hb', hb⟩ := exists_zpowers_eq_top_and_map_eq_pow ha hj
  rw [hindex] at hb
  obtain ⟨ε₁, h₁⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop hχirr
  obtain ⟨ε₂, h₂⟩ := (hψ.comp_map_mulEquiv f j hf hχirr).exists_sign_mul_cyclicCorrespondent
    hcop' (f.comp_mem_irreducibleCharacters_iff.2 hχirr)
  refine ⟨ε₁ * ε₂, fun x y hxy u v hu hv ↦ ?_⟩
  obtain ⟨-, -, m, ρ, rfl, -⟩ := isCanonicalExtension_iff.1 hψ
  obtain ⟨l, σ, -, hσ⟩ := mem_irreducibleCharacters_iff.1
    (cyclicCorrespondent_mem_irreducibleCharacters hcop' hχf)
  have : Finite (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) := .of_equiv _ equivProd.symm
  let w : integralClosure ℤ k :=
    ⟨σ.character (y ^ p ^ n), σ.isIntegral_char Nat.card_pos.ne' pow_card_eq_one'⟩
  -- The Frobenius congruence for the canonical extension at `a x`, and for `χ*_A` at `y`.
  have hpow : (inr a * inl (x : Γ) : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) ^ p ^ n =
      inr (a ^ p ^ n) * inl ((x : Γ) ^ p ^ n) := by
    rw [(commute_inr_inl_of_mem_fixedPoints a x.property).mul_pow, map_pow, map_pow]
  have key₁ : φ (((ε₁ : ℤ) : integralClosure ℤ k) * u) ^ p ^ n =
      φ (((ε₂ : ℤ) : integralClosure ℤ k) * w) := by
    refine ρ.map_character_pow_char_pow φ p (inr a * inl (x : Γ)) n ?_ ?_
    · rw [h₁ a ha x, ← hu]
      push_cast
      rfl
    · have h := h₂ b hb' (y ^ p ^ n)
      rw [← hσ] at h
      rw [hpow, ← hb]
      simpa [hxy, w] using h.symm
  have key₂ : φ v ^ p ^ n = φ w :=
    σ.map_character_pow_char_pow φ p y n (hv.trans (congrFun hσ y).symm) rfl
  -- Extract `p ^ n`-th roots with the injective Frobenius of `F`.
  apply iterateFrobenius_inj F p n
  have h₁' : ((ε₁ : ℤ) : F) * iterateFrobenius F p n (φ u) =
      ((ε₂ : ℤ) : F) * iterateFrobenius F p n (φ v) := by
    have hs : ((ε₁ : ℤ) : F) ^ p ^ n = ((ε₁ : ℤ) : F) := by
      rw [← iterateFrobenius_def, map_intCast]
    rw [iterateFrobenius_def, iterateFrobenius_def, key₂]
    simpa only [map_mul, map_intCast, mul_pow, hs] using key₁
  rw [map_mul, map_intCast]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simpa [neg_eq_iff_eq_neg] using h₁'

end TauCeti
