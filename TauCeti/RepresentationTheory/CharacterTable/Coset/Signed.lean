/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.CharacterTable.Coset.NormOne
import TauCeti.RepresentationTheory.CharacterTable.Coset.Orthogonality
import TauCeti.RepresentationTheory.CharacterTable.CyclicQuotient

/-!
# Signed irreducible extensions on a prime-index coset

A complex virtual character has squared norm one on a generator coset of a normal subgroup of
prime index exactly when it agrees there with an irreducible extension or its negative.
The extension restricts irreducibly to the subgroup; no splitting of the group extension is
required.

The cyclotomic coefficient in the coset norm-one theorem is a signed power of a primitive root.
Its power can be absorbed into a linear character of the quotient, leaving just a sign.
This form is useful when identifying virtual characters obtained by Shintani descent.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6: Gallagher's correspondence.
* The norm-one theorem with a complex coefficient in the split prime-index case is due to
  L. Alpöge's Lean formalization of the Riemann hypothesis for Dirichlet L-functions,
  <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] [Fintype N]

private theorem exists_signed_power_mul_extension (hp : N.index.Prime) {x : G} (hx : x ∉ N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N.index) {X : G → ℂ}
    (hX : X ∈ virtualCharacters ℂ G)
    (hnorm : (Nat.card N : ℂ)⁻¹ * ∑ n : N, X (x * n) * conj (X (x * n)) = 1) :
    ∃ θ ∈ irreducibleCharacters ℂ N,
      ∃ χ ∈ irreducibleCharacters ℂ G, (∀ n : N, χ n = θ n) ∧
        ∃ j : Fin N.index, (∀ n : N, X (x * n) = ζ ^ (j : ℕ) * χ (x * n)) ∨
          (∀ n : N, X (x * n) = -(ζ ^ (j : ℕ) * χ (x * n))) := by
  obtain ⟨θ, hθ, -, χ, hχ, hres, b, hb, hcoset⟩ :=
    exists_rootOfUnity_mul_extension_eq_on_coset_of_norm_eq_one hp hx hζ hX hnorm
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hphase : ∃ j : Fin N.index, (b : ℂ) = ζ ^ (j : ℕ) ∨ (b : ℂ) = -ζ ^ (j : ℕ) := by
    rcases hp.eq_two_or_odd' with htwo | hodd
    · have hζtwo : ζ = -1 := (htwo ▸ hζ).eq_neg_one_of_two_right
      have hbot : K = ⊥ := by simp [K, hζtwo]
      have hmem : (b : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
        rw [← hbot]
        exact b.property
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
      obtain ⟨r, hr, hbr⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
      have hqr : q ^ r = 1 := by
        apply (algebraMap ℚ ℂ).injective
        have hbr' : (b : ℂ) ^ r = 1 := by exact_mod_cast hbr
        simpa only [map_pow, map_one, hq] using hbr'
      refine ⟨⟨0, hp.pos⟩, ?_⟩
      rcases (pow_eq_one_iff_of_ne_zero hr.ne').mp hqr with hqone | ⟨hqneg, -⟩
      · left
        simp [← hq, hqone]
      · right
        simp [← hq, hqneg]
    · let : NeZero N.index := ⟨hp.ne_zero⟩
      let : IsCyclotomicExtension {N.index} ℚ K :=
        hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
      let : NumberField K := IsCyclotomicExtension.numberField {N.index} ℚ K
      let z : K := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
      have hz : IsPrimitiveRoot z N.index := hζ.of_map_of_injective K.val.injective
      obtain ⟨j, hj, hbj⟩ := hz.exists_pow_or_neg_mul_pow_of_isOfFinOrder hodd hb
      exact ⟨⟨j, hj⟩, hbj.imp (fun h ↦ by simpa [z] using congrArg K.val h)
        (fun h ↦ by simpa [z] using congrArg K.val h)⟩
  obtain ⟨j, hj | hj⟩ := hphase
  · exact ⟨θ, hθ, χ, hχ, hres, j, Or.inl fun n ↦ by rw [hcoset, hj]⟩
  · exact ⟨θ, hθ, χ, hχ, hres, j, Or.inr fun n ↦ by rw [hcoset, hj, neg_mul]⟩

/-- A complex virtual character has squared norm one on a nontrivial coset of a normal subgroup
of prime index if and only if it agrees there with an irreducible character or its negative,
and that character restricts irreducibly to the subgroup. The group extension need not split. -/
theorem coset_norm_eq_one_iff_exists_eq_or_neg_irreducibleCharacter
    (hp : N.index.Prime) {x : G} (hx : x ∉ N) {X : G → ℂ}
    (hX : X ∈ virtualCharacters ℂ G) :
    (Nat.card N : ℂ)⁻¹ * ∑ n : N, X (x * n) * conj (X (x * n)) = 1 ↔
      ∃ χ ∈ irreducibleCharacters ℂ G,
        (fun n : N ↦ χ n) ∈ irreducibleCharacters ℂ N ∧
          ((∀ n : N, X (x * n) = χ (x * n)) ∨
            (∀ n : N, X (x * n) = -χ (x * n))) := by
  classical
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex N).mpr
    ⟨inferInstance, N.finiteIndex_iff.mpr hp.ne_zero⟩
  constructor
  · intro hnorm
    let : Fact N.index.Prime := ⟨hp⟩
    let : NeZero N.index := ⟨hp.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N.index
    obtain ⟨θ, hθ, χ, hχ, hres, j, hj⟩ :=
      exists_signed_power_mul_extension hp hx hζ hX hnorm
    have hgen := zpowers_eq_top_of_prime_card N.index_eq_card.symm
      (show QuotientGroup.mk' N x ≠ 1 from fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h))
    obtain ⟨ε, hε, ht⟩ := exists_gallagher_bijOn_pow hχ hθ hres hgen hζ
    let ψ (g : G) := χ g * (ε (QuotientGroup.mk' N g) : ℂ) ^ (j : ℕ)
    have hψ : ψ ∈ irreducibleCharacters ℂ G :=
      irreducibleCharactersOver_subset θ (ht.mapsTo (Set.mem_univ j))
    have hψres (n : N) : ψ n = θ n := by
      simp [ψ, (QuotientGroup.eq_one_iff (n : G)).mpr n.property, hres]
    have hψcoset (n : N) : ψ (x * n) = ζ ^ (j : ℕ) * χ (x * n) := by
      have hq : QuotientGroup.mk' N (x * n) = QuotientGroup.mk' N x :=
        QuotientGroup.mk_mul_of_mem x n.property
      simp only [ψ, hq, hε, mul_comm]
    refine ⟨ψ, hψ, funext hψres ▸ hθ, ?_⟩
    exact hj.imp (fun h n ↦ (h n).trans (hψcoset n).symm)
      (fun h n ↦ (h n).trans (congrArg Neg.neg (hψcoset n)).symm)
  · rintro ⟨χ, hχ, hχN, hcoset⟩
    have hpair := inv_natCard_mul_sum_mul_conj_eq_sum_normSq (N := N) x (fun _ : Unit ↦ χ)
      (fun _ ↦ hχ) (fun _ ↦ hχN) (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ 1)
    simp only [Fintype.sum_unique, one_mul, Complex.normSq_one, Complex.ofReal_one] at hpair
    rcases hcoset with h | h <;> simpa only [h, map_neg, neg_mul_neg] using hpair

end TauCeti
