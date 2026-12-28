/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.FiniteConvolution
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Convolution of irreducible characters

Let `G` be a finite group and `k` an algebraically closed field in which `|G|` is invertible.
For irreducible representations `ρ` and `σ` with characters `χ` and `ψ`, the
**generalized orthogonality relation** says

`|G|⁻¹ ∑_y χ(x y⁻¹) ψ(y) = δ_{ρσ} χ(x) / χ(1)`,

that is, under the normalized convolution `TauCeti.normalizedConvolution` an irreducible
character multiplied by its degree, `χ(1) χ`, is idempotent, and characters of inequivalent
irreducible representations convolve to zero. At `x = 1` this is the usual orthogonality of
characters.

The identity is the coefficient form of the multiplication of the group-algebra elements
`∑_g χ(g⁻¹) g` (`TauCeti.Representation.characterSum`), which act on an irreducible
representation by the scalar recorded by its central character.

## Main results

* `Representation.countingConvolution_character_character_eq_smul`: the counting convolution
  of two characters, the second irreducible, is a scalar multiple of the second character.
* `Representation.normalizedConvolution_character_character`: the generalized orthogonality
  relation.
* `TauCeti.sum_finrank_smul_normalizedConvolution_character`: for a complete family of
  irreducible representations, `∑ᵢ dim(Vᵢ) (χᵢ ⋆ f) = f` for every function `f` on `G`.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Theorem 2.13.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1.
-/

public section

open Module TauCeti TauCeti.Representation

namespace Representation

variable {k G V W : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)

/-- **Convolving with a character rescales an irreducible character.** Over an algebraically
closed field, the counting convolution of the character of `ρ` with the character of an
irreducible `σ` is the character of `σ` scaled by the central character of `σ` at
`∑_g χ_ρ(g⁻¹) g`. -/
theorem countingConvolution_character_character_eq_smul [FiniteDimensional k W] [IsAlgClosed k]
    [σ.IsIrreducible] :
    countingConvolution ρ.character σ.character =
      centralCharacter σ (characterSumCenter ρ) • σ.character := by
  funext x
  have h := congrArg (fun a ↦ a.coeff x⁻¹) (characterSum_mul_characterSum ρ σ)
  simp only [MonoidAlgebra.coeff_mul_eq_countingConvolution, countingConvolution_apply,
    MonoidAlgebra.coeff_smul, smul_apply, characterSum_coeff, smul_eq_mul, mul_inv_rev,
    inv_inv] at h
  rw [countingConvolution_apply, Pi.smul_apply, smul_eq_mul, ← h]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun y ↦ by
    simp [char_mul_comm ρ y⁻¹ x]

open scoped Classical in
/-- **Generalized orthogonality relation.** Over an algebraically closed field in which `|G|`
is nonzero, the normalized convolution of the characters of irreducible representations `ρ` and
`σ` is the character of `ρ` divided by its degree when `ρ` and `σ` are equivalent, and zero
otherwise:

`|G|⁻¹ ∑_y χ_ρ(x y⁻¹) χ_σ(y) = δ_{ρσ} χ_ρ(x) / dim V`. -/
theorem normalizedConvolution_character_character [IsAlgClosed k] [ρ.IsIrreducible]
    [σ.IsIrreducible] (hG : (Fintype.card G : k) ≠ 0) :
    normalizedConvolution ρ.character σ.character =
      if Nonempty (ρ.Equiv σ) then (finrank k V : k)⁻¹ • ρ.character else 0 := by
  have hG' : (Nat.card G : k) ≠ 0 := by rwa [Nat.card_eq_fintype_card]
  let := invertibleOfNonzero hG'
  have : FiniteDimensional k W := σ.asModuleEquiv.finiteDimensional
  have hc := centralCharacter_characterSumCenter_mul_character_one ρ σ
  rw [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    countingConvolution_character_character_eq_smul, smul_smul]
  split_ifs with h
  · obtain ⟨φ⟩ := h
    have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
    rw [ite_eq_left ⟨φ⟩, mul_one, ← char_iso φ, char_one] at hc
    have hd : (finrank k V : k) ≠ 0 := by
      rw [← ρ.char_one]
      exact ρ.isUnit_char_one.ne_zero
    rw [← char_iso φ, ← Nat.card_eq_fintype_card, eq_div_of_mul_eq hd hc, div_eq_mul_inv,
      inv_mul_cancel_left₀ hG']
  · rw [ite_eq_right h, mul_zero] at hc
    rw [(mul_eq_zero.1 hc).resolve_right σ.isUnit_char_one.ne_zero, mul_zero, zero_smul]

end Representation

namespace TauCeti

variable {k G : Type*} [Field k] [Group G] [Fintype G] [IsAlgClosed k] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- **Decomposition of a function by the irreducible characters.** For a complete family of
pairwise inequivalent irreducible representations over an algebraically closed field in which
`|G|` is nonzero, every function `f` on `G` satisfies `∑ᵢ dim(Vᵢ) (χᵢ ⋆ f) = f`, where `⋆` is
the normalized convolution. Equivalently, `∑ᵢ dim(Vᵢ) χᵢ` is the unit of normalized
convolution, `|G|` times the point mass at `1`. -/
theorem sum_finrank_smul_normalizedConvolution_character (hG : (Fintype.card G : k) ≠ 0)
    (f : G → k) :
    ∑ i, (finrank k (V i) : k) • normalizedConvolution (ρ i).character f = f := by
  classical
  have hG' : (Nat.card G : k) ≠ 0 := by rwa [Nat.card_eq_fintype_card]
  let := invertibleOfNonzero hG'
  funext x
  have hsum (y : G) : ∑ i, (finrank k (V i) : k) * (ρ i).character (x * y⁻¹) =
      if y = x then (Fintype.card G : k) else 0 := by
    rw [sum_finrank_mul_character ρ hind hcard, mul_inv_eq_one, Nat.card_eq_fintype_card]
    exact if_congr eq_comm rfl rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normalizedConvolution_apply,
    countingConvolution_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (y : G) : ∑ i, (finrank k (V i) : k) * ((Fintype.card G : k)⁻¹ *
      ((ρ i).character (x * y⁻¹) * f y)) =
      (Fintype.card G : k)⁻¹ *
        ((∑ i, (finrank k (V i) : k) * (ρ i).character (x * y⁻¹)) * f y) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact inv_mul_cancel_left₀ hG (f x)

end TauCeti
