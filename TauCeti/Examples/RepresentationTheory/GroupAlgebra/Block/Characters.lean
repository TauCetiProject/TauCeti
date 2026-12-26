/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Regression examples: the ordinary characters of the blocks of `S₃` at `p = 2`

Let `O` be a commutative ring in which `3` is invertible, for instance `ℤ₂` or `ℤ₂[ζ₃]`, and `K` a
field of characteristic zero that is an `O`-algebra. Let `ρ` be a `3`-cycle in `S₃`. The central
idempotents `b₀ = (1 + ρ + ρ²)/3` and `b₁ = (2 - ρ - ρ²)/3 = 1 - b₀` of `O[S₃]` are the block
idempotents for `O = ℤ₂`. With `TauCeti.blockCharacters`:

* the trivial and the sign character belong to `b₀`, on which their value is `1`, and not to `b₁`;
  they are the only two characters of `b₀`;
* the standard character does not belong to `b₀`, on which its value is `(2 - 1 - 1)/3 = 0`, so it
  belongs to `b₁ = 1 - b₀`;
* every irreducible character belongs to `1`, and none belongs to `0`.
-/

public section

open Module MonoidAlgebra TauCeti.GroupAlgebraBlockExamples

namespace TauCeti.BlockCharactersExamples

section

variable (O : Type*) [CommRing O] [Invertible (3 : O)]

/-- The central idempotent `b₀ = (1 + ρ + ρ²)/3` of `O[S₃]`. -/
noncomputable abbrev b₀ : Subalgebra.center O (MonoidAlgebra O S₃) := smulRotationSumS₃ ⅟3

theorem coe_b₀ : (b₀ O : MonoidAlgebra O S₃) = ⅟(3 : O) • (1 + of O S₃ ρ + of O S₃ (ρ ^ 2)) :=
  coe_smulRotationSumS₃ _

/-- `b₀` is idempotent. -/
theorem isIdempotentElem_b₀ : IsIdempotentElem (b₀ O) :=
  isIdempotentElem_smulRotationSumS₃ (mul_invOf_self 3)

/-- The central idempotent `b₁ = 1 - b₀ = (2 - ρ - ρ²)/3` of `O[S₃]`. -/
noncomputable abbrev b₁ : Subalgebra.center O (MonoidAlgebra O S₃) := 1 - b₀ O

/-- `b₁` is idempotent. -/
theorem isIdempotentElem_b₁ : IsIdempotentElem (b₁ O) :=
  (isIdempotentElem_b₀ O).one_sub

end

variable {O K : Type*} [CommRing O] [Invertible (3 : O)] [Field K] [CharZero K] [Algebra O K]

/-- The value on `b₀` of a function `χ` on `S₃`. -/
theorem sum_b₀ (χ : S₃ → K) :
    ∑ g, algebraMap O K ((b₀ O : MonoidAlgebra O S₃).coeff g) * χ g =
      (χ 1 + χ ρ + χ (ρ ^ 2)) / 3 := by
  have h3 : algebraMap O K ⅟3 = 3⁻¹ := by
    let := invertibleOfNonzero (three_ne_zero' K)
    rw [TauCeti.map_invOf_ofNat, invOf_eq_inv]
  have h (g : S₃) : algebraMap O K ((b₀ O : MonoidAlgebra O S₃).coeff g) = 3⁻¹ *
      ((if g = 1 then 1 else 0) + (if g = ρ then 1 else 0) + if g = ρ ^ 2 then 1 else 0) := by
    simp only [coe_b₀, coeff_smul, coeff_add, one_def, of_apply, coeff_single, _root_.smul_apply,
      _root_.add_apply, Finsupp.single_apply, smul_eq_mul, map_mul, map_add, h3,
      apply_ite (algebraMap O K), map_one, map_zero]
  simp only [h, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable (O K) in
/-- The characters of `b₁ = 1 - b₀` are the irreducible characters that do not belong to `b₀`. -/
theorem blockCharacters_b₁ : blockCharacters K (b₁ O : MonoidAlgebra O S₃) =
    irreducibleCharacters K S₃ \ blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [b₁, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
    blockCharacters_one_sub (isIdempotentElem_b₀ O)]

variable (K) in
/-- The sign character of `S₃` with values in `K`. -/
noncomputable abbrev signCharacter : S₃ →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp Equiv.Perm.sign

/-- The trivial character belongs to `b₀`. -/
theorem one_mem_blockCharacters_b₀ :
    (fun _ ↦ 1 : S₃ → K) ∈ blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [mem_blockCharacters_iff_sum_ne_zero (isIdempotentElem_b₀ O) one_mem_irreducibleCharacters,
    sum_b₀]
  norm_num

/-- The sign character belongs to `b₀`. -/
theorem sign_mem_blockCharacters_b₀ :
    (fun g ↦ (signCharacter K g : K)) ∈ blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [mem_blockCharacters_iff_sum_ne_zero (isIdempotentElem_b₀ O)
    (MonoidHom.coe_mem_irreducibleCharacters _), sum_b₀]
  norm_num [sign_finRotate]

omit [CharZero K] in
/-- The `3`-cycle `ρ` acts trivially on a representation on which `b₀` acts as the identity, since
`ρ b₀ = b₀`. -/
theorem apply_ρ_eq_one_of_asAlgebraHom_b₀_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    {ψ : Representation K S₃ V}
    (h : ψ.asAlgebraHom (mapRingHom S₃ (algebraMap O K) (b₀ O : MonoidAlgebra O S₃)) = 1) :
    ψ ρ = 1 := by
  have h2 : of O S₃ ρ * of O S₃ ρ = of O S₃ (ρ ^ 2) := by rw [← map_mul, pow_two]
  have h3 : of O S₃ ρ * of O S₃ (ρ ^ 2) = 1 := by
    rw [← map_mul, show ρ * ρ ^ 2 = 1 by decide, map_one]
  have hb : of O S₃ ρ * (b₀ O : MonoidAlgebra O S₃) = b₀ O := by
    rw [coe_b₀, mul_smul_comm]
    congr 1
    simp only [mul_add, mul_one, h2, h3]
    abel
  have hof : mapRingHom S₃ (algebraMap O K) (of O S₃ ρ) = of K S₃ ρ := by
    rw [of_apply, mapRingHom_single, map_one, of_apply]
  rw [← Representation.asAlgebraHom_of, ← hof, ← mul_one (ψ.asAlgebraHom _), ← h, ← map_mul,
    ← map_mul, hb]

omit [CharZero K] in
/-- An operator `T` with `T * T = 1` on a nonzero space has an eigenvector with eigenvalue `±1`. -/
private theorem exists_apply_eq_smul_of_mul_self_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    [Nontrivial V] {T : Module.End K V} (hT : T * T = 1) :
    ∃ c : K, (c = 1 ∨ c = -1) ∧ ∃ v, v ≠ 0 ∧ T v = c • v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_cases h0 : T v + v = 0
  · exact ⟨-1, .inr rfl, v, hv, by rw [neg_one_smul, eq_neg_of_add_eq_zero_left h0]⟩
  · refine ⟨1, .inl rfl, _, h0, ?_⟩
    have := LinearMap.congr_fun hT v
    rw [mul_apply_eq_comp, one_apply_eq_self] at this
    rw [map_add, this, one_smul, add_comm]

/-- The characters of the block `b₀ = (1 + ρ + ρ²)/3` of `S₃` are the trivial character and the sign
character. -/
theorem blockCharacters_b₀ : blockCharacters K (b₀ O : MonoidAlgebra O S₃) =
    {fun _ ↦ 1, fun g ↦ (signCharacter K g : K)} := by
  refine Set.Subset.antisymm (fun χ hχ ↦ ?_) (Set.pair_subset one_mem_blockCharacters_b₀
    sign_mem_blockCharacters_b₀)
  obtain ⟨n, ψ, hψ, rfl, h⟩ := mem_blockCharacters_iff.1 hχ
  have := hψ.nontrivial
  have hρ := apply_ρ_eq_one_of_asAlgebraHom_b₀_eq_one h
  have hs : ψ s * ψ s = 1 := by rw [← map_mul, show s * s = 1 by decide, map_one]
  -- every element of `S₃` acts as `1` or as the transposition `s`, according to its sign
  have hcases (g : S₃) : (ψ g = 1 ∧ Equiv.Perm.sign g = 1) ∨
      (ψ g = ψ s ∧ Equiv.Perm.sign g = -1) := by
    have hg : ∀ g : S₃, (g = 1 ∨ g = ρ ∨ g = ρ * ρ) ∨ g = s ∨ g = s * ρ ∨ g = s * (ρ * ρ) := by
      decide
    rcases hg g with (rfl | rfl | rfl) | rfl | rfl | rfl
    · exact .inl ⟨map_one ψ, by decide⟩
    · exact .inl ⟨hρ, by decide⟩
    · exact .inl ⟨by rw [map_mul, hρ, one_mul], by decide⟩
    · exact .inr ⟨rfl, by decide⟩
    · exact .inr ⟨by rw [map_mul, hρ, mul_one], by decide⟩
    · exact .inr ⟨by rw [map_mul, map_mul, hρ, one_mul, mul_one], by decide⟩
  obtain ⟨c, hc, v, hv0, hv⟩ := exists_apply_eq_smul_of_mul_self_eq_one hs
  -- so the representation is a line, on which `s` acts as `c = ±1`
  have h1 : finrank K (Fin n → K) = 1 :=
    hψ.finrank_eq_one_of_forall_exists_apply_eq_smul hv0 fun g ↦ by
      rcases hcases g with ⟨hg, -⟩ | ⟨hg, -⟩
      · exact ⟨1, by rw [hg, one_apply_eq_self, one_smul]⟩
      · exact ⟨c, by rw [hg, hv]⟩
  have hsc : ψ s = c • 1 := by
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv0).1 h1 w
    simp [map_smul, hv, smul_comm a c]
  have hchar (g : S₃) : ψ.character g = if Equiv.Perm.sign g = 1 then 1 else c := by
    rcases hcases g with ⟨hg, hsg⟩ | ⟨hg, hsg⟩
    · rw [Representation.character, hg, LinearMap.trace_one, h1, Nat.cast_one, ite_eq_left hsg]
    · rw [Representation.character, hg, hsc, map_smul, LinearMap.trace_one, h1, Nat.cast_one,
        smul_eq_mul, mul_one, ite_eq_right (by rw [hsg]; decide)]
  rcases hc with rfl | rfl
  · exact .inl (funext fun g ↦ by rw [hchar, ite_self])
  · refine .inr (funext fun g ↦ ?_)
    rw [hchar]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;> simp [hg]

/-- The block `b₀` of `S₃` has two characters. -/
theorem ncard_blockCharacters_b₀ : (blockCharacters K (b₀ O : MonoidAlgebra O S₃)).ncard = 2 := by
  rw [blockCharacters_b₀]
  refine Set.ncard_pair fun h ↦ ?_
  have := congrFun h s
  norm_num [show Equiv.Perm.sign s = -1 by decide] at this

/-- The standard character of `S₃` is an irreducible character. -/
theorem character_standard_mem_irreducibleCharacters :
    (standardRepresentation K (Fin 3)).character ∈ irreducibleCharacters K S₃ :=
  have := isIrreducible_standardRepresentation_fin_three (k := K) three_ne_zero
  character_mem_irreducibleCharacters _

/-- The standard character does not belong to `b₀`. -/
theorem character_standard_notMem_blockCharacters_b₀ :
    (standardRepresentation K (Fin 3)).character ∉
      blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [mem_blockCharacters_iff_sum_ne_zero (isIdempotentElem_b₀ O)
    character_standard_mem_irreducibleCharacters, sum_b₀]
  simp +decide only [char_standardRepresentation_fin_three]
  norm_num

/-- The standard character belongs to `b₁`. -/
theorem character_standard_mem_blockCharacters_b₁ :
    (standardRepresentation K (Fin 3)).character ∈
      blockCharacters K (b₁ O : MonoidAlgebra O S₃) :=
  blockCharacters_b₁ O K ▸ ⟨character_standard_mem_irreducibleCharacters,
    character_standard_notMem_blockCharacters_b₀⟩

-- The trivial and the sign character do not belong to `b₁`.
example : (fun _ ↦ 1 : S₃ → K) ∉ blockCharacters K (b₁ O : MonoidAlgebra O S₃) :=
  blockCharacters_b₁ O K ▸ fun h ↦ h.2 one_mem_blockCharacters_b₀

example : (fun g ↦ (signCharacter K g : K)) ∉ blockCharacters K (b₁ O : MonoidAlgebra O S₃) :=
  blockCharacters_b₁ O K ▸ fun h ↦ h.2 sign_mem_blockCharacters_b₀

-- No character belongs to both `b₀` and `b₁`, because `b₀ b₁ = 0`.
example : blockCharacters K (b₀ O : MonoidAlgebra O S₃) ∩
    blockCharacters K (b₁ O : MonoidAlgebra O S₃) = ∅ := by
  have h : b₀ O * b₁ O = 0 := (isIdempotentElem_b₀ O).mul_one_sub_self
  rw [← blockCharacters_mul (isIdempotentElem_b₀ O) (isIdempotentElem_b₁ O),
    ← Subalgebra.coe_mul, h, Subalgebra.coe_zero, blockCharacters_zero]

-- All three characters belong to `1` and none to `0`.
example : blockCharacters K (1 : MonoidAlgebra O S₃) = irreducibleCharacters K S₃ := by simp

example : blockCharacters K (0 : MonoidAlgebra O S₃) = ∅ := by simp

end TauCeti.BlockCharactersExamples
