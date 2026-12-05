/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic

/-!
# The decomposition group above `5` in `ℚ(∛2, ζ₃)`

Let `L ⊆ ℚ^alg` be the splitting field `ℚ(∛2, ζ₃)` of `X³ - 2`, whose Galois group over `ℚ` is
`S₃` (`TauCeti.natCard_gal_X_pow_three_sub_two`), and let `Q` be a prime ideal of the integral
closure `O` of `𝓞 ℚ` in `ℚ^alg` above the rational prime `5`. Then the image of the decomposition
group `D_Q ≤ G_ℚ` in `Gal(L/ℚ)` has order `2` and is not a normal subgroup. Its conjugates are the
images of the decomposition groups at the other primes above `5`, so a decomposition group that
depends only on the place `5` of `ℚ`, and not on the prime `Q` above it, is not well defined.

The argument is elementary:

* modulo `Q`, `X³ - 2` has the root `3`: for a cube root `β` of `2` and a primitive cube root `ζ`
  of unity, `(3 - β) (3 - ζ β) (3 - ζ² β) = 25 ∈ Q`, so exactly one cube root `α` of `2` has
  `α ≡ 3 mod Q` (two of them would differ by an element of `Q` dividing `6`);
* `D_Q` preserves `Q` and fixes `3`, hence fixes `α`;
* an arithmetic Frobenius at `Q` lies in `D_Q` and sends `ζ` to `ζ ^ 5 = ζ²`;
* so the image of `D_Q` in `Gal(L/ℚ)` is `{1, Frob}`, of order two, and it does not contain the
  conjugate of `Frob` by an automorphism sending `α` to `ζ α`.

This is the second Check of `ArithmeticGaloisRepresentations` §2.1.

## Main results

* `TauCeti.Examples.CubeRootTwoDecomposition.natCard_map_decompositionGroup`: the image of `D_Q`
  in `Gal(L/ℚ)` has order `2`.
* `TauCeti.Examples.CubeRootTwoDecomposition.not_normal_map_decompositionGroup`: this image is
  not normal.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial
open scoped Pointwise

namespace TauCeti.Examples.CubeRootTwoDecomposition

open TauCeti.GaloisRep

/-- `G_ℚ` as the automorphism group of `ℚ^alg`, to apply its elements to elements of `ℚ^alg`. -/
local notation "Γ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- The integral closure of `𝓞 ℚ` in `ℚ^alg`. -/
local notation "O" => integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)

/-- The splitting field `ℚ(∛2, ζ₃)` of `X³ - 2` inside `ℚ^alg`. -/
abbrev splittingField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ ((X ^ 3 - 2 : ℚ[X]).rootSet (AlgebraicClosure ℚ))

/-- `ℚ(∛2, ζ₃)` is normal over `ℚ`, being a splitting field. -/
instance instNormalSplittingField : Normal ℚ splittingField :=
  have := IntermediateField.adjoin_rootSet_isSplittingField (K := ℚ) (L := AlgebraicClosure ℚ)
    (p := X ^ 3 - 2) (IsAlgClosed.splits _)
  Normal.of_isSplittingField (X ^ 3 - 2 : ℚ[X])

variable {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal O}

/-- An element of `ℚ^alg` with a power in `ℕ` is integral over `𝓞 ℚ`. -/
private theorem isIntegral_of_pow_eq {x : AlgebraicClosure ℚ} {n a : ℕ} (hn : 0 < n)
    (h : x ^ n = a) : IsIntegral (𝓞 ℚ) x :=
  IsIntegral.of_pow hn <| by
    rw [h, ← map_natCast (algebraMap (𝓞 ℚ) (AlgebraicClosure ℚ))]
    exact isIntegral_algebraMap

/-- Above `5`, a natural number lies in `Q` exactly when `5` divides it. -/
private theorem natCast_mem_iff (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) (n : ℕ) : (n : O) ∈ Q ↔ 5 ∣ n := by
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  rw [← hp, ← Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
    Ideal.mem_of_liesOver Q v.asIdeal, map_natCast]

/-- The coercion to `ℚ^alg` of a cube root of `2` in `O` is a cube root of `2`. -/
private theorem coe_pow_three {α : O} (hα : α ^ 3 = 2) : (α : AlgebraicClosure ℚ) ^ 3 = 2 := by
  have := congrArg Subtype.val hα
  rw [SubmonoidClass.coe_pow] at this
  exact this

/-- A primitive cube root of unity `z` satisfies `z² + z + 1 = 0`. -/
private theorem sq_add_add_one_eq_zero {R : Type*} [CommRing R] [IsDomain R] {z : R}
    (hz : z ^ 3 = 1) (hz1 : z ≠ 1) : z ^ 2 + z + 1 = 0 := by
  have : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz1)

/-- **At most one cube root of `2` is `≡ 3 mod Q`.** Two distinct ones `α`, `ω α` would give
`(α - ω α) (α - ω² α) α = 6 ∈ Q`, while `5 ∤ 6`. -/
private theorem eq_of_sub_three_mem (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) {α α' : O} (hα : α ^ 3 = 2) (hα' : α' ^ 3 = 2)
    (h : α - 3 ∈ Q) (h' : α' - 3 ∈ Q) : α = α' := by
  have hα0 : (α : AlgebraicClosure ℚ) ≠ 0 := fun h0 ↦ by
    have := coe_pow_three hα
    rw [h0] at this
    norm_num at this
  set ω : AlgebraicClosure ℚ := α' / α
  have hω3 : ω ^ 3 = (1 : ℕ) := by
    rw [Nat.cast_one, div_pow, coe_pow_three hα', coe_pow_three hα, div_self two_ne_zero]
  let w : O := ⟨ω, isIntegral_of_pow_eq three_pos hω3⟩
  have hw3 : w ^ 3 = 1 := Subtype.ext (by
    have : ω ^ 3 = 1 := by exact_mod_cast hω3
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact this)
  have hα'w : α' = w * α := Subtype.ext (by
    rw [MulMemClass.coe_mul]
    exact (div_mul_cancel₀ _ hα0).symm)
  by_contra hne
  have hw1 : w ≠ 1 := fun hw ↦ hne (by rw [hα'w, hw, one_mul])
  have hq := sq_add_add_one_eq_zero hw3 hw1
  have h6 : (α - α') * ((α - w * α') * α) = ((6 : ℕ) : O) := by
    rw [hα'w]
    push_cast
    linear_combination (1 - w - w ^ 2 + w ^ 3) * hα + 2 * hw3 - 2 * hq
  have hmem : ((6 : ℕ) : O) ∈ Q := by
    rw [← h6]
    exact Q.mul_mem_right _ (by simpa using Q.sub_mem h h')
  have := (natCast_mem_iff hQv hp 6).mp hmem
  norm_num at this

/-- **Some cube root of `2` is `≡ 3 mod Q`**: `(3 - β) (3 - ζ β) (3 - ζ² β) = 25 ∈ Q`. -/
private theorem exists_sub_three_mem [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) : ∃ α : O, α ^ 3 = 2 ∧ α - 3 ∈ Q := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) three_pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 3
  have hβ' : β ^ 3 = (2 : ℕ) := by exact_mod_cast hβ
  have hζ' : ζ ^ 3 = (1 : ℕ) := by exact_mod_cast hζ.pow_eq_one
  let b : O := ⟨β, isIntegral_of_pow_eq three_pos hβ'⟩
  let z : O := ⟨ζ, isIntegral_of_pow_eq three_pos hζ'⟩
  have hb : b ^ 3 = 2 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    exact hβ)
  have hz3 : z ^ 3 = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    exact hζ.pow_eq_one)
  have hz1 : z ≠ 1 := fun h ↦ hζ.ne_one (by norm_num) (congrArg Subtype.val h)
  have hs := sq_add_add_one_eq_zero hz3 hz1
  have h25 : (3 - b) * ((3 - z * b) * (3 - z ^ 2 * b)) = ((25 : ℕ) : O) := by
    push_cast
    linear_combination (3 * b ^ 2 - 9 * b) * hs + (3 * b ^ 2 - 2) * hz3 - z ^ 3 * hb
  have hmem : (3 - b) * ((3 - z * b) * (3 - z ^ 2 * b)) ∈ Q := by
    rw [h25, natCast_mem_iff hQv hp]
    norm_num
  have hneg {x : O} (hx : 3 - x ∈ Q) : x - 3 ∈ Q := by simpa using Q.neg_mem hx
  rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
  · exact ⟨b, hb, hneg h⟩
  rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
  · exact ⟨z * b, by rw [mul_pow, hz3, hb, one_mul], hneg h⟩
  · exact ⟨z ^ 2 * b, by rw [mul_pow, ← pow_mul, pow_mul', hz3, one_pow, hb, one_mul], hneg h⟩

/-- **The decomposition group fixes the cube root of `2` that is `≡ 3 mod Q`.** -/
private theorem smul_eq_of_mem_decompositionGroup (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) {α : O} (hα : α ^ 3 = 2) (h : α - 3 ∈ Q)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : σ ∈ decompositionGroup ℚ Q) : σ • α = α := by
  have hσQ : σ • Q = Q := MulAction.mem_stabilizer_iff.mp hσ
  refine eq_of_sub_three_mem hQv hp ?_ hα ?_ h
  · rw [← smul_pow', hα, ← one_add_one_eq_two, smul_add, smul_one]
  · have h3 : σ • (3 : O) = 3 := by
      rw [show (3 : O) = 1 + 1 + 1 by norm_num, smul_add, smul_add, smul_one]
    have := Ideal.smul_mem_pointwise_smul σ _ Q h
    rwa [hσQ, smul_sub, h3] at this

/-- An arithmetic Frobenius at `Q` above `5` sends a primitive cube root of unity `ζ` to `ζ²`. -/
private theorem apply_eq_sq_of_isArithFrobAtIntegralPrime (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 3)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    DFunLike.coe (F := Γ) σ ζ = ζ ^ 2 := by
  have hζ' : ζ ^ 3 = (1 : ℕ) := by exact_mod_cast hζ.pow_eq_one
  let z : O := ⟨ζ, isIntegral_of_pow_eq three_pos hζ'⟩
  have hz : z ^ 3 = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    exact hζ.pow_eq_one)
  have h3 : ((3 : ℕ) : O) ∉ Q := by
    rw [natCast_mem_iff hQv hp]
    norm_num
  have hσz := congrArg Subtype.val
    ((isArithFrobAtIntegralPrime_iff.mp hσ).apply_of_pow_eq_one hz h3)
  rw [hQv, ← Ideal.absNorm_eq_natCard, hp] at hσz
  have : ζ ^ 5 = ζ ^ 2 := by
    rw [show 5 = 3 + 2 by rfl, pow_add, hζ.pow_eq_one, one_mul]
  simpa [z, this] using hσz

/-- Every root of `X³ - 2` in `ℚ^alg` is `ζ ^ i * a` for a fixed root `a` and a primitive cube root
of unity `ζ`. -/
private theorem exists_eq_pow_mul {ζ a x : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 3)
    (ha : a ^ 3 = 2) (hx : x ^ 3 = 2) : ∃ i < 3, x = ζ ^ i * a := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x / a)
    (by rw [div_pow, hx, ha, div_self two_ne_zero])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ ha0]⟩

/-- The roots of `X³ - 2` in `ℚ^alg` are its cube roots of `2`. -/
private theorem mem_rootSet_iff {x : AlgebraicClosure ℚ} :
    x ∈ (X ^ 3 - 2 : ℚ[X]).rootSet (AlgebraicClosure ℚ) ↔ x ^ 3 = 2 := by
  have h0 : (X ^ 3 - 2 : ℚ[X]) ≠ 0 := by
    have := X_pow_sub_C_ne_zero three_pos (2 : ℚ)
    rwa [map_ofNat] at this
  rw [mem_rootSet_of_ne h0, map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero]

/-- An automorphism of `ℚ^alg` fixing a cube root `a` of `2` and a primitive cube root of unity
`ζ` restricts to the identity of `ℚ(∛2, ζ₃)`. -/
private theorem restrictNormalHom_eq_one {ζ a : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 3)
    (ha : a ^ 3 = 2) {τ : Γ} (hτa : τ a = a) (hτζ : τ ζ = ζ) :
    AlgEquiv.restrictNormalHom splittingField τ = 1 := by
  rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  -- `τ` fixes every root `ζ ^ i * a`, hence the field they generate
  have hle : splittingField ≤ IntermediateField.fixedField (Subgroup.zpowers τ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, -, rfl⟩ := exists_eq_pow_mul hζ ha (mem_rootSet_iff.mp hy)
    rintro ⟨ρ, hρ⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hρ
    have hs : τ ∈ MulAction.stabilizer Γ (ζ ^ i * a) := by
      change τ (ζ ^ i * a) = ζ ^ i * a
      rw [map_mul, map_pow, hτa, hτζ]
    exact (MulAction.stabilizer Γ (ζ ^ i * a)).zpow_mem hs n
  exact hle hx ⟨τ, Subgroup.mem_zpowers _⟩

/-- The data of the proof: a cube root `a` of `2` that is `≡ 3 mod Q` and fixed by `D_Q`, a
primitive cube root of unity `ζ`, and an element `σ₀ ∈ D_Q` with `σ₀ ζ = ζ²`. -/
private theorem exists_data [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) :
    ∃ (a ζ : AlgebraicClosure ℚ) (σ₀ : Field.absoluteGaloisGroup ℚ), a ^ 3 = 2 ∧
      IsPrimitiveRoot ζ 3 ∧ σ₀ ∈ decompositionGroup ℚ Q ∧ DFunLike.coe (F := Γ) σ₀ ζ = ζ ^ 2 ∧
      ∀ σ ∈ decompositionGroup ℚ Q, DFunLike.coe (F := Γ) σ a = a := by
  obtain ⟨α, hα, hα3⟩ := exists_sub_three_mem hQv hp
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 3
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  refine ⟨α, ζ, σ₀, coe_pow_three hα, hζ,
    IsArithFrobAt.mem_stabilizer hσ₀, apply_eq_sq_of_isArithFrobAtIntegralPrime hQv hp hζ hσ₀,
    fun σ hσ ↦ ?_⟩
  have := congrArg Subtype.val (smul_eq_of_mem_decompositionGroup hQv hp hα hα3 hσ)
  rwa [coe_smul_integralClosure] at this

/-- `ζ ^ 2 ≠ ζ` for a primitive cube root of unity `ζ`. -/
private theorem sq_ne_self {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 3) : ζ ^ 2 ≠ ζ := by
  intro h
  have h1 : ζ = 1 := by
    have := hζ.ne_zero (by norm_num)
    rw [sq] at h
    exact (mul_eq_left₀ this).mp h
  exact hζ.ne_one (by norm_num) h1

/-- A primitive cube root of unity lies in `ℚ(∛2, ζ₃)`, as the quotient of two roots of
`X³ - 2`. -/
private theorem mem_splittingField {ζ a : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 3)
    (ha : a ^ 3 = 2) : ζ ∈ splittingField := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hroot (x : AlgebraicClosure ℚ) (hx : x ^ 3 = 2) : x ∈ splittingField :=
    IntermediateField.subset_adjoin _ _ (mem_rootSet_iff.mpr hx)
  have hζa : (ζ * a) ^ 3 = 2 := by rw [mul_pow, hζ.pow_eq_one, one_mul, ha]
  simpa [mul_div_cancel_right₀ _ ha0] using
    div_mem (hroot _ hζa) (hroot _ ha)

/-- **The image of `D_Q` in `Gal(L/ℚ)` is `{1, r₀}`** for the restriction `r₀ ≠ 1` of an element
`σ₀ ∈ D_Q` with `σ₀ ζ = ζ²`. -/
private theorem map_decompositionGroup_eq [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) :
    ∃ (a ζ : AlgebraicClosure ℚ) (σ₀ : Field.absoluteGaloisGroup ℚ), a ^ 3 = 2 ∧
      IsPrimitiveRoot ζ 3 ∧ σ₀ ∈ decompositionGroup ℚ Q ∧ DFunLike.coe (F := Γ) σ₀ ζ = ζ ^ 2 ∧
      DFunLike.coe (F := Γ) σ₀ a = a ∧
      AlgEquiv.restrictNormalHom splittingField σ₀ ≠ 1 ∧
      ∀ r ∈ (decompositionGroup ℚ Q).map (AlgEquiv.restrictNormalHom splittingField),
        r = 1 ∨ r = AlgEquiv.restrictNormalHom splittingField σ₀ := by
  obtain ⟨a, ζ, σ₀, ha, hζ, hσ₀, hσ₀ζ, hfix⟩ := exists_data hQv hp
  refine ⟨a, ζ, σ₀, ha, hζ, hσ₀, hσ₀ζ, hfix σ₀ hσ₀, fun h ↦ ?_, ?_⟩
  · -- `σ₀` would fix `ζ ∈ L`
    let τ₀ : Γ := σ₀
    have h' : τ₀ ∈ (AlgEquiv.restrictNormalHom splittingField).ker := MonoidHom.mem_ker.mpr h
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.mem_fixingSubgroup_iff] at h'
    exact sq_ne_self hζ (hσ₀ζ.symm.trans (h' ζ (mem_splittingField hζ ha)))
  rintro r ⟨σ, hσ, rfl⟩
  let τ : Γ := σ
  have hτa : τ a = a := hfix σ hσ
  -- `σ ζ` is a primitive cube root of unity, so `ζ` or `ζ²`
  have hσζ : IsPrimitiveRoot (τ ζ) 3 := hζ.map_of_injective τ.injective
  obtain ⟨i, hi, hσi⟩ := hζ.eq_pow_of_pow_eq_one hσζ.pow_eq_one
  interval_cases i
  · exact absurd (hσi.symm.trans (pow_zero ζ)) (hσζ.ne_one (by norm_num))
  · exact .inl (restrictNormalHom_eq_one hζ ha hτa (by rw [← hσi, pow_one]))
  · -- `σ₀⁻¹ σ` fixes `a` and `ζ`
    right
    let τ₀ : Γ := σ₀
    have h1 : AlgEquiv.restrictNormalHom splittingField (τ₀⁻¹ * τ) = 1 := by
      refine restrictNormalHom_eq_one hζ ha ?_ ?_
      · rw [AlgEquiv.mul_apply, hτa, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
        exact (hfix σ₀ hσ₀).symm
      · rw [AlgEquiv.mul_apply, ← hσi, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
        exact hσ₀ζ.symm
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm

/-- **The image of `D_Q` in `Gal(ℚ(∛2, ζ₃)/ℚ)` has order `2`** for a prime `Q` of `O` above `5`. -/
theorem natCard_map_decompositionGroup [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) :
    Nat.card ((decompositionGroup ℚ Q).map (AlgEquiv.restrictNormalHom splittingField)) = 2 := by
  obtain ⟨a, ζ, σ₀, -, -, hσ₀, -, -, hne, hH⟩ := map_decompositionGroup_eq hQv hp
  set H := (decompositionGroup ℚ Q).map (AlgEquiv.restrictNormalHom splittingField)
  have hr₀ : AlgEquiv.restrictNormalHom splittingField σ₀ ∈ H := ⟨σ₀, hσ₀, rfl⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨_, hr₀⟩, fun h ↦ hne (congrArg Subtype.val h).symm, ?_⟩
  ext ⟨r, hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases hH r hr with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **The image of `D_Q` in `Gal(ℚ(∛2, ζ₃)/ℚ)` is not normal** for a prime `Q` of `O` above `5`:
conjugating by an automorphism `γ` with `γ a = ζ a` moves it, so the decomposition group depends on
the prime `Q` and not only on the place `5`. -/
theorem not_normal_map_decompositionGroup [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hp : Ideal.absNorm v.asIdeal = 5) :
    ¬ ((decompositionGroup ℚ Q).map (AlgEquiv.restrictNormalHom splittingField)).Normal := by
  intro hN
  obtain ⟨a, ζ, σ₀, ha, hζ, hσ₀, hσ₀ζ, hσ₀a, hne, hH⟩ := map_decompositionGroup_eq hQv hp
  let τ₀ : Γ := σ₀
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hζa : (ζ * a) ^ 3 = 2 := by rw [mul_pow, hζ.pow_eq_one, one_mul, ha]
  -- an automorphism `γ` with `γ a = ζ a`: both are roots of the irreducible `X³ - 2`
  have hmin (x : AlgebraicClosure ℚ) (hx : x ^ 3 = 2) : minpoly ℚ x = X ^ 3 - 2 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_two
      (by rw [map_sub, map_pow, aeval_X, hx, map_ofNat, sub_self]) (by monicity!)).symm
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, γ a = ζ * a :=
    (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure ℚ)).mp
      ((hmin _ hζa).trans (hmin _ ha).symm)
  set r : Γ →* (splittingField ≃ₐ[ℚ] splittingField) := AlgEquiv.restrictNormalHom splittingField
  have hconj : r (γ * τ₀ * γ⁻¹) ∈ (decompositionGroup ℚ Q).map r := by
    rw [map_mul, map_mul, map_inv]
    exact hN.conj_mem _ ⟨σ₀, hσ₀, rfl⟩ _
  rcases hH _ hconj with h | h
  · -- the conjugate of `r σ₀ ≠ 1` is not `1`
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h
    exact hne h
  · -- `δ = σ₀⁻¹ γ σ₀ γ⁻¹` fixes `L ∋ ζ a`, but sends it to `σ₀⁻¹ (ζ a)`
    have hδ : r (τ₀⁻¹ * (γ * τ₀ * γ⁻¹)) = 1 := by
      rw [map_mul, map_inv, h, inv_mul_cancel]
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.mem_fixingSubgroup_iff] at hδ
    have hmem : ζ * a ∈ splittingField :=
      IntermediateField.subset_adjoin _ _ (mem_rootSet_iff.mpr hζa)
    have key := hδ _ hmem
    have hγinv : γ⁻¹ (ζ * a) = a := by
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hγ]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hγinv, hσ₀a, hγ,
      AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, map_mul, hσ₀ζ, hσ₀a] at key
    exact sq_ne_self hζ (mul_right_cancel₀ ha0 key).symm

end TauCeti.Examples.CubeRootTwoDecomposition
