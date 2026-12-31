/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.MinMax
import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.ScalarExtension

/-!
# The Min–Max theorem on `S₃`

The two inclusions of the Min–Max theorem on the blocks of `S₃ = Equiv.Perm (Fin 3)`, with `ρ` the
`3`-cycle `finRotate 3` and `s` the transposition `(0 1)`. Here `λ` is the augmentation, the central
character of the principal block.

* At `p = 2`, for the principal block `1 + ρ + ρ²` of `𝔽₂[S₃]`: the class sum of `s` has
  `λ = 3 = 1`, and every defect group lies in a conjugate of `C_{S₃}(s) = ⟨s⟩`. The coefficient at
  `1` is `1`, and `⟨s⟩` is a `2`-subgroup of `C_{S₃}(1) = S₃`, so `⟨s⟩` lies in a conjugate of every
  defect group. The coefficient at `ρ` is `1` too, and `|C_{S₃}(ρ)| = 3` is odd, so its exponent `0`
  is below the defect `1`: the second inclusion is not an equality in general. Here
  `λ(K_ρ) = 2 = 0`: were it nonzero, the defect would be at most `0`.
* At `p = 3`, for the only block `1` of `𝔽₃[S₃]`, of defect `1`: every central character vanishes
  at the class sum of `s`, since `|C_{S₃}(s)| = 2` is prime to `3`. At `ρ` it is `2 ≠ 0`, and
  `|C_{S₃}(ρ)| = 3`.
-/

public section

namespace TauCeti.Examples.BlockMinMax

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockExamples
  TauCeti.Examples.BlockDefectSymmetric
open scoped Pointwise

/-- The centralizer of the transposition `s` in `S₃` is `⟨s⟩`. -/
theorem centralizer_s : Subgroup.centralizer {s} = Subgroup.zpowers s := by
  refine le_antisymm (fun g hg ↦ ?_)
    (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl s)))
  have h : ∀ g : S₃, g * s = s * g → g = 1 ∨ g = s := by decide +kernel
  obtain rfl | rfl := h g (Subgroup.mem_centralizer_singleton_iff.1 hg).eq
  · exact one_mem _
  · exact Subgroup.mem_zpowers s

/-- The centralizer of the `3`-cycle `ρ` in `S₃` is `⟨ρ⟩`. -/
theorem centralizer_ρ : Subgroup.centralizer {ρ} = Subgroup.zpowers ρ := by
  refine le_antisymm (fun g hg ↦ ?_)
    (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl ρ)))
  have h : ∀ g : S₃, g * ρ = ρ * g → g = 1 ∨ g = ρ ∨ g = ρ ^ 2 := by decide +kernel
  obtain rfl | rfl | rfl := h g (Subgroup.mem_centralizer_singleton_iff.1 hg).eq
  · exact one_mem _
  · exact Subgroup.mem_zpowers ρ
  · exact Subgroup.npow_mem_zpowers ρ 2

/-- `|C_{S₃}(s)| = 2`. -/
theorem card_centralizer_s : Nat.card (Subgroup.centralizer {s}) = 2 := by
  rw [centralizer_s, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]

/-- `|C_{S₃}(ρ)| = 3`. -/
theorem card_centralizer_ρ : Nat.card (Subgroup.centralizer {ρ}) = 3 := by
  rw [centralizer_ρ, Nat.card_zpowers, orderOf_eq_prime (p := 3) (by decide) (by decide)]

/-! ### `p = 2` -/

/-- The augmentation is the central character of the block `1 + ρ + ρ²` of `𝔽₂[S₃]`. -/
theorem centerAugmentation_blockOneS₃ : centerAugmentation (ZMod 2) S₃ blockOneS₃ = 1 := by
  rw [centerAugmentation_apply, augmentation_blockOneS₃]

/-- **The first inclusion at a transposition.** The central character of the block `1 + ρ + ρ²` of
`𝔽₂[S₃]` is `3 = 1` at the class sum of `s`, so every defect group of the block lies in a conjugate
of `⟨s⟩`. -/
theorem exists_le_conj_zpowers_s {D : Subgroup S₃}
    (hD : IsDefectGroup (ZMod 2) 2 (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) D) :
    ∃ g : S₃, D ≤ MulAut.conj g • Subgroup.zpowers s := by
  obtain ⟨S⟩ := Sylow.nonempty (p := 2) (G := Subgroup.centralizer {s})
  have hs : centerAugmentation (ZMod 2) S₃ (classSumCenter (ConjClasses.mk s)) ≠ 0 := by
    rw [BlockScalarExtension.centerAugmentation_classSumCenter]
    decide
  obtain ⟨g, hg⟩ := isBlockIdempotent_blockOneS₃.exists_le_conj_map_sylow_of_apply_ne_zero
    centerAugmentation_blockOneS₃ hD hs S
  rw [← centralizer_s]
  exact ⟨g, hg.trans (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 (Subgroup.map_subtype_le _))⟩

/-- **The second inclusion at `1`.** The coefficient of the block `1 + ρ + ρ²` of `𝔽₂[S₃]` at `1` is
`1`, and `⟨s⟩` is a `2`-subgroup of `C_{S₃}(1) = S₃`, so `⟨s⟩` lies in a conjugate of every defect
group of the block. -/
theorem exists_zpowers_s_le_conj {D : Subgroup S₃}
    (hD : IsDefectGroup (ZMod 2) 2 (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) D) :
    ∃ g : S₃, Subgroup.zpowers s ≤ MulAut.conj g • D := by
  refine isBlockIdempotent_blockOneS₃.exists_le_conj_of_coeff_ne_zero (x := 1) hD
    (IsPGroup.of_card PrincipalBlockDefectExamples.card_zpowers_s)
    (fun g _ ↦ Subgroup.mem_centralizer_singleton_iff.2 (Commute.one_right g)) ?_
  rw [coeff_blockOneS₃]
  decide

/-- The coefficient of the block `1 + ρ + ρ²` of `𝔽₂[S₃]` at `ρ` is `1`. -/
theorem coeff_blockOneS₃_ρ : (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃).coeff ρ = 1 := by
  rw [coeff_blockOneS₃]
  decide

/-- **The second inclusion is strict at a `3`-cycle.** The coefficient of the block `1 + ρ + ρ²` of
`𝔽₂[S₃]` at `ρ` is nonzero (`coeff_blockOneS₃_ρ`), but the exponent `0` of `2` in
`|C_{S₃}(ρ)| = 3` is less than the defect `1`. -/
theorem factorization_card_centralizer_ρ_lt_blockDefect :
    (Nat.card (Subgroup.centralizer {ρ})).factorization 2 <
      blockDefect 2 (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) := by
  rw [blockDefect_blockOneS₃, card_centralizer_ρ, Nat.factorization_eq_zero_of_not_dvd (by decide)]
  exact one_pos

/-! ### `p = 3` -/

/-- **Central characters vanish at the transpositions.** Every `𝔽₃`-algebra homomorphism
`Z(𝔽₃[S₃]) → 𝔽₃` vanishes at the class sum of `s`: otherwise the defect `1` of the only block `1`
would be at most the exponent `0` of `3` in `|C_{S₃}(s)| = 2`. -/
theorem apply_classSumCenter_s_eq_zero
    (φ : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃) →ₐ[ZMod 3] ZMod 3) :
    φ (classSumCenter (ConjClasses.mk s)) = 0 := by
  by_contra h
  have hle := isBlockIdempotent_one_zmod_three.blockDefect_le_of_apply_ne_zero (map_one φ) h
  rw [OneMemClass.coe_one, blockDefect_one_zmod_three, card_centralizer_s,
    Nat.factorization_eq_zero_of_not_dvd (by decide)] at hle
  exact absurd hle (by decide)

/-- The augmentation of the class sum of `ρ` in `𝔽₃[S₃]` is `2`. -/
theorem centerAugmentation_classSumCenter_ρ :
    centerAugmentation (ZMod 3) S₃ (classSumCenter (ConjClasses.mk ρ)) = 2 := by
  rw [centerAugmentation_apply, classSumCenter_coe, classSum_eq_sum, map_sum]
  simp only [of_apply, augmentation_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  decide +kernel

/-- **The defect at a `3`-cycle.** The defect of the block `1` of `𝔽₃[S₃]` is the exponent of `3` in
`|C_{S₃}(ρ)| = 3`. -/
theorem blockDefect_one_zmod_three_eq_factorization_card_centralizer_ρ :
    blockDefect 3 (1 : MonoidAlgebra (ZMod 3) S₃) =
      (Nat.card (Subgroup.centralizer {ρ})).factorization 3 := by
  rw [blockDefect_one_zmod_three, card_centralizer_ρ, Nat.prime_three.factorization_self]

end TauCeti.Examples.BlockMinMax
