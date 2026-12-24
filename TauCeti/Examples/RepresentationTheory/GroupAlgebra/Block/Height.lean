/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectZero.Ordinary
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectZero.Splitting
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Height
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Checks for Brauer's theorem on heights at `p = 2`

Brauer's theorem on heights says that `2 ^ (a - d)` divides the degree of every ordinary character
of a block with defect group `D`, where `|G|₂ = 2 ^ a` and `|D| = 2 ^ d`, and that over a splitting
field it is the exact power of `2` dividing one of these degrees.

* For `S₃` and the block `b₀ = (1 + ρ + ρ²)/3` of `ℤ₂[S₃]`, with `ρ` a `3`-cycle, the trivial
  character lies in the block and has degree `1`, so `a - d = 0`: the defect groups have order `2`.
* For `S₃` and the block `b₁ = (2 - ρ - ρ²)/3`, of defect group `1`, `a - d = 1`: the degrees of the
  block are even. Its only character over `ℚ₂` is the standard character, of degree `2`.
* The splitting hypothesis is needed for the second half. The block `(2 - r - r²)/3` of `ℤ₂[C₃]`,
  with `C₃ = ⟨r⟩`, has defect group `1`, so `a - d = 0`, but all its degrees over `ℚ₂` are even: on
  a representation in the block `r` satisfies `r² + r + 1 = 0`, so `2 r + 1` is a square root of
  `-3`, which is not a square in `ℚ₂`.
-/

public section

open Module _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.BlockCharactersExamples
open _root_.IsLocalRing (ResidueField residue)

namespace TauCeti.Examples.BlockHeight

/-! ### The blocks of `S₃` -/

section Symmetric

open DefectZeroOrdinary

/-- **Check.** The defect groups of the block `b₀ = (1 + ρ + ρ²)/3` of `ℤ₂[S₃]` have order `2`,
since the block contains the trivial character, of odd degree. -/
theorem card_eq_two_of_isDefectGroup_b₀ {D : Subgroup S₃}
    (hD : IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (b₀ ℤ_[2]) : MonoidAlgebra (ResidueField ℤ_[2]) S₃) D) :
    Nat.card D = 2 := by
  have hb : IsBlockIdempotent (b₀ ℤ_[2]) := isBlockIdempotent_smulRotationSumS₃ (mul_invOf_self 3)
  have h : ordProj[2] D.index ∣ 1 := hb.ordProj_index_dvd_of_mem_blockCharacters hD
    (one_mem_blockCharacters_b₀ (K := ℚ_[2])) Nat.cast_one.symm
  -- so the index of `D` is odd, and `D` is a Sylow `2`-subgroup
  have hodd : ¬2 ∣ D.index := fun h2 ↦ by
    have := (Nat.dvd_ordProj_of_dvd Subgroup.FiniteIndex.index_ne_zero Nat.prime_two h2).trans h
    omega
  have hcard := (hD.isPGroup.toSylow hodd).card_eq_multiplicity
  rwa [IsPGroup.toSylow_coe, ordProj_card_S₃] at hcard

/-- **Check.** The degrees of the block `b₁ = (2 - ρ - ρ²)/3` of `ℤ₂[S₃]`, of defect group `1`, are
even. -/
theorem two_dvd_of_mem_blockCharacters_b₁ {χ : S₃ → ℚ_[2]}
    (hχ : χ ∈ blockCharacters ℚ_[2] (b₁ ℤ_[2] : MonoidAlgebra ℤ_[2] S₃)) {n : ℕ} (hn : χ 1 = n) :
    2 ∣ n := by
  simpa only [Subgroup.index_bot, ordProj_card_S₃] using
    isBlockIdempotent_b₁.ordProj_index_dvd_of_mem_blockCharacters isDefectGroup_b₁_bot hχ hn

end Symmetric

/-! ### A block without a character of height zero over a field that does not split the group -/

section Cyclic

variable {u : ℤ_[2]}

/-- A representation of `C₃` over `ℚ₂` on which `(2 - r - r²)/3` acts as the identity has even
degree (here `u = 1/3`). -/
theorem even_finrank_of_asAlgebraHom_smul_two_sub_r_sub_r_sq_eq_one (hu : 3 * u = 1) {V : Type*}
    [AddCommGroup V] [Module ℚ_[2] V] {ρ : Representation ℚ_[2] C₃ V}
    (hρ : ρ.asAlgebraHom (mapRingHom C₃ (algebraMap ℤ_[2] ℚ_[2])
      (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2)))) = 1) :
    Even (finrank ℚ_[2] V) := by
  -- `f = ρ(r)` satisfies `f² + f + 1 = 0`, so `g = 2 f + 1` satisfies `g² = -3`
  set f := ρ r with hf
  set c := algebraMap ℤ_[2] ℚ_[2] u with hc
  have hc3 : 3 * c = 1 := by rw [hc, ← map_ofNat (algebraMap ℤ_[2] ℚ_[2]) 3, ← map_mul, hu, map_one]
  have h : c • (1 + 1 - f - f * f) = 1 := by
    simpa [mapRingHom_smul, map_ofNat, of_apply, pow_two, one_add_one_eq_two, ← hf, ← hc] using hρ
  have h3 : 1 + 1 - f - f * f = 3 • 1 := by
    have h' : (3 : ℚ_[2]) • c • (1 + 1 - f - f * f) = (3 : ℚ_[2]) • 1 := by rw [h]
    rwa [smul_smul, hc3, one_smul, ofNat_smul_eq_nsmul ℚ_[2] 3] at h'
  have hg : (2 * f + 1) * (2 * f + 1) = (-3 : ℚ_[2]) • (1 : End ℚ_[2] V) := by
    rw [neg_smul, ofNat_smul_eq_nsmul ℚ_[2] 3]
    linear_combination (norm := noncomm_ring) (-4 : ℤ) • h3
  have hdet := congrArg LinearMap.det hg
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at hdet
  by_contra hodd
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hodd
  refine Padic.not_isSquare_neg_three_padicTwo ⟨LinearMap.det (2 * f + 1) / (-3) ^ m, ?_⟩
  rw [div_mul_div_comm, hdet, hm]
  field_simp
  ring

/-- **Check: the splitting hypothesis in Brauer's theorem on heights is needed.** The block
`(2 - r - r²)/3` of `ℤ₂[C₃]` (`isBlockIdempotent_smul_two_sub_r_sub_r_sq`, here `u = 1/3`) has no
character over `ℚ₂` whose degree has the `2`-adic valuation of the index of a defect group. -/
theorem not_exists_mem_blockCharacters_factorization_eq (hu : 3 * u = 1) {D : Subgroup C₃}
    (hD : IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom C₃ (residue ℤ_[2])
        (toCenter (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2)))) :
        MonoidAlgebra (ResidueField ℤ_[2]) C₃) D) :
    ¬∃ χ ∈ blockCharacters ℚ_[2]
        (toCenter (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2))) : MonoidAlgebra ℤ_[2] C₃),
      ∃ n : ℕ, χ 1 = n ∧ n.factorization 2 = D.index.factorization 2 := by
  rintro ⟨χ, hχ, n, hn, h⟩
  obtain ⟨m, ρ, hρ, rfl, hbρ⟩ := mem_blockCharacters_iff.1 hχ
  have := hρ.nontrivial
  obtain rfl : finrank ℚ_[2] (Fin m → ℚ_[2]) = n :=
    Nat.cast_injective (R := ℚ_[2]) (ρ.char_one.symm.trans hn)
  rw [DefectZeroSplittingExamples.eq_bot_of_isPGroup_two hD.isPGroup, Subgroup.index_bot,
    show Nat.card C₃ = 3 by simp,
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 3 by decide)] at h
  rw [coe_toCenter] at hbρ
  exact (Nat.prime_two.factorization_pos_of_dvd finrank_pos.ne'
    (even_finrank_of_asAlgebraHom_smul_two_sub_r_sub_r_sq_eq_one hu hbρ).two_dvd).ne' h

end Cyclic

end TauCeti.Examples.BlockHeight
