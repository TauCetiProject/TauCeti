/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic

/-!
# The height of the highest root of type `Dₙ`

In the classical model of type `Dₙ` the roots are `± e_a ± e_b` (`a ≠ b`), and the Bourbaki simple
roots are `e_i - e_{i+1}` together with the fork root `e_{n-2} + e_{n-1}`. The height of a root `x`
is therefore `x ⬝ᵥ ρ`, with `ρ = (n - 1, n - 2, …, 1, 0)` (coordinates indexed from zero): `ρ` pairs
to `1` with every simple root. The highest root is `e₀ + e₁`, of height `2n - 3`.

The pinned datum `TauCeti.DynkinType.typeDSimplyConnectedRootDatum` records a root `x` by its
pairings `x ⬝ᵥ αⱼ` with the simple roots, so the height is read off by pairing with the
simple-root coordinates of `2ρ`, which are integral although those of `ρ` need not be (its
coordinate sum `n(n - 1)/2` may be odd).

## Main results

* `TauCeti.DynkinType.height_highestRoot_typeDSimplyConnectedBase`: the highest root of the pinned
  type `Dₙ` datum has height `2n - 3`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IV.
-/

public section

namespace TauCeti.DynkinType

variable {n : ℕ} (hn : 4 ≤ n)

local notation "P" => typeDSimplyConnectedRootDatum n hn
local notation "b" => typeDSimplyConnectedBase n hn

/-- The classical vector `2ρ = (2(n - 1), 2(n - 2), …, 2, 0)`. -/
private def twoRho (n : ℕ) : Fin n → ℤ := fun a ↦ 2 * ((n : ℤ) - 1 - a)

private lemma even_sum_twoRho : Even (∑ a : Fin n, twoRho n a) :=
  Finset.even_sum _ fun _ _ ↦ even_two_mul _

/-- `2ρ` pairs to `2` with every simple root. -/
private lemma typeDSimpleRoot_dotProduct_twoRho (i : Fin n) :
    typeDSimpleRoot n (by omega) i ⬝ᵥ twoRho n = 2 := by
  rw [typeDSimpleRoot_eq]
  by_cases hi : (i.rev : ℕ) + 1 < n
  · rw [typeDBourbakiSimpleRoot_of_add_one_lt _ hi]
    simp only [sub_dotProduct, single_dotProduct, one_mul, twoRho]
    push_cast
    ring
  · rw [typeDBourbakiSimpleRoot_of_not_add_one_lt _ hi]
    simp only [add_dotProduct, single_dotProduct, one_mul, twoRho]
    have : (n : ℤ) - 1 - ((n - 2 : ℕ) : ℤ) = 1 := by omega
    have : (n : ℤ) - 1 - ((n - 1 : ℕ) : ℤ) = 0 := by omega
    simp only [*]
    norm_num

/-- Pairing a root of the pinned datum with the simple-coroot coordinates of `2ρ` is the classical
pairing of the corresponding classical root with `2ρ`. -/
private lemma root_dotProduct_twoRhoCheck (k : Fin (2 * n * (n - 1))) :
    (P).root k ⬝ᵥ typeDSimpleRootCoordinates n (by omega) (twoRho n) =
      (typeDRootEquiv n hn k).val ⬝ᵥ twoRho n := by
  conv_rhs => rw [← sum_smul_typeDSimpleRootCoordinates (by omega) even_sum_twoRho]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, root_typeDSimplyConnectedRootDatum, mul_comm]

/-- Twice the height of a root of the pinned type `Dₙ` datum is the pairing of the corresponding
classical root with `2ρ`. -/
private lemma two_mul_height (k : Fin (2 * n * (n - 1))) :
    2 * (b).height k = (typeDRootEquiv n hn k).val ⬝ᵥ twoRho n := by
  have h := (b).apply_root_eq_height_zsmul
    ((P).toLinearMap.flip (typeDSimpleRootCoordinates n (by omega) (twoRho n))) (c := 2)
    (fun j hj ↦ ?_) k
  · rw [LinearMap.flip_apply, toLinearMap_typeDSimplyConnectedRootDatum,
      root_dotProduct_twoRhoCheck, smul_eq_mul] at h
    rw [h, mul_comm]
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, typeDSimpleIndex n hn i = j :=
    ⟨⟨j, (mem_typeDSimplyConnectedBase_support hn).mp hj⟩, Fin.ext (by simp)⟩
  rw [LinearMap.flip_apply, toLinearMap_typeDSimplyConnectedRootDatum,
    root_dotProduct_twoRhoCheck, typeDRootEquiv_apply_typeDSimpleIndex,
    typeDSimpleRoot_dotProduct_twoRho hn]

/-- Every root of the pinned type `Dₙ` datum has height at most `2n - 3`. -/
private lemma height_le (k : Fin (2 * n * (n - 1))) : (b).height k ≤ 2 * (n : ℤ) - 3 := by
  have h := two_mul_height hn k
  obtain ⟨i, j, hij, hx | hx | hx⟩ :=
    TypeDRoot.exists_eq_single_sub_or_add_or_neg_add (typeDRootEquiv n hn k)
  all_goals
    have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
    have := i.isLt
    have := j.isLt
    simp only [hx, sub_dotProduct, add_dotProduct, neg_dotProduct, single_dotProduct, one_mul,
      twoRho] at h
    omega

/-- The root `e₀ + e₁` of the pinned type `Dₙ` datum has height `2n - 3`. -/
private lemma exists_height_eq : ∃ k, (b).height k = 2 * (n : ℤ) - 3 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨(typeDRootEquiv n hn).symm (typeDRootAdd h01), ?_⟩
  have h := two_mul_height hn ((typeDRootEquiv n hn).symm (typeDRootAdd h01))
  simp only [Equiv.apply_symm_apply, coe_typeDRootAdd, add_dotProduct, single_dotProduct,
    one_mul, twoRho] at h
  push_cast at h
  omega

/-- **The highest root of type `Dₙ` has height `2n - 3`**, in the pinned integral datum. The root
indices are nonempty for `n ≥ 4`; the instance argument only makes the highest root definable. -/
theorem height_highestRoot_typeDSimplyConnectedBase [Nonempty (Fin (2 * n * (n - 1)))] :
    (b).height (b).highestRoot = 2 * (n : ℤ) - 3 := by
  obtain ⟨k, hk⟩ := exists_height_eq hn
  exact le_antisymm (height_le hn _) (hk ▸ (b).height_le_height_highestRoot k)

end TauCeti.DynkinType

end
