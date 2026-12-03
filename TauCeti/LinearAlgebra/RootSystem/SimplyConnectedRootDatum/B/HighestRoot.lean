/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum

/-!
# The height of the highest root of type `Bₙ`

In the classical model of type `Bₙ` the roots are `± e_a ± e_b` (`a ≠ b`) and `± e_a`, and the
Bourbaki simple roots are `e_i - e_{i+1}` together with `e_{n-1}`. The height of `e_a` is therefore
`n - a` (with `a` indexed from zero), so the highest root is `e₀ + e₁`, of height `2n - 1`, and in
rank one the short root `e₀`, of height `1 = 2 · 1 - 1`.

The pinned datum `TauCeti.DynkinType.typeBSimplyConnectedRootDatum` records roots in the
fundamental-weight basis and coroots in the simple-coroot basis, where `2 e_a`, the coroot of a
short root, is integral while `e_a` itself is not. So the height is read off by pairing with the
integral coweight `2ρ^∨ = ∑ₐ (n - a) · 2 e_a`, which takes the value `2` on every simple root and
hence `2 ht(α)` on every root `α`.

## Main results

* `TauCeti.DynkinType.height_highestRoot_typeBSimplyConnectedBase`: the highest root of the pinned
  type `Bₙ` datum has height `2n - 1`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate II.
-/

public section

namespace TauCeti.DynkinType

open TypeB

variable {n : ℕ}

local notation "P" => typeBSimplyConnectedRootDatum n
local notation "b" => typeBSimplyConnectedBase n

/-- The simple-coroot coordinates of `2ρ^∨ = ∑ₐ (n - a) · 2 e_a`, the doubled height functional. -/
private def twoRhoCheck (n : ℕ) : Fin n → ℤ :=
  ∑ a : Fin n, ((n : ℤ) - a) • coweight n a

private lemma weight_dotProduct_twoRhoCheck {a : ℕ} (ha : a < n) :
    weight n a ⬝ᵥ twoRhoCheck n = 2 * ((n : ℤ) - a) := by
  simp only [twoRhoCheck, dotProduct_sum, dotProduct_smul, weight_dotProduct_coweight ha,
    smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨a, ha⟩ (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h.symm))
    (by simp), ite_eq_left rfl, mul_comm]

private lemma signedWeight_dotProduct_twoRhoCheck (u : Fin (2 * n)) :
    signedWeight u ⬝ᵥ twoRhoCheck n = sgn u * (2 * ((n : ℤ) - axis u)) := by
  rw [signedWeight_def, smul_dotProduct, weight_dotProduct_twoRhoCheck (axis_lt u), smul_eq_mul]

/-- The `i`-th simple root is `e_i - e_{i+1}`, the second term vanishing at the last node. -/
private lemma root_typeBSimpleIndex_eq_sub (i : Fin n) :
    (P).root (typeBSimpleIndex n i) = weight n i - weight n ((i : ℕ) + 1) := by
  rw [root_typeBSimpleIndex]
  funext k
  simp only [weight_apply, Pi.sub_apply, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- Twice the height of a root of the pinned type `Bₙ` datum is its pairing with `2ρ^∨`. -/
private lemma two_mul_height (j : Fin (2 * n ^ 2)) :
    2 * (b).height j = (P).root j ⬝ᵥ twoRhoCheck n := by
  have h := (b).apply_root_eq_height_zsmul ((P).toLinearMap.flip (twoRhoCheck n)) (c := 2)
    (fun k hk ↦ ?_) j
  · simpa [mul_comm] using h.symm
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, typeBSimpleIndex n i = k :=
    ⟨⟨k, mem_typeBSimplyConnectedBase_support.mp hk⟩, Fin.ext (by simp)⟩
  rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
    root_typeBSimpleIndex_eq_sub, sub_dotProduct, weight_dotProduct_twoRhoCheck i.isLt]
  by_cases hi : (i : ℕ) + 1 < n
  · rw [weight_dotProduct_twoRhoCheck hi]
    push_cast
    ring
  · rw [weight_eq_zero_of_le (by omega), zero_dotProduct]
    omega

/-- Every root of the pinned type `Bₙ` datum has height at most `2n - 1`. -/
private lemma height_le (j : Fin (2 * n ^ 2)) : (b).height j ≤ 2 * (n : ℤ) - 1 := by
  obtain ⟨u, v, huv, hj⟩ := mem_range_root_typeBSimplyConnectedRootDatum_iff.mp ⟨j, rfl⟩
  have h := two_mul_height j
  have hu := axis_lt u
  rcases eq_or_ne u v with rfl | hne
  · rw [hj, rootOfPair_self, signedWeight_dotProduct_twoRhoCheck] at h
    rcases sgn_eq_one_or_neg_one u with hs | hs <;> rw [hs] at h <;> omega
  · have hax : axis u ≠ axis v := ((isPair_iff u v).mp huv).resolve_left hne
    have hv := axis_lt v
    rw [hj, rootOfPair_of_ne hne, add_dotProduct, signedWeight_dotProduct_twoRhoCheck,
      signedWeight_dotProduct_twoRhoCheck] at h
    rcases sgn_eq_one_or_neg_one u with hs | hs <;> rcases sgn_eq_one_or_neg_one v with ht | ht <;>
      rw [hs, ht] at h <;> omega

/-- Some root of the pinned type `Bₙ` datum, of positive rank, has height `2n - 1`: the root
`e₀ + e₁`, or `e₀` in rank one. -/
private lemma exists_height_eq [NeZero n] : ∃ j, (b).height j = 2 * (n : ℤ) - 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let u : Fin (2 * n) := ⟨0, by omega⟩
  have hu : axis u = 0 ∧ sgn u = 1 := by simp [axis_def, sgn_def, u, hn]
  rcases eq_or_ne n 1 with rfl | hn1
  · obtain ⟨j, hj⟩ := mem_range_root_typeBSimplyConnectedRootDatum_iff.mpr
      ⟨u, u, (isPair_iff u u).mpr (Or.inl rfl), rfl⟩
    refine ⟨j, ?_⟩
    have h := two_mul_height j
    rw [hj, rootOfPair_self, signedWeight_dotProduct_twoRhoCheck, hu.1, hu.2] at h
    omega
  · let v : Fin (2 * n) := ⟨1, by omega⟩
    have hv : axis v = 1 ∧ sgn v = 1 := by
      simp only [axis_def, sgn_def, v]
      exact ⟨ite_eq_left (by omega), ite_eq_left (by omega)⟩
    have hne : u ≠ v := by simp [u, v, Fin.ext_iff]
    obtain ⟨j, hj⟩ := mem_range_root_typeBSimplyConnectedRootDatum_iff.mpr
      ⟨u, v, (isPair_iff u v).mpr (Or.inr (by rw [hu.1, hv.1]; omega)), rfl⟩
    refine ⟨j, ?_⟩
    have h := two_mul_height j
    rw [hj, rootOfPair_of_ne hne, add_dotProduct, signedWeight_dotProduct_twoRhoCheck,
      signedWeight_dotProduct_twoRhoCheck, hu.1, hu.2, hv.1, hv.2] at h
    omega

/-- **The highest root of type `Bₙ` has height `2n - 1`**, in the pinned integral datum, for every
positive rank `n` (including rank one, where it is the short root `e₀`). -/
theorem height_highestRoot_typeBSimplyConnectedBase [NeZero n] :
    (b).height (b).highestRoot = 2 * (n : ℤ) - 1 := by
  obtain ⟨j, hj⟩ := exists_height_eq (n := n)
  exact le_antisymm (height_le _) (hj ▸ (b).height_le_height_highestRoot j)

end TauCeti.DynkinType

end
