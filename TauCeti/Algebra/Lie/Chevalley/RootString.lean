/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Iterated brackets with a root vector of the integral Chevalley Lie algebra

Let `P` be a finite root pairing over `ℤ` with a table `c` of Chevalley constants, and let `eᵢ` be
the root vector of a root `αᵢ` in the integral Chevalley Lie algebra. This file proves that the
`n`-th power of `ad eᵢ` is divisible by `n!` on the whole Lie algebra.

If `αⱼ ≠ -αᵢ`, then each step along the `αᵢ`-string through `αⱼ` multiplies by a structure constant.
With `p` the length of the descending part of the string,
`(ad eᵢ) ^ n eⱼ = ± (p + 1) (p + 2) ⋯ (p + n) eₖ` for `αₖ = αⱼ + n αᵢ`, or it is zero. The rising
factorial is divisible by `n!`. The string through `-αᵢ` is `e₋ᵢ ↦ αᵢ∨ ↦ -2 eᵢ ↦ 0`, and a Cartan
vector is sent to a multiple of `eᵢ` and then to zero.

`TauCeti.IsChevalleySystem.inv_factorial_smul_ad_pow_mem_chevalleyLieLattice` is the analogue for a
Chevalley system in a Lie algebra with nondegenerate Killing form over a field.

## Main results

* `RootPairing.ChevalleyLieAlgebra.ad_root_pow_root_eq_zero_or_exists`: the iterated bracket along a
  root string, with its rising factorial.
* `RootPairing.ChevalleyLieAlgebra.exists_ad_root_pow_eq_factorial_smul`: the `n`-th power of the
  adjoint action of a root vector is divisible by `n!`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §25.5.
-/

public section

open Set

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

/-- **The iterated bracket along a root string.** If the roots `i` and `j` are not opposite, then
the `n`-th power of `ad (root c i)` sends `root c j` to zero or to a multiple of the root vector of
the root `P.root j + n • P.root i`. The multiple is, up to sign, the rising factorial
`(p + 1) (p + 2) ⋯ (p + n)` with `p = P.chainBotCoeff i j`. -/
theorem ad_root_pow_root_eq_zero_or_exists {i j : ι} (hij : P.root i + P.root j ≠ 0) (n : ℕ) :
    (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (root c i) ^ n) (root c j) = 0 ∨
      ∃ k, P.root k = P.root j + n • P.root i ∧
        P.chainBotCoeff i k = P.chainBotCoeff i j + n ∧
        ∃ z : ℤ, z.natAbs = (P.chainBotCoeff i j + 1).ascFactorial n ∧
          (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (root c i) ^ n) (root c j) = z • root c k := by
  have := c.isReduced
  have hopp {k : ι} : k = P.reflectionPerm i i ↔ P.root i + P.root k = 0 := by
    rw [← P.root_eq_neg_iff, eq_neg_iff_add_eq_zero, add_comm]
  induction n with
  | zero => exact .inr ⟨j, by simp, by simp, 1, by simp, by simp⟩
  | succ n ih =>
    obtain h0 | ⟨k, hk, hbot, z, hz, hpow⟩ := ih
    · exact .inl (by rw [pow_succ', mul_apply_eq_comp, h0, map_zero])
    have hik : P.root i + P.root k ≠ 0 :=
      fun h ↦ P.ne_neg_of_root_eq_add_nsmul i (fun h' ↦ hij (hopp.1 h')) hk (hopp.2 h)
    rw [pow_succ', mul_apply_eq_comp, hpow, map_zsmul, LieAlgebra.ad_apply]
    by_cases hmem : P.root i + P.root k ∈ range P.root
    · obtain ⟨l, hl⟩ := hmem
      have hne : i ≠ k := by
        rintro rfl
        exact c.structConst_ne_zero hl (c.structConst_self i)
      have hlin := IsReduced.linearIndependent P hne fun h ↦ hik (eq_neg_iff_add_eq_zero.1 h)
      refine .inr ⟨l, by rw [hl, hk, succ_nsmul]; abel, ?_, z * c.structConst i k, ?_, ?_⟩
      · rw [P.chainBotCoeff_of_add hlin (hl.trans (add_comm _ _)), hbot, add_assoc]
      · rw [Int.natAbs_mul, hz, c.natAbs_structConst hl, hbot, Nat.ascFactorial_succ]
        ring
      · rw [root_lie_root_of_root_eq_add c hl, smul_smul]
    · exact .inl (by rw [root_lie_root_of_notMem_of_add_ne_zero c hmem hik, smul_zero])

/-- **Divisibility of the iterated brackets with a root vector.** On the integral Chevalley Lie
algebra the `n`-th power of the adjoint action of a root vector is divisible by `n!`. -/
theorem exists_ad_root_pow_eq_factorial_smul (i : ι) (n : ℕ) (x : ChevalleyLieAlgebra c) :
    ∃ y, (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (root c i) ^ n) x = n.factorial • y := by
  -- Multiples of `n!` form a submodule, so it is enough to check Cartan vectors and root vectors.
  let S : Submodule ℤ (ChevalleyLieAlgebra c) := LinearMap.range (n.factorial • LinearMap.id)
  have hS {w : ChevalleyLieAlgebra c} : w ∈ S ↔ ∃ y, w = n.factorial • y := by
    simp [S, eq_comm]
  suffices h : S.mkQ ∘ₗ (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (root c i) ^ n) = 0 from
    hS.1 ((Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun h x))
  -- A Cartan vector is sent to a multiple of `root c i`, which the next bracket sends to zero.
  have hcartan (m : ℕ) (y : Y) :
      (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (root c i) ^ (m + 2)) (cartan c y) = 0 := by
    simp [pow_add, pow_two]
  refine linearMap_ext (fun y ↦ ?_) (fun j ↦ ?_) <;>
    refine (Submodule.Quotient.mk_eq_zero S).2 (hS.2 ?_)
  · match n with
    | 0 => exact ⟨_, (one_smul ℕ _).symm⟩
    | 1 => exact ⟨_, (one_smul ℕ _).symm⟩
    | m + 2 => exact ⟨0, by rw [hcartan, smul_zero]⟩
  by_cases hij : P.root i + P.root j = 0
  · -- The string through the opposite root is `root c j ↦ cartan c (P.coroot i) ↦ -2 • root c i`.
    have h1 : LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (root c i) (root c j) =
        cartan c (P.coroot i) := root_lie_root_of_add_eq_zero c hij
    match n with
    | 0 => exact ⟨_, (one_smul ℕ _).symm⟩
    | 1 => exact ⟨_, (one_smul ℕ _).symm⟩
    | 2 =>
      refine ⟨-root c i, ?_⟩
      rw [pow_two, mul_apply_eq_comp, h1, LieAlgebra.ad_apply, root_lie_cartan, P.root_coroot_two,
        smul_neg, Nat.factorial_two, ofNat_smul_eq_nsmul]
    | m + 3 => exact ⟨0, by rw [pow_succ, mul_apply_eq_comp, h1, hcartan, smul_zero]⟩
  · obtain h | ⟨k, -, -, z, hz, h⟩ := ad_root_pow_root_eq_zero_or_exists c hij n
    · exact ⟨0, by rw [h, smul_zero]⟩
    · obtain ⟨w, rfl⟩ : (n.factorial : ℤ) ∣ z :=
        Int.natCast_dvd.2 (hz ▸ Nat.factorial_dvd_ascFactorial _ _)
      exact ⟨w • root c k, by rw [h, mul_smul, natCast_zsmul]⟩

end RootPairing.ChevalleyLieAlgebra
