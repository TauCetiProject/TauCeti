/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod

import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.RingTheory.RootsOfUnity.Chebotarev

/-!
# The Biró–Tao uncertainty principle for a prime modulus

This file specializes Chebotarev's theorem on roots of unity
(`IsPrimitiveRoot.det_pow_mul_ne_zero`) to the standard additive character `ZMod.stdAddChar`
modulo a prime `p`, and deduces the additive uncertainty principle proved independently by A. Biró
and Terence Tao: every nonzero function `f : ZMod p → ℂ` satisfies `p + 1 ≤ |supp f| + |supp 𝓕f|`.

## Main results

* `ZMod.det_stdAddChar_mul_ne_zero` and `ZMod.det_stdAddChar_neg_mul_ne_zero`: every square minor
  of `(e(a i * b j / p))` and of the DFT matrix `(e(-(a i * b j) / p))` is invertible.
* `ZMod.add_one_le_ncard_support_add_ncard_support_dft`: the Biró–Tao uncertainty principle for a
  prime modulus, `p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard`.

## References

* Terence Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett. 12
  (2005), 121–127 (arXiv:math/0308286), also noting the independent proof by A. Biró.
-/

public section

open scoped Matrix

namespace ZMod

/-- Every square minor of the Fourier character matrix `(e(a i * b j / p))` modulo a prime `p`
has nonzero determinant. -/
theorem det_stdAddChar_mul_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {a b : ι → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => (stdAddChar (a i * b j) : ℂ)).det ≠ 0 := by
  have hζ : IsPrimitiveRoot (stdAddChar (1 : ZMod p)) p := isPrimitiveRoot_stdAddChar_one p
  have hmat : (Matrix.of fun i j => (stdAddChar (a i * b j) : ℂ)) =
      Matrix.of fun i j => (stdAddChar (1 : ZMod p)) ^ (a i * b j).val := by
    ext i j
    simp only [Matrix.of_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, natCast_zmod_val]
  rw [hmat]
  exact hζ.det_pow_mul_ne_zero Fact.out ha hb

/-- Every square minor of the DFT matrix `(e(-(a i * b j) / p))` modulo a prime `p` has nonzero
determinant. -/
theorem det_stdAddChar_neg_mul_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {a b : ι → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => (stdAddChar (-(a i * b j)) : ℂ)).det ≠ 0 := by
  have hmat : (Matrix.of fun i j => (stdAddChar (-(a i * b j)) : ℂ)) =
      Matrix.of fun i j => (stdAddChar ((-a i) * b j) : ℂ) := by
    ext i j; simp [neg_mul]
  rw [hmat]
  exact det_stdAddChar_mul_ne_zero (neg_injective.comp ha) hb

/-- **The Biró–Tao uncertainty principle for a prime modulus.** If `p` is prime and
`f : ZMod p → ℂ` is nonzero, then `p + 1 ≤ |supp f| + |supp 𝓕f|` (proved independently by
A. Biró and Terence Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res.
Lett. 12 (2005), 121–127, Theorem 1.1). -/
theorem add_one_le_ncard_support_add_ncard_support_dft {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ)
    (hf : f ≠ 0) :
    p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard := by
  by_contra! hle
  let S : Finset (ZMod p) := Finset.univ.filter fun x => f x ≠ 0
  let T : Finset (ZMod p) := Finset.univ.filter fun x => ZMod.dft f x ≠ 0
  have hS : S.card = (Function.support f).ncard := by
    rw [← Set.ncard_coe_finset S]
    congr 1; ext x; simp [S]
  have hT : T.card = (Function.support (ZMod.dft f)).ncard := by
    rw [← Set.ncard_coe_finset T]
    congr 1; ext x; simp [T]
  have hle_sdiff : S.card ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle_sdiff
  let n := S.card
  let a : Fin n ≃ S := S.equivFin.symm
  let b : Fin n ≃ A := (Finset.equivFinOfCardEq hAcard).symm
  let aVal : Fin n → ZMod p := fun j => (a j).val
  let bVal : Fin n → ZMod p := fun i => (b i).val
  have ha : Function.Injective aVal := Subtype.val_injective.comp a.injective
  have hb : Function.Injective bVal := Subtype.val_injective.comp b.injective
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => stdAddChar (-(bVal i * aVal j))
  have hmul : M *ᵥ (fun j => f (aVal j)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply]
    have hnotT : bVal i ∉ T := (Finset.mem_sdiff.1 (hAsub (b i).property)).2
    have hdft0 : ZMod.dft f (bVal i) = 0 := by simpa [T] using hnotT
    rw [← hdft0, ZMod.dft_apply]
    have hsum : ∑ x : ZMod p, stdAddChar (-(x * bVal i)) • f x =
        ∑ x ∈ S, stdAddChar (-(x * bVal i)) * f x := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · simp [smul_eq_mul]
      · intro x _ hx
        have hfx : f x = 0 := by simpa [S] using hx
        simp [hfx]
    rw [hsum, ← Finset.sum_attach S fun x => stdAddChar (-(x * bVal i)) * f x,
      ← Finset.univ_eq_attach,
      ← Equiv.sum_comp a fun x => stdAddChar (-(x.val * bVal i)) * f x.val]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [aVal]; rw [mul_comm (bVal i), mul_comm]
  have hv0 : (fun j => f (aVal j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (det_stdAddChar_neg_mul_ne_zero hb ha) hmul
  apply hf
  ext x
  by_cases hx : x ∈ S
  · simpa [aVal] using congrFun hv0 (a.symm ⟨x, hx⟩)
  · simpa [S] using hx

end ZMod
