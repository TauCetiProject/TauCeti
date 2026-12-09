/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod

import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The Biró–Tao uncertainty principle for a prime modulus

Using the nonvanishing of every square minor of the prime-modulus discrete Fourier matrix
(`TauCeti.det_submatrix_dftMatrix_ne_zero`), this file proves the additive uncertainty principle
established independently by A. Biró and Terence Tao: every nonzero function `f : ZMod p → E`
valued in a complex vector space `E` satisfies `p + 1 ≤ |supp f| + |supp 𝓕f|`.

## Main results

* `TauCeti.add_one_le_ncard_support_add_ncard_support_dft`: the Biró–Tao uncertainty principle for
  a prime modulus, `p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard`
  for every nonzero `f : ZMod p → E`.

## References

* Terence Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett. 12
  (2005), 121–127 (arXiv:math/0308286), also noting the independent proof by A. Biró.
-/

public section

open scoped Matrix

namespace TauCeti

/-- **The Biró–Tao uncertainty principle for a prime modulus.** If `p` is prime and
`f : ZMod p → E` is nonzero with values in a complex vector space `E`, then
`p + 1 ≤ |supp f| + |supp 𝓕f|` (Terence Tao, *An uncertainty principle for cyclic groups of prime
order*, Math. Res. Lett. 12 (2005), 121–127, Theorem 1.1; proved independently by A. Biró). -/
theorem add_one_le_ncard_support_add_ncard_support_dft {p : ℕ} [Fact p.Prime] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (f : ZMod p → E) (hf : f ≠ 0) :
    p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard := by
  classical
  by_contra! hle
  let S : Finset (ZMod p) := (Function.support f).toFinset
  let T : Finset (ZMod p) := (Function.support (ZMod.dft f)).toFinset
  have hS : S.card = (Function.support f).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hT : T.card = (Function.support (ZMod.dft f)).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle_sdiff : S.card ≤ Tᶜ.card := by
    rw [Finset.card_compl, ZMod.card]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle_sdiff
  let e : S ≃ A := Fintype.equivOfCardEq (by simp [hAcard])
  let M : Matrix S S ℂ := (dftMatrix p).submatrix (fun i : S ↦ (e i : ZMod p)) Subtype.val
  have hmul : ∀ i : S, ∑ j : S, M i j • f j = 0 := fun i ↦ by
    have hdft0 : ZMod.dft f (e i) = 0 := by
      simpa [T] using hAsub (e i).property
    rw [← hdft0, ZMod.dft_apply]
    have hsum : ∑ x : ZMod p, ZMod.stdAddChar (-(x * (e i : ZMod p))) • f x =
        ∑ x ∈ S, ZMod.stdAddChar (-(x * (e i : ZMod p))) • f x := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
      have hfx : f x = 0 := by simpa [S] using hx
      simp [hfx]
    rw [hsum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [M, Matrix.submatrix_apply, dftMatrix_apply]
  have hv0 : ∀ k : S, f k = 0 := fun k ↦
    (smul_eq_zero.1 (M.det_smul_eq_zero_of_sum_smul_eq_zero hmul k)).resolve_left
      (det_submatrix_dftMatrix_ne_zero (Subtype.val_injective.comp e.injective)
        Subtype.val_injective)
  apply hf
  ext x
  by_cases hx : x ∈ S
  · exact hv0 ⟨x, hx⟩
  · simpa [S] using hx

end TauCeti
