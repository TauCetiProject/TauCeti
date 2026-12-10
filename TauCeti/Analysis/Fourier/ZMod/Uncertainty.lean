/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Uncertainty principles for the discrete Fourier transform

For every nonzero modulus, Parseval and Cauchy–Schwarz give the scalar Donoho–Stark product
bound. Applying a linear functional that detects a nonzero signal value extends the bound to
signals valued in any complex vector space.

Using the nonvanishing of every square minor of the prime-modulus discrete Fourier matrix
(`TauCeti.det_submatrix_dftMatrix_ne_zero`), this file proves the additive uncertainty principle
established independently by A. Biró and Terence Tao: every nonzero function `f : ZMod p → E`
valued in a complex vector space `E` satisfies `p + 1 ≤ |supp f| + |supp 𝓕f|`.

## Main results

* `TauCeti.le_ncard_support_mul`: for every nonzero `f : ZMod N → E` valued in a complex vector
  space, the product of the support sizes of `f` and its discrete Fourier transform is at least `N`.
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

-- The scalar energy estimate follows the proof of inequality (1) in Tao's paper.
private theorem le_ncard_support_mul_scalar {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (hf : f ≠ 0) :
    N ≤ (Function.support f).ncard * (Function.support (ZMod.dft f)).ncard := by
  classical
  let S := (Function.support f).toFinset
  let T := (Function.support (ZMod.dft f)).toFinset
  let E := ∑ j, ‖f j‖ ^ 2
  have restrictSum (g : ZMod N → ℂ) (w : ℂ → ℝ) (hw : w 0 = 0) :
      ∑ j ∈ (Function.support g).toFinset, w (g j) = ∑ j, w (g j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h : g j = 0 := by simpa using hj
    simpa [h] using hw
  have hCS : (∑ j ∈ S, ‖f j‖) ^ 2 ≤ S.card * E := by
    simpa [E, S, restrictSum f (fun z ↦ ‖z‖ ^ 2) (by simp)] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖f j‖)
  have hcoeff (k : ZMod N) : ‖ZMod.dft f k‖ ^ 2 ≤ S.card * E := by
    have h : ‖ZMod.dft f k‖ ≤ ∑ j ∈ S, ‖f j‖ := by
      rw [ZMod.dft_apply, restrictSum f (fun z ↦ ‖z‖) (by simp)]
      simpa [norm_smul, AddChar.norm_apply] using
        norm_sum_le Finset.univ (fun j : ZMod N ↦ ZMod.stdAddChar (-(j * k)) • f j)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hCS
  have htotal : (N : ℝ) * E ≤ (S.card * T.card : ℝ) * E := calc
    (N : ℝ) * E = ∑ k ∈ T, ‖ZMod.dft f k‖ ^ 2 := by
      rw [restrictSum (ZMod.dft f) (fun z ↦ ‖z‖ ^ 2) (by simp), ZMod.sum_norm_sq_dft]
    _ ≤ ∑ _k ∈ T, (S.card : ℝ) * E := Finset.sum_le_sum fun k _ ↦ hcoeff k
    _ = (S.card * T.card : ℝ) * E := by simp [nsmul_eq_mul]; ring
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := Function.ne_iff.mp hf
  have hE : 0 < E := (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖f k‖) (Finset.mem_univ j))
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact_mod_cast (le_of_mul_le_mul_right htotal hE)

/-- **Donoho–Stark uncertainty principle.** For a nonzero signal on a finite cyclic group with
values in a complex vector space, the product of its time and frequency support sizes is at least
the group order. -/
theorem le_ncard_support_mul {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : ZMod N → E) (hf : f ≠ 0) :
    N ≤ (Function.support f).ncard * (Function.support (ZMod.dft f)).ncard := by
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := Function.ne_iff.mp hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hj
  have hne : φ ∘ f ≠ 0 := Function.ne_iff.mpr ⟨j, hφ⟩
  have hdft : ZMod.dft (φ ∘ f) = φ ∘ ZMod.dft f := by
    funext k
    simp [Function.comp_apply, ZMod.dft_apply, map_sum]
  have hcard (g : ZMod N → E) : (Function.support (φ ∘ g)).ncard ≤ (Function.support g).ncard :=
    Set.ncard_le_ncard (Function.support_comp_subset (map_zero φ) g)
  apply (le_ncard_support_mul_scalar _ hne).trans
  rw [hdft]
  exact Nat.mul_le_mul (hcard f) (hcard _)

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
