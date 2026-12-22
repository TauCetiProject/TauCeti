/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Algebra.Module.Submodule.Union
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

Conversely, over the complex numbers every pair of supports allowed by this additive bound
occurs. At equality, imposing the zeros leaves a nonzero kernel and the bound prevents any
additional zeros. For larger supports, avoiding finitely many proper subspaces makes all
desired coordinates nonzero at once.

## Main results

* `TauCeti.le_ncard_support_mul_ncard_support_dft`: for every nonzero `f : ZMod N → E` valued in
  a complex vector space, the product of the support sizes of `f` and its DFT is at least `N`.
* `TauCeti.add_one_le_ncard_support_add_ncard_support_dft`: the Biró–Tao uncertainty principle for
  a prime modulus, `p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard`
  for every nonzero `f : ZMod p → E`.
* `Finset.exists_ne_zero_support_subset_and_support_dft_subset`: for every nonzero modulus,
  a nonzero signal whose support and DFT support lie inside two prescribed sets whenever their
  sizes sum to more than the modulus.
* `Finset.exists_support_eq_and_support_dft_eq`: exact realization for prime moduli.

## References

* Terence Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett. 12
  (2005), 121–127 (arXiv:math/0308286), also noting the independent proof by A. Biró.
-/

public section

open scoped Matrix

namespace TauCeti

-- The scalar energy estimate follows the proof of inequality (1) in Tao's paper.
private theorem le_ncard_support_mul_ncard_support_dft_of_complex {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : f ≠ 0) :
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
theorem le_ncard_support_mul_ncard_support_dft {N : ℕ} [NeZero N] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (f : ZMod N → E) (hf : f ≠ 0) :
    N ≤ (Function.support f).ncard * (Function.support (ZMod.dft f)).ncard := by
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := Function.ne_iff.mp hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hj
  have hne : φ ∘ f ≠ 0 := Function.ne_iff.mpr ⟨j, hφ⟩
  have hcard (g : ZMod N → E) : (Function.support (φ ∘ g)).ncard ≤ (Function.support g).ncard :=
    Set.ncard_le_ncard (Function.support_comp_subset (map_zero φ) g)
  apply (le_ncard_support_mul_ncard_support_dft_of_complex _ hne).trans
  rw [ZMod.dft_comp_linearMap]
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

open Function

/-- Read either a time sample in `A` or a Fourier coefficient in `B`. -/
private noncomputable def timeFreqEval {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) :
    A ⊕ B → Module.Dual ℂ (ZMod N → ℂ) :=
  Sum.elim (fun a => LinearMap.proj a.val)
    (fun b => (LinearMap.proj b.val).comp (ZMod.dft (N := N) (E := ℂ)).toLinearMap)

@[simp] private theorem timeFreqEval_inl_apply {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (a : A) (f : ZMod N → ℂ) : timeFreqEval A B (.inl a) f = f a := rfl

@[simp] private theorem timeFreqEval_inr_apply {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (b : B) (f : ZMod N → ℂ) : timeFreqEval A B (.inr b) f = ZMod.dft f b := rfl

/-- The homogeneous equations on the two complements impose exactly the support constraints. -/
private theorem mem_ker_timeFreqEval_iff {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    {f : ZMod N → ℂ} :
    f ∈ LinearMap.ker (LinearMap.pi (timeFreqEval Aᶜ Bᶜ)) ↔
      support f ⊆ A ∧ support (ZMod.dft f) ⊆ B := by
  rw [LinearMap.mem_ker, funext_iff, Sum.forall, support_subset_iff', support_subset_iff']
  simp only [LinearMap.pi_apply, timeFreqEval_inl_apply, timeFreqEval_inr_apply, Pi.zero_apply,
    Subtype.forall, Finset.mem_compl, Finset.mem_coe]

/-- For any nonzero modulus, fewer than `N` vanishing conditions in time and frequency
leave room for a nonzero signal. Its two supports may be smaller than prescribed. -/
theorem _root_.Finset.exists_ne_zero_support_subset_and_support_dft_subset {N : ℕ} [NeZero N]
    (A B : Finset (ZMod N)) (h : N < A.card + B.card) :
    ∃ f : ZMod N → ℂ, f ≠ 0 ∧ support f ⊆ A ∧ support (ZMod.dft f) ⊆ B := by
  have hd : Module.finrank ℂ (↥(Aᶜ) ⊕ ↥(Bᶜ) → ℂ) < Module.finrank ℂ (ZMod N → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe,
      Finset.card_compl, ZMod.card]
    have ha := Finset.card_le_univ A
    have hb := Finset.card_le_univ B
    rw [ZMod.card] at ha hb
    omega
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi (timeFreqEval Aᶜ Bᶜ)) hd)
  exact ⟨f, hne, mem_ker_timeFreqEval_iff.mp hf⟩

/-- At equality in the additive uncertainty bound, neither support can shrink. -/
private theorem exists_support_eq_and_support_dft_eq_of_card_add_eq {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (h : A.card + B.card = p + 1) :
    ∃ f : ZMod p → ℂ, support f = A ∧ support (ZMod.dft f) = B := by
  obtain ⟨f, hf, hA, hB⟩ :=
    A.exists_ne_zero_support_subset_and_support_dft_subset B (by omega)
  have ha := Set.ncard_le_ncard hA
  have hb := Set.ncard_le_ncard hB
  have hle := add_one_le_ncard_support_add_ncard_support_dft f hf
  rw [← Set.ncard_coe_finset A, ← Set.ncard_coe_finset B] at h
  exact ⟨f, Set.eq_of_subset_of_ncard_le hA (by omega), Set.eq_of_subset_of_ncard_le hB (by omega)⟩

/-- **Converse of the additive uncertainty principle.** For a prime modulus, every pair
of time and frequency supports satisfying the uncertainty bound is realized exactly
(Tao, Theorem 1.1, second assertion). -/
theorem _root_.Finset.exists_support_eq_and_support_dft_eq {p : ℕ} [Fact p.Prime]
    (A B : Finset (ZMod p)) (h : p + 1 ≤ A.card + B.card) :
    ∃ f : ZMod p → ℂ, support f = A ∧ support (ZMod.dft f) = B := by
  let W := LinearMap.ker (LinearMap.pi (timeFreqEval Aᶜ Bᶜ))
  -- For each desired coordinate, keep its entire side and shrink only the other side.
  have hw (i : A ⊕ B) : ∃ f ∈ W, timeFreqEval A B i f ≠ 0 := by
    cases i with
    | inl a =>
      have ha := Finset.card_le_univ A
      rw [ZMod.card] at ha
      obtain ⟨T, ht, hT⟩ := Finset.exists_subset_card_eq (s := B) (n := p + 1 - A.card) (by omega)
      obtain ⟨f, hf, ht'⟩ := exists_support_eq_and_support_dft_eq_of_card_add_eq A T (by omega)
      refine ⟨f, mem_ker_timeFreqEval_iff.mpr ⟨hf.subset, ht'.subset.trans
        (Finset.coe_subset.mpr ht)⟩, ?_⟩
      rw [timeFreqEval_inl_apply, ← mem_support, hf, Finset.mem_coe]
      exact a.property
    | inr b =>
      have hb := Finset.card_le_univ B
      rw [ZMod.card] at hb
      obtain ⟨S, hs, hS⟩ := Finset.exists_subset_card_eq (s := A) (n := p + 1 - B.card) (by omega)
      obtain ⟨f, hs', hf⟩ := exists_support_eq_and_support_dft_eq_of_card_add_eq S B (by omega)
      refine ⟨f, mem_ker_timeFreqEval_iff.mpr ⟨hs'.subset.trans (Finset.coe_subset.mpr hs),
        hf.subset⟩, ?_⟩
      rw [timeFreqEval_inr_apply, ← mem_support, hf, Finset.mem_coe]
      exact b.property
  obtain ⟨f, hf, hne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W
    (timeFreqEval A B) hw
  obtain ⟨ha, hb⟩ := mem_ker_timeFreqEval_iff.mp hf
  refine ⟨f, ha.antisymm ?_, hb.antisymm ?_⟩
  · intro i hi
    simpa only [timeFreqEval_inl_apply, mem_support] using hne (.inl ⟨i, hi⟩)
  · intro i hi
    simpa only [timeFreqEval_inr_apply, mem_support] using hne (.inr ⟨i, hi⟩)

end TauCeti
