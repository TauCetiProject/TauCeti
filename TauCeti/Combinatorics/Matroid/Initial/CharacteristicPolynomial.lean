/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Initial.Flag
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Sum
import TauCeti.Combinatorics.Matroid.Initial.Decomposition
import TauCeti.Order.Chain

/-!
# Characteristic polynomials of flag initial matroids

Let `𝓕` be a chain of nonempty subsets of the ground set `E` of a finite matroid `M`. The flag
initial matroid `M_𝓕` is a direct sum of minors of `M` with nonempty ground sets, one for each
member of `𝓕` and one more if `E ∉ 𝓕`. Each summand contributes a factor `X - 1` to the
characteristic polynomial. Hence `(X - 1) ^ #𝓕` divides the characteristic polynomial of `M_𝓕`
(`Matroid.X_sub_one_pow_card_dvd_characteristicPolynomial_flagInitial`), and it divides the reduced
characteristic polynomial if `E ∉ 𝓕`
(`Matroid.X_sub_one_pow_card_dvd_reducedCharacteristicPolynomial_flagInitial`). These quotients are
the coefficients in the expansion of the motivic zeta functions of `M` over flags of flats.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, §2 and Theorem 3.1.
-/

public section

open Polynomial Set

namespace Matroid

variable {α : Type*} {M : Matroid α} [M.Finite] {𝓕 : Finset (Set α)}

/-- The divisibility for a chain containing the ground set, where the flag initial matroid is the
direct sum of the flag minors. -/
private theorem X_sub_one_pow_card_dvd_of_ground_mem (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (hne : ∀ F ∈ 𝓕, F.Nonempty) (htop : M.E ∈ 𝓕) :
    (X - 1) ^ 𝓕.card ∣ (M.flagInitial 𝓕).characteristicPolynomial := by
  have hfin (F : 𝓕) : (M.flagMinor 𝓕 F).Finite :=
    ⟨by
      rw [flagMinor_ground]
      exact (M.ground_finite.subset (hE _ F.property)).sdiff⟩
  simp only [flagInitial_eq_disjointSigma h𝓕 hE htop, characteristicPolynomial_disjointSigma]
  rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun F _ ↦ ⟨_, Eq.symm <|
    (M.flagMinor 𝓕 F).X_sub_one_mul_reducedCharacteristicPolynomial ?_⟩
  -- The union of the smaller members is empty or a smaller member, so the layer is nonempty.
  rw [flagMinor_ground, sdiff_nonempty]
  have hs := (h𝓕.mono (inter_subset_left (t := Iio F.val))).sSup_eq_bot_or_mem
    (𝓕.finite_toSet.inter_of_left _)
  rw [sSup_eq_sUnion, bot_eq_empty] at hs
  rcases hs with h | h
  · rw [h, subset_empty_iff]
    exact (hne _ F.property).ne_empty
  · exact h.2.not_subset

/-- For a chain `𝓕` of nonempty subsets of the ground set, `(X - 1) ^ #𝓕` divides the
characteristic polynomial of the flag initial matroid `M_𝓕`. -/
theorem X_sub_one_pow_card_dvd_characteristicPolynomial_flagInitial
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E)
    (hne : ∀ F ∈ 𝓕, F.Nonempty) :
    (X - 1) ^ 𝓕.card ∣ (M.flagInitial 𝓕).characteristicPolynomial := by
  classical
  rcases M.E.eq_empty_or_nonempty with hM | hM
  · have : 𝓕 = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦
      (hne F hF).ne_empty (subset_empty_iff.1 (hM ▸ hE F hF))
    simp [this]
  · have h := X_sub_one_pow_card_dvd_of_ground_mem (M := M) (𝓕 := insert M.E 𝓕)
      (by rw [Finset.coe_insert]; exact h𝓕.insert fun G hG _ ↦ Or.inr (hE G hG))
      (by simpa using hE) (by simpa [hM] using hne)
      (Finset.mem_insert_self ..)
    simp only [flagInitial_insert_ground] at h
    exact (pow_dvd_pow _ (Finset.card_le_card (Finset.subset_insert ..))).trans h

/-- For a chain `𝓕` of nonempty proper subsets of the ground set, `(X - 1) ^ #𝓕` divides the
reduced characteristic polynomial of the flag initial matroid `M_𝓕`. -/
theorem X_sub_one_pow_card_dvd_reducedCharacteristicPolynomial_flagInitial
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊂ M.E)
    (hne : ∀ F ∈ 𝓕, F.Nonempty) :
    (X - 1) ^ 𝓕.card ∣ (M.flagInitial 𝓕).reducedCharacteristicPolynomial := by
  classical
  rcases M.E.eq_empty_or_nonempty with hM | hM
  · have : 𝓕 = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦
      (hM ▸ hE F hF).not_subset (empty_subset F)
    simp [this]
  · have h := X_sub_one_pow_card_dvd_characteristicPolynomial_flagInitial (M := M)
      (𝓕 := insert M.E 𝓕)
      (by rw [Finset.coe_insert]; exact h𝓕.insert fun G hG _ ↦ Or.inr (hE G hG).subset)
      (by simpa using fun F hF ↦ (hE F hF).subset) (by simpa [hM] using hne)
    simp only [flagInitial_insert_ground] at h
    rw [Finset.card_insert_of_notMem fun hmem ↦ (hE _ hmem).ne rfl, pow_succ',
      ← X_sub_one_mul_reducedCharacteristicPolynomial _ (by simpa using hM)] at h
    exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero (1 : ℤ))).1 (by simpa using h)

end Matroid
