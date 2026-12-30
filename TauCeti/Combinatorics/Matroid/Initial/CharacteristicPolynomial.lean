/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Sum
public import TauCeti.Combinatorics.Matroid.Initial.Decomposition
import TauCeti.Algebra.BigOperators.Group.Finset.Attach

/-!
# Characteristic polynomials of flag initial matroids

Let `M` be a matroid with finite ground set `E` and `𝓕` a chain of subsets of `E`. The flag
initial matroid `M_𝓕 = M.flagInitial 𝓕` is the direct sum of the layers
`M.flagMinor 𝓕 F = M|F / pred(F)` when `E ∈ 𝓕` (`Matroid.flagInitial_eq_disjointSigma`), so its
characteristic polynomial is the product of those of the layers
(`Matroid.characteristicPolynomial_flagInitial`).

If moreover `∅ ∉ 𝓕`, every layer has a nonempty ground set, so its characteristic polynomial
is `X - 1` times its reduced characteristic polynomial. Hence
`χ_{M_𝓕} = (X - 1)^{|𝓕|} ∏_{F ∈ 𝓕} \bar{χ}_{M|F / pred(F)}`
(`Matroid.characteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul`). When `E ∉ 𝓕`, adjoining
`E` adds one more layer, and the factorization of the reduced characteristic polynomial of a
direct sum gives
`\bar{χ}_{M_𝓕} = (X - 1)^{|𝓕|} ∏_{F ∈ 𝓕 ∪ \{E\}} \bar{χ}_{M|F / pred(F)}`
(`Matroid.reducedCharacteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul`).

In particular, for a chain `𝓕` of nonempty subsets of `E`, `(X - 1)^{|𝓕|}` divides `χ_{M_𝓕}`,
and when `E ∉ 𝓕` it also divides `\bar{χ}_{M_𝓕}`. For a chain of flats other than the flat of
loops, these are the polynomials `χ_{M_𝓕} / (q - 1)^{|𝓕|}` and `\bar{χ}_{M_𝓕} / (q - 1)^{|𝓕|}`
in the finite flag expansions of the motivic zeta functions of `M`. Neither flatness nor
looplessness is assumed: if `M` has a loop, then `χ_{M_𝓕}` and `\bar{χ}_{M_𝓕}` are zero, and so
is each product over the layers, through the factor of the layer containing the loop.

## Main results

* `Matroid.characteristicPolynomial_flagInitial`: multiplicativity over the layers.
* `Matroid.characteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul`,
  `Matroid.reducedCharacteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul`: the quotients by
  `(X - 1)^{|𝓕|}` as products of reduced characteristic polynomials of the layers.
* `Matroid.X_sub_one_pow_dvd_characteristicPolynomial_flagInitial`,
  `Matroid.X_sub_one_pow_dvd_reducedCharacteristicPolynomial_flagInitial`: the divisibility.
* `Matroid.characteristicPolynomial_flagInitial_eq_mul`,
  `Matroid.characteristicPolynomial_flagInitial_insert_ground_divByMonic`: the recursion that
  splits off the contraction by the greatest member of the chain.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Proposition 2.9 and Theorem 3.1.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} {M : Matroid α} [M.Finite] {𝓕 : Finset (Set α)}

/-- For a chain `𝓕` of subsets of the ground set containing the ground set, the characteristic
polynomial of the flag initial matroid is the product of the characteristic polynomials of the
layers `M|F / pred(F)`. -/
theorem characteristicPolynomial_flagInitial [∀ F : 𝓕, (M.flagMinor 𝓕 F).Finite]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (htop : M.E ∈ 𝓕) :
    (M.flagInitial 𝓕).characteristicPolynomial =
      ∏ F : 𝓕, (M.flagMinor 𝓕 F).characteristicPolynomial := by
  simp only [flagInitial_eq_disjointSigma h𝓕 hE htop, characteristicPolynomial_disjointSigma]

/-- For a chain `𝓕` of nonempty subsets of the ground set containing the ground set, the
characteristic polynomial of the flag initial matroid is `(X - 1)^{|𝓕|}` times the product of
the reduced characteristic polynomials of the layers `M|F / pred(F)`. -/
theorem characteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul
    [∀ F : 𝓕, (M.flagMinor 𝓕 F).Finite] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (htop : M.E ∈ 𝓕) (hne : ∅ ∉ 𝓕) :
    (M.flagInitial 𝓕).characteristicPolynomial =
      (X - 1) ^ #𝓕 * ∏ F : 𝓕, (M.flagMinor 𝓕 F).reducedCharacteristicPolynomial := by
  simp only [flagInitial_eq_disjointSigma h𝓕 hE htop, ← Fintype.card_coe]
  exact characteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul _ fun F ↦
    M.flagMinor_ground_nonempty h𝓕 (Set.ne_empty_iff_nonempty.1 fun h ↦ hne (h ▸ F.property))

/-- For a chain `𝓕` of nonempty subsets of the ground set not containing the ground set, the
reduced characteristic polynomial of the flag initial matroid is `(X - 1)^{|𝓕|}` times the
product of the reduced characteristic polynomials of the layers of `𝓕 ∪ {E}`. -/
theorem reducedCharacteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul [DecidableEq (Set α)]
    [∀ F : (insert M.E 𝓕 : Finset (Set α)), (M.flagMinor (insert M.E 𝓕) F).Finite]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (htop : M.E ∉ 𝓕)
    (hne : ∅ ∉ 𝓕) :
    (M.flagInitial 𝓕).reducedCharacteristicPolynomial = (X - 1) ^ #𝓕 *
      ∏ F : (insert M.E 𝓕 : Finset (Set α)),
        (M.flagMinor (insert M.E 𝓕) F).reducedCharacteristicPolynomial := by
  -- The layer of the ground set is part of the product on the right.
  set G : (insert M.E 𝓕 : Finset (Set α)) := ⟨M.E, mem_insert_self _ _⟩
  rcases M.E.eq_empty_or_nonempty with hE₀ | hE₀
  · -- If the ground set is empty, both sides vanish.
    have hzero (N : Matroid α) [N.Finite] (hN : N.E = ∅) :
        N.reducedCharacteristicPolynomial = 0 := by
      obtain rfl := ground_eq_empty_iff.1 hN
      exact reducedCharacteristicPolynomial_emptyOn
    have hG : (M.flagMinor (insert M.E 𝓕) G).E = ∅ := by
      rw [← Set.subset_empty_iff, flagMinor_ground, ← hE₀]
      exact Set.sdiff_subset
    rw [hzero _ (by rw [flagInitial_ground, hE₀]), prod_eq_zero (mem_univ G) (hzero _ hG), mul_zero]
  -- Otherwise apply the factorization for the direct sum of the layers of `𝓕 ∪ {E}`.
  have h𝓖 : IsChain (· ⊆ ·) ((insert M.E 𝓕 : Finset (Set α)) : Set (Set α)) := by
    rw [coe_insert]
    exact h𝓕.insert fun F hF _ ↦ Or.inr (hE F hF)
  have : Nonempty (insert M.E 𝓕 : Finset (Set α)) := ⟨G⟩
  simp only [flagInitial_eq_disjointSigma_insert_ground h𝓕 hE]
  rw [reducedCharacteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul _ fun F ↦
      M.flagMinor_ground_nonempty h𝓖 ?_, Fintype.card_coe, card_insert_of_notMem htop,
    Nat.add_sub_cancel]
  rcases mem_insert.1 F.property with hF | hF
  · rwa [hF]
  · exact Set.ne_empty_iff_nonempty.1 fun h ↦ hne (h ▸ hF)

/-- For a chain `𝓕` of nonempty subsets of the ground set not containing the ground set,
`(X - 1)^{|𝓕|}` divides the reduced characteristic polynomial of the flag initial matroid. -/
theorem X_sub_one_pow_dvd_reducedCharacteristicPolynomial_flagInitial
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (htop : M.E ∉ 𝓕)
    (hne : ∅ ∉ 𝓕) :
    (X - 1) ^ #𝓕 ∣ (M.flagInitial 𝓕).reducedCharacteristicPolynomial := by
  classical
  have := fun F : (insert M.E 𝓕 : Finset (Set α)) ↦ M.flagMinor_finite (𝓕 := insert M.E 𝓕)
    (F := F) (M.ground_finite.subset
      (by simpa using (mem_insert.1 F.property).imp (·.le) (hE _)))
  exact Dvd.intro _
    (reducedCharacteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul h𝓕 hE htop hne).symm

/-- **Divisibility of the characteristic polynomial of a flag initial matroid.** For a chain `𝓕`
of nonempty subsets of the ground set, `(X - 1)^{|𝓕|}` divides the characteristic polynomial of
the flag initial matroid. -/
theorem X_sub_one_pow_dvd_characteristicPolynomial_flagInitial
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (hne : ∅ ∉ 𝓕) :
    (X - 1) ^ #𝓕 ∣ (M.flagInitial 𝓕).characteristicPolynomial := by
  by_cases htop : M.E ∈ 𝓕
  · have := fun F : 𝓕 ↦ M.flagMinor_finite (M.ground_finite.subset (hE _ F.property))
    exact Dvd.intro _
      (characteristicPolynomial_flagInitial_eq_X_sub_one_pow_mul h𝓕 hE htop hne).symm
  rcases M.E.eq_empty_or_nonempty with hE₀ | hE₀
  · -- If the ground set is empty, then so is the chain.
    have h𝓕₀ : 𝓕 = ∅ := eq_empty_of_forall_notMem fun F hF ↦
      hne (Set.subset_empty_iff.1 (hE₀ ▸ hE F hF) ▸ hF)
    simp [h𝓕₀]
  rw [← (M.flagInitial 𝓕).X_sub_one_mul_reducedCharacteristicPolynomial (by simpa using hE₀)]
  exact dvd_mul_of_dvd_right (X_sub_one_pow_dvd_reducedCharacteristicPolynomial_flagInitial
    h𝓕 hE htop hne) _

/-- **Factorization at the greatest member.** For a chain `𝓕` of sets with greatest member
`F ⊆ E`, the characteristic polynomial of the flag initial matroid of `M` is that of the contraction
`M / F` times that of the flag initial matroid of the restriction `M|F`. -/
theorem characteristicPolynomial_flagInitial_eq_mul {F : Set α} [(M ↾ F).Finite]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hF : IsGreatest (𝓕 : Set (Set α)) F)
    (hFE : F ⊆ M.E) :
    (M.flagInitial 𝓕).characteristicPolynomial =
      (M ／ F).characteristicPolynomial * ((M ↾ F).flagInitial 𝓕).characteristicPolynomial := by
  classical
  obtain rfl | hne := eq_or_ne F M.E
  · have h (N : Matroid α) [N.Finite] (hN : N = emptyOn α) : N.characteristicPolynomial = 1 := by
      subst hN
      exact characteristicPolynomial_emptyOn
    rw [h (M ／ M.E) (ground_eq_empty_iff.1 (by simp)), one_mul]
    simp
  have hE : ∀ G ∈ 𝓕, G ⊆ M.E := fun G hG ↦ (hF.2 hG).trans hFE
  have hEF : M.E ∉ 𝓕 := fun h ↦ hne (hFE.antisymm (hF.2 h))
  have h𝓖 : IsChain (· ⊆ ·) ((insert M.E 𝓕 : Finset (Set α)) : Set (Set α)) := by
    rw [coe_insert]
    exact h𝓕.insert fun G hG _ ↦ Or.inr (hE G hG)
  have h1 := fun G : (insert M.E 𝓕 : Finset (Set α)) ↦ M.flagMinor_finite (𝓕 := insert M.E 𝓕)
    (F := G) (M.ground_finite.subset (by simpa using (mem_insert.1 G.property).imp (·.le) (hE _)))
  have h2 := fun G : 𝓕 ↦ (M ↾ F).flagMinor_finite (𝓕 := 𝓕) (F := G)
    (M.ground_finite.subset (hE _ G.property))
  have key : (M.flagInitial 𝓕).characteristicPolynomial =
      (M.flagInitial (insert M.E 𝓕)).characteristicPolynomial := by
    simp only [flagInitial_insert_ground]
  rw [key, characteristicPolynomial_flagInitial h𝓖 (by simpa using hE)
    (mem_insert_self _ _), characteristicPolynomial_flagInitial h𝓕 (fun G hG ↦ hF.2 hG) hF.1,
    ← attach_eq_univ, prod_attach_insert hEF, attach_eq_univ]
  congr 1
  · congr! 1
    have hU : ⋃₀ (↑(insert M.E 𝓕) ∩ Set.Iio M.E) = F := by
      refine Set.Subset.antisymm (Set.sUnion_subset fun G hG ↦ ?_)
        (Set.subset_sUnion_of_mem ⟨by simp [mem_coe.1 hF.1], hFE.lt_of_ne hne⟩)
      exact hF.2 ((mem_insert.1 hG.1).resolve_left hG.2.ne)
    rw [flagMinor_def, hU, restrict_ground_eq_self]
  · refine prod_congr rfl fun G _ ↦ ?_
    congr! 1
    have hU : (↑(insert M.E 𝓕) ∩ Set.Iio G.val : Set (Set α)) = ↑𝓕 ∩ Set.Iio G.val := by
      ext H
      simp only [Set.mem_inter_iff, mem_coe, mem_insert, Set.mem_Iio]
      exact ⟨fun h ↦ ⟨h.1.resolve_left fun hH ↦ h.2.not_ge (hH ▸ hE _ G.property), h.2⟩,
        fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
    rw [flagMinor_def, flagMinor_def, hU, restrict_restrict_eq _ (hF.2 G.property)]

/-- For a chain `𝓕` of nonempty sets with greatest member `F ⊂ E`, the quotient of the
characteristic polynomial of `M_{𝓕 ∪ {E}}` by `(X - 1)^{|𝓕 ∪ {E}|}` is the reduced characteristic
polynomial of `M / F` times the quotient of the characteristic polynomial of `(M|F)_𝓕` by
`(X - 1)^{|𝓕|}`. -/
theorem characteristicPolynomial_flagInitial_insert_ground_divByMonic [DecidableEq (Set α)]
    {F : Set α} [(M ↾ F).Finite] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hne : ∅ ∉ 𝓕) (hF : IsGreatest (𝓕 : Set (Set α)) F) (hFE : F ⊂ M.E) :
    (M.flagInitial (insert M.E 𝓕)).characteristicPolynomial /ₘ (X - 1) ^ #(insert M.E 𝓕) =
      (M ／ F).reducedCharacteristicPolynomial *
        (((M ↾ F).flagInitial 𝓕).characteristicPolynomial /ₘ (X - 1) ^ #𝓕) := by
  have hmonic (n : ℕ) : ((X - 1 : ℤ[X]) ^ n).Monic := by simpa using (monic_X_sub_C (1 : ℤ)).pow n
  have hEF : M.E ∉ 𝓕 := fun h ↦ hFE.not_subset (hF.2 h)
  obtain ⟨Q, hQ⟩ := (M ↾ F).X_sub_one_pow_dvd_characteristicPolynomial_flagInitial h𝓕
    (fun G hG ↦ hF.2 hG) hne
  have h1 : (M.flagInitial (insert M.E 𝓕)).characteristicPolynomial =
      (X - 1) ^ (#𝓕 + 1) * ((M ／ F).reducedCharacteristicPolynomial * Q) := by
    simp only [flagInitial_insert_ground]
    rw [characteristicPolynomial_flagInitial_eq_mul h𝓕 hF hFE.subset, hQ,
      ← X_sub_one_mul_reducedCharacteristicPolynomial _
        (by simpa using Set.nonempty_of_ssubset hFE)]
    ring
  rw [card_insert_of_notMem hEF, h1, mul_divByMonic_cancel_left _ (hmonic _), hQ,
    mul_divByMonic_cancel_left _ (hmonic _)]

end Matroid
