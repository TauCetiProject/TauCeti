/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Sum
public import TauCeti.Combinatorics.Matroid.Initial.Decomposition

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

end Matroid
