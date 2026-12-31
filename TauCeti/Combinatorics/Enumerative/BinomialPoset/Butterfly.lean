/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
public import TauCeti.Order.Grade.Butterfly
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The butterfly poset is binomial and Eulerian

The butterfly poset `TauCeti.ButterflyPoset` has a least element and two incomparable elements of
every rank `n ≥ 1`, each below both elements of rank `n + 1`. An interval of length `n ≥ 1` has two
atoms if `n ≥ 2` and one if `n = 1`, so it is a binomial poset whose factorial function is
`B 0 = 1` and `B n = 2 ^ (n - 1)` for `n ≥ 1`.

Its generating functions are the series `∑ aₙ xⁿ / B(n)`. The series of the zeta function is
`F = ∑ xⁿ / B(n) = 1 + ∑_{n ≥ 1} 2 (x / 2)ⁿ = (1 + x / 2) / (1 - x / 2)`. Its inverse
`(1 - x / 2) / (1 + x / 2)` is `F` with `x` replaced by `-x`, which is the series of the
function `(s, t) ↦ (-1) ^ ℓ(s, t)`. Since the reduced incidence algebra of a binomial poset is
isomorphic to the algebra of power series (`TauCeti.IsBinomialPoset.reducedEquivPowerSeries`), and
the Möbius function corresponds to `F⁻¹`, this shows that `μ(s, t) = (-1) ^ ℓ(s, t)`: the butterfly
poset is Eulerian.

## Main results

* `TauCeti.ButterflyPoset.isBinomialPoset`: the butterfly poset is a binomial poset with factorial
  function `n ↦ 2 ^ (n - 1)`.
* `TauCeti.ButterflyPoset.mk_inv_two_pow_mul_one_sub_C_mul_X`: `F (1 - x / 2) = 1 + x / 2`.
* `TauCeti.ButterflyPoset.isEulerian`: the butterfly poset is Eulerian.

## References

* R. Ehrenborg and M. A. Readdy, *Classification of the factorial functions of Eulerian binomial
  and Sheffer posets*, J. Combin. Theory Ser. A 114 (2007), 339–359, §2.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18.
-/

public section

open Finset IncidenceAlgebra PowerSeries
open scoped Ring

namespace TauCeti.ButterflyPoset

/-- An interval of length `n ≥ 1` in the butterfly poset has `2 ^ (n - 1)` maximal chains: the
butterfly poset is a binomial poset with factorial function `B 0 = 1`, `B n = 2 ^ (n - 1)`. -/
theorem isBinomialPoset : IsBinomialPoset ButterflyPoset fun n ↦ 2 ^ (n - 1) := by
  classical
  refine isBinomialPoset_iff_card_atoms_mul.2
    ⟨⟨OrderEmbedding.ofStrictMono (elem · false) fun m n h ↦ elem_lt_elem.2 h⟩, rfl,
      fun s t hst ↦ ?_⟩
  have hgrade := lt_iff_grade_lt.1 hst
  obtain h1 | h2 := (Nat.succ_le_of_lt hgrade).eq_or_lt
  · -- In an interval of length `1`, the only atom is the top.
    have hatoms : {u ∈ Icc s t | s ⋖ u} = {t} := by
      ext u
      simp only [mem_filter, mem_Icc, mem_singleton, covBy_iff_grade_eq_add_one,
        le_iff_eq_or_grade_lt (y := t)]
      constructor
      · rintro ⟨⟨-, hut | hut⟩, hu⟩
        · exact hut
        · omega
      · rintro rfl
        exact ⟨⟨hst.le, .inl rfl⟩, h1.symm⟩
    rw [hatoms, card_singleton, ← h1]
    simp
  · -- In an interval of length at least `2`, the atoms are the two elements of rank one more.
    have hatoms : {u ∈ Icc s t | s ⋖ u} = univ.image (elem (grade ℕ s)) := by
      ext u
      simp only [mem_filter, mem_Icc, covBy_iff_grade_eq_add_one, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨-, hu⟩
        cases u with
        | bot => simp at hu
        | elem n b =>
          rw [grade_elem, Nat.add_right_cancel_iff] at hu
          exact ⟨b, hu ▸ rfl⟩
      · rintro ⟨b, rfl⟩
        refine ⟨⟨le_iff_eq_or_grade_lt.2 (.inr ?_), le_iff_eq_or_grade_lt.2 (.inr ?_)⟩, ?_⟩ <;>
          simp only [grade_elem] <;> omega
    rw [hatoms, card_image_of_injective _ fun a b h ↦ (elem.inj h).2, card_univ,
      Fintype.card_bool, ← pow_succ']
    congr 1
    omega

/-- The series `F = ∑ xⁿ / B(n)` of the butterfly poset, where `B 0 = 1` and `B n = 2 ^ (n - 1)`,
satisfies `F (1 - x / 2) = 1 + x / 2`, that is, `F = (1 + x / 2) / (1 - x / 2)`. -/
theorem mk_inv_two_pow_mul_one_sub_C_mul_X :
    PowerSeries.mk (fun n ↦ ((2 : ℚ) ^ (n - 1))⁻¹) * (1 - C 2⁻¹ * X) = 1 + C 2⁻¹ * X := by
  ext n
  rw [mul_sub, mul_one, mul_left_comm, map_sub, coeff_C_mul]
  obtain _ | _ | n := n
  · simp
  · norm_num
  · rw [coeff_succ_mul_X]
    simp [pow_succ]

/-- The butterfly poset is Eulerian: `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for `s ≤ t`. -/
theorem isEulerian : IsEulerian ButterflyPoset := by
  have h := isBinomialPoset
  have hF := mk_inv_two_pow_mul_one_sub_C_mul_X
  set F : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ ((2 : ℚ) ^ (n - 1))⁻¹
  -- The series of `(s, t) ↦ (-1) ^ ℓ(s, t)` is `G = (1 - x / 2) / (1 + x / 2)`.
  set G : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (((2 ^ (n - 1) : ℕ) : ℚ))⁻¹ • (-1 : ℚ) ^ n
  have hG : G * (1 + C 2⁻¹ * X) = 1 - C 2⁻¹ * X := by
    ext n
    rw [mul_add, mul_one, mul_left_comm, map_add, coeff_C_mul]
    obtain _ | _ | n := n
    · simp [G]
    · norm_num [G]
    · rw [coeff_succ_mul_X]
      simp [G, pow_succ]
      ring
  -- So `F G (1 - x / 2) (1 + x / 2) = (1 - x / 2) (1 + x / 2)`, and `F G = 1`.
  have hne : (1 - C (2⁻¹ : ℚ) * X) * (1 + C 2⁻¹ * X) ≠ 0 := fun h0 ↦ by
    simpa using congrArg constantCoeff h0
  have hFG : F * G = 1 := by
    refine mul_right_cancel₀ hne ?_
    calc F * G * ((1 - C 2⁻¹ * X) * (1 + C 2⁻¹ * X))
        = F * (1 - C 2⁻¹ * X) * (G * (1 + C 2⁻¹ * X)) := by ring
      _ = 1 * ((1 - C 2⁻¹ * X) * (1 + C 2⁻¹ * X)) := by rw [hF, hG]; ring
  -- The Möbius function corresponds to `F⁻¹ = G`.
  have hμ := h.reducedEquivPowerSeries_mu (K := ℚ)
  have hFinv : (PowerSeries.mk fun n ↦ algebraMap ℚ ℚ (((2 ^ (n - 1) : ℕ) : ℚ))⁻¹)⁻¹ʳ = G := by
    have hF' : (PowerSeries.mk fun n ↦ algebraMap ℚ ℚ (((2 ^ (n - 1) : ℕ) : ℚ))⁻¹) = F := by
      simp [F]
    rw [hF']
    exact Ring.inverse_unit (Units.mkOfMulEqOne F G hFG)
  rw [hFinv, ← AlgEquiv.eq_symm_apply] at hμ
  refine isEulerian_def.2 fun s t hst ↦ Int.cast_injective (α := ℚ) ?_
  have hcast := map_mu (Int.castRingHom ℚ) (map_one _) s t
  rw [eq_intCast] at hcast
  rw [hcast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have := congrArg (fun f : h.reducedIncidenceAlgebra ℚ ↦ (f : IncidenceAlgebra ℚ _) s t) hμ
  simpa [G, hst] using this

end TauCeti.ButterflyPoset
