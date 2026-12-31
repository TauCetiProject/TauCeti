/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
public import TauCeti.Order.Grade.Butterfly
import Mathlib.RingTheory.PowerSeries.Inverse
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
* `TauCeti.ButterflyPoset.ringInverse_mk_inv_two_pow`: `F⁻¹ = ∑ (-1)ⁿ xⁿ / B(n)`.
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
      simp only [mem_filter, mem_Icc, covBy_iff_grade_eq_add_one, grade_eq_add_one_iff, mem_image,
        mem_univ, true_and]
      constructor
      · rintro ⟨-, b, rfl⟩
        exact ⟨b, rfl⟩
      · rintro ⟨b, rfl⟩
        refine ⟨⟨le_iff_eq_or_grade_lt.2 (.inr ?_), le_iff_eq_or_grade_lt.2 (.inr ?_)⟩, b, rfl⟩ <;>
          simp only [grade_elem] <;> omega
    rw [hatoms, card_image_of_injective _ fun a b h ↦ (elem.inj h).2, card_univ,
      Fintype.card_bool, ← pow_succ']
    congr 1
    omega

/-- The series `F = ∑ xⁿ / B(n)` of the butterfly poset, where `B 0 = 1` and `B n = 2 ^ (n - 1)`,
satisfies `F (1 - x / 2) = 1 + x / 2`, that is, `F = (1 + x / 2) / (1 - x / 2)`. By
`TauCeti.IsBinomialPoset.reducedEquivPowerSeries_zeta`, `F` is the power series of the zeta function
of the butterfly poset. -/
theorem mk_inv_two_pow_mul_one_sub_C_mul_X {K : Type*} [CommRing K] [Algebra ℚ K] :
    (PowerSeries.mk fun n ↦ algebraMap ℚ K ((2 ^ (n - 1) : ℕ) : ℚ)⁻¹) *
        (1 - C (algebraMap ℚ K 2⁻¹) * X) = 1 + C (algebraMap ℚ K 2⁻¹) * X := by
  have hℚ : (PowerSeries.mk fun n ↦ (((2 ^ (n - 1) : ℕ) : ℚ))⁻¹) * (1 - C 2⁻¹ * X) =
      1 + C 2⁻¹ * X := by
    ext n
    rw [mul_sub, mul_one, mul_left_comm, map_sub, coeff_C_mul]
    obtain _ | _ | n := n
    · simp
    · norm_num
    · rw [coeff_succ_mul_X]
      simp [pow_succ]
  have hK := congrArg (PowerSeries.map (algebraMap ℚ K)) hℚ
  simp only [map_mul, map_sub, map_add, map_one, map_C, map_X] at hK
  convert hK using 2
  ext n
  simp

/-- The inverse of the series `F = ∑ xⁿ / B(n)` of the butterfly poset is `F` with `x` replaced by
`-x`, that is, `∑ (-1)ⁿ xⁿ / B(n)`. By `TauCeti.IsBinomialPoset.reducedEquivPowerSeries_mu`, it is
the power series of the Möbius function of the butterfly poset. -/
theorem ringInverse_mk_inv_two_pow {K : Type*} [CommRing K] [Algebra ℚ K] :
    (PowerSeries.mk fun n ↦ algebraMap ℚ K ((2 ^ (n - 1) : ℕ) : ℚ)⁻¹)⁻¹ʳ =
      PowerSeries.mk fun n ↦ (-1) ^ n * algebraMap ℚ K ((2 ^ (n - 1) : ℕ) : ℚ)⁻¹ := by
  set c := C (algebraMap ℚ K 2⁻¹)
  set F : K⟦X⟧ := PowerSeries.mk fun n ↦ algebraMap ℚ K ((2 ^ (n - 1) : ℕ) : ℚ)⁻¹
  set G : K⟦X⟧ := PowerSeries.mk fun n ↦ (-1) ^ n * algebraMap ℚ K ((2 ^ (n - 1) : ℕ) : ℚ)⁻¹
  have hF : F * (1 - c * X) = 1 + c * X := mk_inv_two_pow_mul_one_sub_C_mul_X
  -- Replacing `x` by `-x` in `hF` gives `G (1 + x / 2) = 1 - x / 2`.
  have hc : rescale (-1 : K) c = c := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with hn <;> simp [hn]
  have hG : G * (1 + c * X) = 1 - c * X := by
    simpa [F, G, hc, rescale_mk, rescale_neg_one_X, ← sub_eq_add_neg] using
      congrArg (rescale (-1 : K)) hF
  -- So `F G (1 - x / 2) (1 + x / 2) = (1 + x / 2) (1 - x / 2)`, and `F G = 1` since
  -- `(1 - x / 2) (1 + x / 2)` is a unit.
  have hunit : IsUnit ((1 - c * X) * (1 + c * X)) := by
    simp [isUnit_iff_constantCoeff, c]
  have hFG : F * G = 1 :=
    hunit.mul_left_injective (by linear_combination (G * (1 + c * X)) * hF + (1 + c * X) * hG)
  simpa using (Ring.inverse_mul_eq_iff_eq_mul F 1 G (.of_mul_eq_one G hFG)).2 hFG.symm

/-- The butterfly poset is Eulerian: `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for `s ≤ t`. -/
theorem isEulerian : IsEulerian ButterflyPoset := by
  have h := isBinomialPoset
  have hμ := h.reducedEquivPowerSeries_mu (K := ℚ)
  have hG : (PowerSeries.mk fun n ↦ (-1) ^ n * algebraMap ℚ ℚ ((2 ^ (n - 1) : ℕ) : ℚ)⁻¹) =
      PowerSeries.mk fun n ↦ (((2 ^ (n - 1) : ℕ) : ℚ))⁻¹ • (-1 : ℚ) ^ n := by
    simp [mul_comm]
  rw [ringInverse_mk_inv_two_pow, hG, ← AlgEquiv.eq_symm_apply] at hμ
  refine isEulerian_def.2 fun s t hst ↦ Int.cast_injective (α := ℚ) ?_
  have hcast := map_mu (Int.castRingHom ℚ) (map_one _) s t
  rw [eq_intCast] at hcast
  rw [hcast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have := congrArg (fun f : h.reducedIncidenceAlgebra ℚ ↦ (f : IncidenceAlgebra ℚ _) s t) hμ
  simpa [hst] using this

end TauCeti.ButterflyPoset
