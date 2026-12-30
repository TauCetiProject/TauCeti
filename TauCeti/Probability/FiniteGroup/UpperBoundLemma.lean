/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Uniform
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The upper bound lemma of Diaconis and Shahshahani

For a measure `ν` on a finite group `G`, the **Plancherel sum** `Measure.plancherelSum ν` is the sum
over the nontrivial irreducible complex characters `χ` of `χ(1) ∑_{h,k} ν(h) ν(k) χ(h k⁻¹)`, where
`ν(g)` is the mass `ν.real {g}`. If `ρ` is a unitary representation affording `χ` and
`ν̂(ρ) = ∑_g ν(g) ρ(g)`, the term of `χ` is `χ(1)` times the trace of `ν̂(ρ) ν̂(ρ)*`.

By Plancherel's identity in character form
(`TauCeti.sum_characterDegree_mul_sum_sum_mul_irreducibleCharacter_mul_inv`), the sum over all
irreducible characters is `|G| ∑_g ν(g)²`, and the trivial character contributes `(∑_g ν(g))²`.
For a probability measure this gives Plancherel's identity
`|G| ∑_g (ν(g) − 1/|G|)² = plancherelSum ν`, the squared `ℓ²` distance to the uniform law `U` in
Fourier terms. With the Cauchy–Schwarz bound on total variation
(`MeasureTheory.tvDist_sq_le_card_mul_sum_sq`) it gives the **upper bound lemma**
`4 ‖ν − U‖² ≤ Re (plancherelSum ν)`, where `‖ν − U‖ = tvDist ν U / 2` is the total variation
distance normalized to lie in `[0, 1]`. Bounding the Fourier side of this inequality is how the
distance of a random walk on `G` to the uniform law is controlled.

## Main definitions

* `MeasureTheory.Measure.plancherelSum`: the Plancherel sum of a measure on a finite group.

## Main results

* `MeasureTheory.Measure.plancherelSum_def`: the Plancherel sum as a sum over the nontrivial
  irreducible characters.
* `MeasureTheory.Measure.plancherelSum_eq_card_mul_sum_sq_sub_sq`: for every measure,
  `plancherelSum ν = |G| ∑_g ν(g)² − (∑_g ν(g))²`.
* `MeasureTheory.Measure.card_mul_sum_sq_sub_inv_card_eq_plancherelSum`: **Plancherel's identity**
  `|G| ∑_g (ν(g) − 1/|G|)² = plancherelSum ν` for a probability measure.
* `MeasureTheory.Measure.plancherelSum_dirac`,
  `MeasureTheory.Measure.plancherelSum_uniformOfFinset_univ`: the Plancherel sum is `|G| − 1` for a
  point mass and `0` for the uniform law.
* `MeasureTheory.Measure.card_mul_sum_sq_dirac_sub_inv_card_eq`: for a point mass,
  `|G| ∑_x (ν(x) − 1/|G|)² = |G| − 1`.
* `MeasureTheory.Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum`: the **upper bound
  lemma** `4 (tvDist ν U / 2)² ≤ Re (plancherelSum ν)` for a probability measure.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: (2.9) on p. 269 and
  Theorem 8.1 on p. 317.
* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
-/

public section

open Finset

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G]

open scoped Classical in
/-- The **Plancherel sum** of a measure `ν` on a finite group: the sum over the nontrivial
irreducible complex characters `χ` of `χ(1) ∑_{h,k} ν(h) ν(k) χ(h k⁻¹)`, with `ν(g) = ν.real {g}`.
For a unitary representation `ρ` affording `χ` and `ν̂(ρ) = ∑_g ν(g) ρ(g)`, the term of `χ` is
`χ(1)` times the trace of `ν̂(ρ) ν̂(ρ)*`. -/
noncomputable def plancherelSum (ν : Measure G) : ℂ :=
  ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1,
    TauCeti.irreducibleCharacter ℂ i 1 *
      ∑ h, ∑ k, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) * TauCeti.irreducibleCharacter ℂ i (h * k⁻¹)

open scoped Classical in
/-- The Plancherel sum unfolded as the sum over the nontrivial irreducible complex characters `χ`
of `χ(1) ∑_{h,k} ν(h) ν(k) χ(h k⁻¹)`, giving access to the term of each character. -/
theorem plancherelSum_def (ν : Measure G) :
    plancherelSum ν = ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1,
      TauCeti.irreducibleCharacter ℂ i 1 *
        ∑ h, ∑ k, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) *
          TauCeti.irreducibleCharacter ℂ i (h * k⁻¹) := (rfl)

/-- The Plancherel sum of any measure on a finite group is `|G| ∑_g ν(g)² − (∑_g ν(g))²`: the sum
over all irreducible characters is `|G| ∑_g ν(g)²` by Plancherel's identity in character form, and
the trivial character contributes `(∑_g ν(g))²`. -/
theorem plancherelSum_eq_card_mul_sum_sq_sub_sq (ν : Measure G) :
    plancherelSum ν =
      ((Fintype.card G * ∑ g, ν.real {g} ^ 2 - (∑ g, ν.real {g}) ^ 2 : ℝ) : ℂ) := by
  classical
  set a : G → ℂ := fun g => (ν.real {g} : ℂ) with ha
  have hall := TauCeti.sum_characterDegree_mul_sum_sum_mul_irreducibleCharacter_mul_inv a a
  simp only [← TauCeti.irreducibleCharacter_one] at hall
  rw [plancherelSum_def, TauCeti.sum_irreducibleCharacter_ne_one ℂ fun χ =>
    χ 1 * ∑ h, ∑ k, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) * χ (h * k⁻¹)]
  simp only [Complex.ofReal_mul]
  rw [hall]
  simp [ha, sq, sum_mul_sum, Nat.card_eq_fintype_card]

variable [MeasurableSingletonClass G]

/-- The Plancherel sum of a point mass is `|G| - 1`. -/
@[simp]
theorem plancherelSum_dirac (g : G) : plancherelSum (dirac g) = Fintype.card G - 1 := by
  classical
  rw [plancherelSum_eq_card_mul_sum_sq_sub_sq]
  simp [measureReal_def, Set.indicator_apply, apply_ite ENNReal.toReal]

/-- **Plancherel's identity** for a probability measure `ν` on a finite group: `|G|` times the
squared `ℓ²` distance `∑_g (ν(g) − 1/|G|)²` from `ν` to the uniform law is the Plancherel sum. -/
theorem card_mul_sum_sq_sub_inv_card_eq_plancherelSum (ν : Measure G) [IsProbabilityMeasure ν] :
    (((Fintype.card G : ℝ) * ∑ g, (ν.real {g} - (Fintype.card G : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) =
      plancherelSum ν := by
  have hsum : ∑ g, ν.real {g} = 1 := by simp
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [plancherelSum_eq_card_mul_sum_sq_sub_sq, hsum]
  congr 1
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- For the point mass at an element of a finite group `G`, `|G|` times the squared `ℓ²` distance to
the uniform law is `|G| - 1`. -/
theorem card_mul_sum_sq_dirac_sub_inv_card_eq (g : G) :
    (Fintype.card G : ℝ) * ∑ x, ((dirac g).real {x} - (Fintype.card G : ℝ)⁻¹) ^ 2 =
      Fintype.card G - 1 := by
  apply Complex.ofReal_injective
  rw [card_mul_sum_sq_sub_inv_card_eq_plancherelSum, plancherelSum_dirac]
  push_cast
  rfl

/-- The Plancherel sum of the uniform law is `0`. -/
@[simp]
theorem plancherelSum_uniformOfFinset_univ :
    plancherelSum (uniformOfFinset (univ : Finset G)) = 0 := by
  rw [← card_mul_sum_sq_sub_inv_card_eq_plancherelSum]
  simp [measureReal_def]

/-- **The upper bound lemma** of Diaconis and Shahshahani: for a probability measure `ν` on a
finite group, `4 ‖ν − U‖² ≤ Re (plancherelSum ν)`, where `U` is the uniform law and
`‖ν − U‖ = tvDist ν U / 2` is the total variation distance normalized to lie in `[0, 1]`. -/
theorem four_mul_sq_tvDist_div_two_le_re_plancherelSum (ν : Measure G) [IsProbabilityMeasure ν] :
    4 * (tvDist ν (uniformOfFinset univ) / 2) ^ 2 ≤ (plancherelSum ν).re := by
  have hU (g : G) : (uniformOfFinset (univ : Finset G)).real {g} = (Fintype.card G : ℝ)⁻¹ := by
    simp [measureReal_def]
  rw [← card_mul_sum_sq_sub_inv_card_eq_plancherelSum, Complex.ofReal_re]
  calc 4 * (tvDist ν (uniformOfFinset univ) / 2) ^ 2 = tvDist ν (uniformOfFinset univ) ^ 2 := by
        ring
    _ ≤ _ := by simpa [hU] using tvDist_sq_le_card_mul_sum_sq ν (uniformOfFinset univ)

end MeasureTheory.Measure
