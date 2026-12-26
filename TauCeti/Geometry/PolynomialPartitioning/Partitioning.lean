/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Algebra.MvPolynomial.SignSets
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Pow.NthRoot
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Geometry.PolynomialPartitioning.HamSandwich
import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# The polynomial partitioning theorem

The polynomial partitioning theorem of Guth and Katz: for a measure `μ` on `ℝⁿ` with `n ≥ 1` and
for every `J` there are `J` nonzero polynomials, with total degrees summing to at most
`3/2 * n ^ 2 * 2 ^ (J / n)`, each of whose `2 ^ J` sign classes `MvPolynomial.signClass f ε`
carries at most the fraction `1 / 2 ^ J` of the total mass of `μ`. The product of the polynomials
is then one polynomial of degree at most `3/2 * n ^ 2 * 2 ^ (J / n)` whose zero set cuts space
into the sign classes, each with a small share of `μ`. For a finite set `S` in the place of `μ`,
each sign class contains at most `#S / 2 ^ J` points of `S`. This is the tool of incidence
geometry by which a configuration of points is cut into cells with few points each, while a line
or a curve of bounded degree meets few cells. Choosing `J` in terms of a prescribed bound `D` on
the sum of the degrees, each sign class carries at most `2 * (2 * n ^ 2) ^ n * D⁻¹ ^ n` times the
total mass of `μ`.

In dimension `1` the bound on the sum of the degrees is sharp up to a constant factor: for Lebesgue
measure on `[0, 1]` all `2 ^ J` classes must be nonempty, while polynomials whose degrees sum to `D`
cut the line into at most `D + 1` intervals.

The variables form any finite type `σ`, and `n` is its cardinality.

## Main declarations

* `MeasureTheory.Measure.exists_partitioning_polynomials_of_lt_choose`: partitioning with prescribed
  degrees. If `2 ^ j < (n + D j choose n)` for all `j < J`, there are nonzero polynomials
  `f 0, …, f (J - 1)`, with `f j` of total degree at most `D j`, each of whose sign classes
  carries at most the fraction `1 / 2 ^ J` of the mass of `μ`.
* `MeasureTheory.Measure.exists_partitioning_polynomials`: the polynomial partitioning theorem,
  with the bound `3/2 * n ^ 2 * 2 ^ (J / n)` on the sum of the degrees, for `n ≥ 1`.
* `Finset.exists_partitioning_polynomials_finset_of_lt_choose` and
  `Finset.exists_partitioning_polynomials_finset`: the same two statements for a finite set
  of points.
* `MeasureTheory.Measure.exists_partitioning_polynomials_of_degree`: partitioning with a prescribed
  bound on the sum of the degrees.

## Implementation notes

The polynomials are chosen one after another. Given `f 0, …, f (j - 1)`, the polynomial ham
sandwich theorem `MvPolynomial.exists_bisecting_polynomial` gives one nonzero polynomial `f j` of
degree at most `D j` that bisects the restrictions of `μ` to the `2 ^ j` sign classes of
`f 0, …, f (j - 1)`. The sign classes of `f 0, …, f j` are the parts of the previous ones on
which `f j` is positive or negative (`MvPolynomial.signClass_snoc`), so each carries at most half
of the mass of the class that it lies in.

For the bound on the degrees we take for `D j` the integer part of the `n`-th root of `n! * 2 ^ j`,
which satisfies `2 ^ j < (n + D j choose n)` (`Nat.lt_add_nthRoot_factorial_mul_choose`) and is
at most `n * 2 ^ (j / n)`. By `Real.geom_sum_le_pow_div_log` with `x = 2 ^ (1 / n)` these degrees
sum to at most `(n ^ 2 / log 2) * 2 ^ (J / n)`, and `1 / log 2 < 3 / 2`
(`Nat.sum_range_cast_nthRoot_factorial_mul_two_pow_le`).

The statements for a finite set are those for the counting measure on it, by
`MeasureTheory.Measure.mul_ncard_inter_le_of_mul_restrict_count_le`.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), 155–190, Theorem 4.1 and its proof, which we follow (numbering of the
  arXiv version, arXiv:1011.4105v3). The theorem there is for a finite set of points and bounds
  the degree of the product of the polynomials by a constant, which is not made explicit, times
  `2 ^ (J / n)`. Here it is proved for every measure, since the polynomial ham sandwich theorem
  holds for measures and the argument is the same, and the sum of the degrees is bounded with the
  constant `3/2 * n ^ 2`.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, Theorem 2.6 and its proof, for a finite set of points in the plane and the
  connected components of the complement of the zero set in the place of the sign classes. Each
  such component lies in one sign class, by `IsPreconnected.exists_subset_signClass`, so the
  bound for the sign classes gives the bound for the components.
* Larry Guth, *The polynomial method*, lecture notes for MIT 18.S997 (Fall 2012), lecture
  *Polynomial cell decompositions*, Theorems 1.1 and 5.1, for partitioning with a prescribed
  bound on the degree.
-/

public section

open MeasureTheory Set
open scoped Finset Nat ENNReal

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- **Polynomial partitioning with prescribed degrees.** Let `σ` be a finite type with `n`
elements, `μ` a measure on `σ → ℝ` and `D` a sequence of degrees with
`2 ^ j < (n + D j choose n)` for all `j < J`. Then there are nonzero polynomials
`f 0, …, f (J - 1)`, with `f j` of total degree at most `D j`, each of whose `2 ^ J` sign classes
carries at most the fraction `1 / 2 ^ J` of the total mass of `μ`. A measure of infinite total
mass satisfies the bound on the classes for every family. -/
theorem _root_.MeasureTheory.Measure.exists_partitioning_polynomials_of_lt_choose
    (μ : Measure (σ → ℝ)) (D : ℕ → ℕ) {J : ℕ}
    (hD : ∀ j < J, 2 ^ j < (Fintype.card σ + D j).choose (Fintype.card σ)) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧ (∀ j, (f j).totalDegree ≤ D j) ∧
      ∀ ε, 2 ^ J * μ (signClass f ε) ≤ μ univ := by
  induction J with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun ε => by simp⟩
  | succ J ih =>
    obtain ⟨f, hf0, hfD, hf⟩ := ih fun j hj => hD j (Nat.lt_succ_of_lt hj)
    -- One polynomial `g` bisects the restrictions of `μ` to the `2 ^ J` sign classes of `f`.
    obtain ⟨g, hg0, hgD, hg⟩ := exists_bisecting_polynomial (D := D J)
      (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        using hD J J.lt_succ_self) fun ε : Fin J → Bool => μ.restrict (signClass f ε)
    refine ⟨Fin.snoc f g,
      Fin.lastCases (by rwa [Fin.snoc_last]) fun j => by rw [Fin.snoc_castSucc]; exact hf0 j,
      Fin.lastCases (by rwa [Fin.snoc_last, Fin.val_last]) fun j => by
        rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact hfD j, fun ε => ?_⟩
    -- Each side of `g` carries at most half of the mass of the class of `Fin.init ε`.
    have hhalf : 2 * μ (signClass f (Fin.init ε) ∩
        if ε (Fin.last J) then posSet g else negSet g) ≤ μ (signClass f (Fin.init ε)) := by
      rw [inter_comm, ← Measure.restrict_apply_univ (signClass f (Fin.init ε))]
      refine (mul_le_mul_right (Measure.le_restrict_apply _ _) 2).trans ?_
      split_ifs
      exacts [(hg _).two_mul_measure_posSet_le, (hg _).two_mul_measure_negSet_le]
    calc 2 ^ (J + 1) * μ (signClass (Fin.snoc f g : Fin (J + 1) → MvPolynomial σ ℝ) ε)
        = 2 ^ J * (2 * μ (signClass f (Fin.init ε) ∩
            if ε (Fin.last J) then posSet g else negSet g)) := by
          rw [← signClass_snoc, Fin.snoc_init_self, pow_succ, mul_assoc]
      _ ≤ 2 ^ J * μ (signClass f (Fin.init ε)) := by gcongr
      _ ≤ μ univ := hf _

/-- **Polynomial partitioning of a finite set with prescribed degrees.** Let `σ` be a finite type
with `n` elements, `S` a finite subset of `σ → ℝ` and `D` a sequence of degrees with
`2 ^ j < (n + D j choose n)` for all `j < J`. Then there are nonzero polynomials
`f 0, …, f (J - 1)`, with `f j` of total degree at most `D j`, each of whose `2 ^ J` sign classes
contains at most `#S / 2 ^ J` points of `S`. -/
theorem _root_.Finset.exists_partitioning_polynomials_finset_of_lt_choose
    (S : Finset (σ → ℝ)) (D : ℕ → ℕ)
    {J : ℕ} (hD : ∀ j < J, 2 ^ j < (Fintype.card σ + D j).choose (Fintype.card σ)) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧ (∀ j, (f j).totalDegree ≤ D j) ∧
      ∀ ε, 2 ^ J * ((S : Set (σ → ℝ)) ∩ signClass f ε).ncard ≤ #S := by
  obtain ⟨f, hf0, hfD, hf⟩ := Measure.exists_partitioning_polynomials_of_lt_choose
    (Measure.count.restrict (S : Set (σ → ℝ))) D hD
  exact ⟨f, hf0, hfD, fun ε =>
    Measure.mul_ncard_inter_le_of_mul_restrict_count_le (by exact_mod_cast hf ε)⟩

section Nonempty

variable [Nonempty σ]

/-- **The polynomial partitioning theorem** of Guth and Katz. Let `σ` be a nonempty finite type
with `n` elements and let `μ` be a measure on `σ → ℝ`. For every `J` there are `J` nonzero
polynomials whose total degrees sum to at most `3/2 * n ^ 2 * 2 ^ (J / n)` and each of whose
`2 ^ J` sign classes carries at most the fraction `1 / 2 ^ J` of the total mass of `μ`. A measure
of infinite total mass satisfies the bound on the classes for every family. -/
theorem _root_.MeasureTheory.Measure.exists_partitioning_polynomials (μ : Measure (σ → ℝ)) (J : ℕ) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧
      (∑ j, ((f j).totalDegree : ℝ)) ≤
        3 / 2 * (Fintype.card σ : ℝ) ^ 2 * (2 : ℝ) ^ ((J : ℝ) / Fintype.card σ) ∧
      ∀ ε, 2 ^ J * μ (signClass f ε) ≤ μ univ := by
  obtain ⟨f, hf0, hfD, hf⟩ := Measure.exists_partitioning_polynomials_of_lt_choose μ
    (fun j => Nat.nthRoot (Fintype.card σ) ((Fintype.card σ)! * 2 ^ j))
    fun j _ => Nat.lt_add_nthRoot_factorial_mul_choose Fintype.card_ne_zero (2 ^ j)
  refine ⟨f, hf0, ?_, hf⟩
  calc ∑ j, ((f j).totalDegree : ℝ)
      ≤ ∑ j : Fin J, (Nat.nthRoot (Fintype.card σ) ((Fintype.card σ)! * 2 ^ (j : ℕ)) : ℝ) :=
        Finset.sum_le_sum fun j _ => Nat.cast_le.2 (hfD j)
    _ = ∑ j ∈ Finset.range J, (Nat.nthRoot (Fintype.card σ) ((Fintype.card σ)! * 2 ^ j) : ℝ) :=
        Fin.sum_univ_eq_sum_range
          (fun j => (Nat.nthRoot (Fintype.card σ) ((Fintype.card σ)! * 2 ^ j) : ℝ)) J
    _ ≤ _ := Nat.sum_range_cast_nthRoot_factorial_mul_two_pow_le Fintype.card_ne_zero J

/-- **The polynomial partitioning theorem** of Guth and Katz for finite sets. Let `σ` be a
nonempty finite type with `n` elements and let `S` be a finite subset of `σ → ℝ`. For every `J`
there are `J` nonzero polynomials whose total degrees sum to at most
`3/2 * n ^ 2 * 2 ^ (J / n)` and each of whose `2 ^ J` sign classes contains at most `#S / 2 ^ J`
points of `S`. -/
theorem _root_.Finset.exists_partitioning_polynomials_finset (S : Finset (σ → ℝ)) (J : ℕ) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧
      (∑ j, ((f j).totalDegree : ℝ)) ≤
        3 / 2 * (Fintype.card σ : ℝ) ^ 2 * (2 : ℝ) ^ ((J : ℝ) / Fintype.card σ) ∧
      ∀ ε, 2 ^ J * ((S : Set (σ → ℝ)) ∩ signClass f ε).ncard ≤ #S := by
  obtain ⟨f, hf0, hfD, hf⟩ :=
    Measure.exists_partitioning_polynomials (Measure.count.restrict (S : Set (σ → ℝ))) J
  exact ⟨f, hf0, hfD, fun ε =>
    Measure.mul_ncard_inter_le_of_mul_restrict_count_le (by exact_mod_cast hf ε)⟩

end Nonempty

/-- For `x > 0` and `J = ⌊n log₂ x⌋ ≥ 1`, `2^(J/n) ≤ x`. -/
private theorem two_rpow_floor_mul_logb_div_le {n : ℕ} {x : ℝ} (hx : 0 < x)
    (hJ : ⌊n * Real.logb 2 x⌋₊ ≠ 0) : (2 : ℝ) ^ ((⌊n * Real.logb 2 x⌋₊ : ℝ) / n) ≤ x := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun h => hJ (by simp [h])
  calc (2 : ℝ) ^ ((⌊n * Real.logb 2 x⌋₊ : ℝ) / n) ≤ 2 ^ Real.logb 2 x := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [div_le_iff₀ hn, mul_comm (Real.logb 2 x)]
        exact Nat.floor_le (zero_le_one.trans (Nat.floor_pos.1 (Nat.pos_of_ne_zero hJ)))
    _ = x := Real.rpow_logb two_pos (by norm_num) hx

/-- For `x > 0` and `J = ⌊n log₂ x⌋`, `2^(-J) ≤ 2 / xⁿ`, since `xⁿ = 2^(n log₂ x) < 2^(J + 1)`. -/
private theorem inv_two_pow_floor_mul_logb_le {n : ℕ} {x : ℝ} (hx : 0 < x) :
    ((2 : ℝ) ^ ⌊n * Real.logb 2 x⌋₊)⁻¹ ≤ 2 / x ^ n := by
  set J := ⌊n * Real.logb 2 x⌋₊
  have hxn : x ^ n < 2 ^ (J + 1) := by
    simpa only [J, Real.logb_pow] using Real.lt_pow_natFloor_logb_add_one one_lt_two (pow_pos hx n)
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [pow_succ' (2 : ℝ) J]

/-- **Polynomial partitioning with a prescribed degree.** Let `σ` be a finite type with `n`
elements, `μ` a measure on `σ → ℝ` and `D > 0` a real number. There are nonzero polynomials
`f₁, …, f_J` whose total degrees sum to at most `D` such that each sign class of the family has
measure at most `2 (2n²)ⁿ D⁻ⁿ μ(univ)`. The statement has content only when `n ≥ 1` and
`D > 2n² 2^(1/n)`; otherwise the bound is at least `μ(univ)`. -/
theorem _root_.MeasureTheory.Measure.exists_partitioning_polynomials_of_degree
    (μ : Measure (σ → ℝ)) {D : ℝ} (hD : 0 < D) :
    ∃ (J : ℕ) (f : Fin J → MvPolynomial σ ℝ), (∀ j, f j ≠ 0) ∧
      (∑ j, ((f j).totalDegree : ℝ)) ≤ D ∧
      ∀ ε, μ (signClass f ε) ≤
        ENNReal.ofReal (2 * (2 * Fintype.card σ ^ 2) ^ Fintype.card σ * D⁻¹ ^ Fintype.card σ) *
          μ univ := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · -- In dimension `0` the bound is `2 μ(univ)`, and the empty family works.
    refine ⟨0, Fin.elim0, fun j => j.elim0, by simpa using hD.le, fun ε => ?_⟩
    simpa [Fintype.card_eq_zero] using le_mul_of_one_le_left zero_le one_le_two
  set n := Fintype.card σ
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set x : ℝ := D / (2 * n ^ 2)
  have hx : 0 < x := by positivity
  -- Take `J = ⌊n log₂ x⌋`, the largest `J` with `2 n² 2^(J/n) ≤ D` when `x ≥ 1`.
  set J := ⌊n * Real.logb 2 x⌋₊
  obtain ⟨f, hf0, hfD, hf⟩ := Measure.exists_partitioning_polynomials μ J
  refine ⟨J, f, hf0, ?_, fun ε => ?_⟩
  · rcases eq_or_ne J 0 with hJ | hJ
    · have : IsEmpty (Fin J) := hJ ▸ Fin.isEmpty'
      simpa using hD.le
    refine hfD.trans ?_
    calc 3 / 2 * (n : ℝ) ^ 2 * 2 ^ ((J : ℝ) / n) ≤ 2 * n ^ 2 * x := by
          gcongr
          · norm_num
          · exact two_rpow_floor_mul_logb_div_le hx hJ
      _ = D := by simp only [x]; field_simp
  have hc : ((2 : ℝ) ^ J)⁻¹ ≤ 2 * (2 * n ^ 2) ^ n * D⁻¹ ^ n :=
    (inv_two_pow_floor_mul_logb_le hx).trans_eq (by simp only [x, div_pow, inv_pow]; field_simp)
  calc μ (signClass f ε) = (2 ^ J)⁻¹ * (2 ^ J * μ (signClass f ε)) :=
        (ENNReal.inv_mul_cancel_left (by simp) (by simp)).symm
    _ ≤ (2 ^ J)⁻¹ * μ univ := by gcongr; exact hf ε
    _ = ENNReal.ofReal ((2 : ℝ) ^ J)⁻¹ * μ univ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]
    _ ≤ _ := by gcongr

end MvPolynomial
