/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.PolynomialPartitioning.HamSandwich
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The polynomial partitioning theorem

The partitioning theorem of Guth and Katz: let `σ` be a finite type with `n ≥ 1` elements and `μ`
a measure on `σ → ℝ`. For every `J` there are `J` nonzero polynomials `f₁, …, f_J` whose total
degrees sum to at most `2 n² 2^(J/n)` such that each of the `2^J` sign classes
`MvPolynomial.signClass f s` carries at most a `2^(-J)`-th part of the total mass of `μ`. For a
finite set `S` each sign class contains at most `#S / 2^J` points of `S`. Choosing `J` in terms
of a prescribed bound `D` on the sum of the degrees, each class carries at most
`2 (2n²)ⁿ D⁻ⁿ μ(univ)`.

In dimension `1` the bound is sharp up to the factor `2`: for Lebesgue measure on `[0, 1]` all
`2^J` classes must be nonempty, while polynomials whose degrees sum to `D` cut the line into at
most `D + 1` intervals.

## Implementation notes

The polynomials are built one at a time. Given `f₁, …, f_J`, the polynomial ham sandwich theorem
`MvPolynomial.exists_bisecting_polynomial`, applied to the restrictions of `μ` to the `2^J` sign
classes, gives one nonzero polynomial `g` bisecting all of them, of total degree at most any `D`
with `2^J < (n + D choose n)`; adding `g` to the family splits every class into its parts where `g`
is positive and where it is negative (`MvPolynomial.signClass_snoc`), and halves its mass. The
degree `D = ⌊n 2^(J/n)⌋` suffices, since `(n + D choose n) ≥ (D + 1)ⁿ / n! > nⁿ 2^J / n! ≥ 2^J`,
and summing these degrees over a geometric series with ratio `2^(1/n) ≥ 1 + (log 2) / n` gives the
bound `2 n² 2^(J/n)`.

## Main declarations

* `MvPolynomial.exists_partitioning_polynomials`: the partitioning theorem for measures.
* `MvPolynomial.exists_partitioning_polynomials_finset`: the partitioning theorem for finite sets.
* `MvPolynomial.exists_partitioning_polynomials_of_degree`: partitioning with a prescribed bound
  on the sum of the degrees.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), Theorem 4.1.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  Theorem 2.6.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- The degree used for the polynomial added at step `j`: the polynomial ham sandwich theorem in
degree `⌊n 2^(j/n)⌋` bisects `2^j` measures on `ℝⁿ`, since `2^j < (n + ⌊n 2^(j/n)⌋ choose n)`. -/
private theorem two_pow_lt_choose_add_floor {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    2 ^ j < (n + ⌊(n : ℝ) * 2 ^ ((j : ℝ) / n)⌋₊).choose n := by
  set D := ⌊(n : ℝ) * 2 ^ ((j : ℝ) / n)⌋₊
  have hpow : ((2 : ℝ) ^ ((j : ℝ) / n)) ^ n = 2 ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn),
      Real.rpow_natCast]
  -- `nⁿ 2^j < (D + 1)ⁿ`, because `n 2^(j/n) < D + 1`.
  have hlt : (n : ℝ) ^ n * 2 ^ j < ((D + 1 : ℕ) : ℝ) ^ n := by
    rw [← hpow, ← mul_pow]
    exact pow_lt_pow_left₀ (by simpa using Nat.lt_floor_add_one _) (by positivity) hn
  have hfact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hchoose : (((D + 1 : ℕ) : ℝ) ^ n) / n.factorial ≤ (n + D).choose n := by
    simpa [show n + D + 1 - n = D + 1 by omega] using Nat.pow_le_choose (α := ℝ) n (n + D)
  have hfact_pos : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have : (2 : ℝ) ^ j < (n + D).choose n := by
    refine lt_of_lt_of_le ?_ hchoose
    rw [lt_div_iff₀ hfact_pos]
    calc (2 : ℝ) ^ j * n.factorial ≤ 2 ^ j * (n : ℝ) ^ n := by gcongr
      _ = (n : ℝ) ^ n * 2 ^ j := mul_comm _ _
      _ < _ := hlt
  exact_mod_cast this

/-- The degrees `⌊n 2^(j/n)⌋` for `j < J` sum to at most `2 n² 2^(J/n)`. -/
private theorem sum_floor_le {n : ℕ} (hn : n ≠ 0) (J : ℕ) :
    ∑ j ∈ range J, (⌊(n : ℝ) * 2 ^ ((j : ℝ) / n)⌋₊ : ℝ) ≤ 2 * n ^ 2 * 2 ^ ((J : ℝ) / n) := by
  set a : ℝ := 2 ^ ((1 : ℝ) / n)
  have ha (k : ℕ) : (2 : ℝ) ^ ((k : ℝ) / n) = a ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
  -- `a = exp ((log 2) / n) ≥ 1 + (log 2) / n ≥ 1 + 1 / (2 n)`.
  have ha1 : 1 / (2 * n : ℝ) ≤ a - 1 := by
    have hlog : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hexp := Real.add_one_le_exp (Real.log 2 * (1 / n))
    rw [← Real.rpow_def_of_pos two_pos] at hexp
    have : 1 / (2 * n : ℝ) ≤ Real.log 2 * (1 / n) :=
      calc 1 / (2 * n : ℝ) = 1 / 2 * (1 / n) := by ring
        _ ≤ Real.log 2 * (1 / n) := by gcongr
    linarith
  -- The geometric series: `(a - 1) ∑_{j < J} a^j = a^J - 1`.
  have hgeom := geom_sum_mul a J
  have hS : 0 ≤ ∑ j ∈ range J, a ^ j := sum_nonneg fun j _ => by positivity
  have hsum : ∑ j ∈ range J, a ^ j ≤ 2 * n * a ^ J := by
    have h1 : (∑ j ∈ range J, a ^ j) * (1 / (2 * n)) ≤ a ^ J := by
      nlinarith [mul_le_mul_of_nonneg_left ha1 hS]
    rwa [mul_one_div, div_le_iff₀ (by positivity), mul_comm (a ^ J)] at h1
  calc ∑ j ∈ range J, (⌊(n : ℝ) * 2 ^ ((j : ℝ) / n)⌋₊ : ℝ)
      ≤ ∑ j ∈ range J, (n : ℝ) * a ^ j :=
        sum_le_sum fun j _ => (ha j).symm ▸ Nat.floor_le (by positivity)
    _ = n * ∑ j ∈ range J, a ^ j := (mul_sum _ _ _).symm
    _ ≤ n * (2 * n * a ^ J) := by gcongr
    _ = 2 * n ^ 2 * 2 ^ ((J : ℝ) / n) := by rw [ha]; ring

/-- The partitioning polynomials built one at a time, with the degree of the `j`-th bounded by
`⌊n 2^(j/n)⌋`. -/
private theorem exists_partitioning_polynomials_aux [Nonempty σ] (μ : Measure (σ → ℝ)) (J : ℕ) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧
      (∀ j : Fin J, (f j).totalDegree ≤
        ⌊(Fintype.card σ : ℝ) * 2 ^ ((j : ℕ) / (Fintype.card σ : ℝ))⌋₊) ∧
      ∀ s, 2 ^ J * μ (signClass f s) ≤ μ univ := by
  induction J with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun s => by simp⟩
  | succ J ih =>
    obtain ⟨f, hf0, hfD, hf⟩ := ih
    -- Bisect the restrictions of `μ` to the `2^J` sign classes of `f` by one polynomial `g`.
    obtain ⟨g, hg0, hgD, hg⟩ := exists_bisecting_polynomial
      (D := ⌊(Fintype.card σ : ℝ) * 2 ^ ((J : ℝ) / Fintype.card σ)⌋₊)
      (by simpa using two_pow_lt_choose_add_floor Fintype.card_ne_zero J)
      fun s : Fin J → Bool => μ.restrict (signClass f s)
    refine ⟨Fin.snoc f g, fun j => ?_, fun j => ?_, fun t => ?_⟩
    · cases j using Fin.lastCases <;> simp [hf0, hg0]
    · cases j using Fin.lastCases <;> simp [hfD, hgD]
    -- Each class of the extended family is half of a class of `f`.
    rw [← Fin.snoc_init_self t, signClass_snoc, pow_succ, mul_assoc]
    refine le_trans ?_ (hf (Fin.init t))
    gcongr 2 ^ J * ?_
    have h := hg (Fin.init t)
    cases t (Fin.last J)
    · simpa [Measure.restrict_apply, inter_comm] using h.two_mul_measure_negSet_le
    · simpa [Measure.restrict_apply, inter_comm] using h.two_mul_measure_posSet_le

/-- **The polynomial partitioning theorem** of Guth and Katz. Let `σ` be a finite type with
`n ≥ 1` elements and `μ` a measure on `σ → ℝ`. For every `J` there are `J` nonzero polynomials
`f₁, …, f_J` whose total degrees sum to at most `2 n² 2^(J/n)` such that each of the `2^J` sign
classes of the family has at most a `2^(-J)`-th part of the total mass of `μ`. -/
theorem exists_partitioning_polynomials [Nonempty σ] (μ : Measure (σ → ℝ)) (J : ℕ) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧
      ((∑ j, (f j).totalDegree : ℕ) : ℝ) ≤
        2 * Fintype.card σ ^ 2 * 2 ^ ((J : ℝ) / Fintype.card σ) ∧
      ∀ s, 2 ^ J * μ (signClass f s) ≤ μ univ := by
  obtain ⟨f, hf0, hfD, hf⟩ := exists_partitioning_polynomials_aux μ J
  refine ⟨f, hf0, ?_, hf⟩
  calc ((∑ j, (f j).totalDegree : ℕ) : ℝ)
      ≤ ∑ j : Fin J, (⌊(Fintype.card σ : ℝ) * 2 ^ ((j : ℕ) / (Fintype.card σ : ℝ))⌋₊ : ℝ) := by
        push_cast
        exact sum_le_sum fun j _ => by exact_mod_cast hfD j
    _ = ∑ j ∈ range J, (⌊(Fintype.card σ : ℝ) * 2 ^ ((j : ℝ) / Fintype.card σ)⌋₊ : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ =>
          (⌊(Fintype.card σ : ℝ) * 2 ^ ((j : ℝ) / Fintype.card σ)⌋₊ : ℝ)) J
    _ ≤ _ := sum_floor_le Fintype.card_ne_zero J

open scoped Classical in
/-- **The polynomial partitioning theorem** of Guth and Katz for finite sets. Let `σ` be a finite
type with `n ≥ 1` elements and `S` a finite subset of `σ → ℝ`. For every `J` there are `J`
nonzero polynomials `f₁, …, f_J` whose total degrees sum to at most `2 n² 2^(J/n)` such that each
of the `2^J` sign classes of the family contains at most `#S / 2^J` points of `S`. -/
theorem exists_partitioning_polynomials_finset [Nonempty σ] (S : Finset (σ → ℝ)) (J : ℕ) :
    ∃ f : Fin J → MvPolynomial σ ℝ, (∀ j, f j ≠ 0) ∧
      ((∑ j, (f j).totalDegree : ℕ) : ℝ) ≤
        2 * Fintype.card σ ^ 2 * 2 ^ ((J : ℝ) / Fintype.card σ) ∧
      ∀ s, 2 ^ J * #{x ∈ S | x ∈ signClass f s} ≤ #S := by
  obtain ⟨f, hf0, hfD, hf⟩ := exists_partitioning_polynomials (∑ x ∈ S, Measure.dirac x) J
  refine ⟨f, hf0, hfD, fun s => ?_⟩
  have key (A : Set (σ → ℝ)) : (∑ x ∈ S, Measure.dirac x) A = #{x ∈ S | x ∈ A} := by
    simp [Measure.dirac_apply, Set.indicator_apply]
  have := hf s
  simp only [key, Set.mem_univ, Finset.filter_true] at this
  exact_mod_cast this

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
  have hxn : x ^ n < 2 ^ (J + 1) :=
    calc x ^ n = (2 : ℝ) ^ (n * Real.logb 2 x) := by
          rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hx,
            Real.rpow_natCast]
      _ < 2 ^ (((J + 1 : ℕ)) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by exact_mod_cast Nat.lt_floor_add_one _)
      _ = 2 ^ (J + 1) := Real.rpow_natCast _ _
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [pow_succ' (2 : ℝ) J]

/-- **Polynomial partitioning with a prescribed degree.** Let `σ` be a finite type with `n`
elements, `μ` a measure on `σ → ℝ` and `D > 0` a real number. There are nonzero polynomials
`f₁, …, f_J` whose total degrees sum to at most `D` such that each sign class of the family has
measure at most `2 (2n²)ⁿ D⁻ⁿ μ(univ)`. The statement has content only when `n ≥ 1` and
`D > 2n² 2^(1/n)`; otherwise the bound is at least `μ(univ)`. -/
theorem exists_partitioning_polynomials_of_degree (μ : Measure (σ → ℝ)) {D : ℝ} (hD : 0 < D) :
    ∃ (J : ℕ) (f : Fin J → MvPolynomial σ ℝ), (∀ j, f j ≠ 0) ∧
      ((∑ j, (f j).totalDegree : ℕ) : ℝ) ≤ D ∧
      ∀ s, μ (signClass f s) ≤
        ENNReal.ofReal (2 * (2 * Fintype.card σ ^ 2) ^ Fintype.card σ * D⁻¹ ^ Fintype.card σ) *
          μ univ := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · -- In dimension `0` the bound is `2 μ(univ)`, and the empty family works.
    refine ⟨0, Fin.elim0, fun j => j.elim0, by simpa using hD.le, fun s => ?_⟩
    simpa [Fintype.card_eq_zero] using le_mul_of_one_le_left zero_le one_le_two
  set n := Fintype.card σ
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set x : ℝ := D / (2 * n ^ 2)
  have hx : 0 < x := by positivity
  -- Take `J = ⌊n log₂ x⌋`, the largest `J` with `2 n² 2^(J/n) ≤ D` when `x ≥ 1`.
  set J := ⌊n * Real.logb 2 x⌋₊
  obtain ⟨f, hf0, hfD, hf⟩ := exists_partitioning_polynomials μ J
  refine ⟨J, f, hf0, ?_, fun s => ?_⟩
  · rcases eq_or_ne J 0 with hJ | hJ
    · have : IsEmpty (Fin J) := hJ ▸ Fin.isEmpty'
      simpa using hD.le
    refine hfD.trans ?_
    calc 2 * (n : ℝ) ^ 2 * 2 ^ ((J : ℝ) / n) ≤ 2 * n ^ 2 * x := by
          gcongr; exact two_rpow_floor_mul_logb_div_le hx hJ
      _ = D := by simp only [x]; field_simp
  have hc : ((2 : ℝ) ^ J)⁻¹ ≤ 2 * (2 * n ^ 2) ^ n * D⁻¹ ^ n :=
    (inv_two_pow_floor_mul_logb_le hx).trans_eq (by simp only [x, div_pow, inv_pow]; field_simp)
  calc μ (signClass f s) = (2 ^ J)⁻¹ * (2 ^ J * μ (signClass f s)) :=
        (ENNReal.inv_mul_cancel_left (by simp) (by simp)).symm
    _ ≤ (2 ^ J)⁻¹ * μ univ := by gcongr; exact hf s
    _ = ENNReal.ofReal ((2 : ℝ) ^ J)⁻¹ * μ univ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat]
    _ ≤ _ := by gcongr

end MvPolynomial
