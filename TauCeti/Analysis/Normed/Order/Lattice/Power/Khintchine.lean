/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Power.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Algebra.Order.Module.Lattice
import TauCeti.Basic.Real.ConjExponents
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive

/-!
# Khintchine's inequality in vector lattices

For finitely many vectors `xᵢ` of a real vector lattice, the square function
`P₂(x) = (∑ i, |xᵢ| ^ 2) ^ (1 / 2)` is the lattice `ℓ²` sum `TauCeti.LatticePower 2 x`. The
Rademacher average `Zᵣ(x) = (𝔼 ε, |∑ i, εᵢ xᵢ| ^ r) ^ (1 / r)` over the `2 ^ n` sign patterns `ε` is
the lattice `ℓʳ` sum of the family `ε ↦ (2 ^ n) ^ (-1 / r) • ∑ i, εᵢ • xᵢ`, where `n` is the number
of vectors. Khintchine's inequality for real scalars, `‖a‖₂ ≤ A Kᵣ(a)` and `Kᵣ(a) ≤ B ‖a‖₂` for the
Rademacher moments `Kᵣ = TauCeti.rademacherMoment r`, transfers to the order inequalities
`P₂(x) ≤ A Zᵣ(x)` and `Zᵣ(x) ≤ B P₂(x)` with the same constants, in every real vector lattice.

The transfer is `TauCeti.LatticePower.le_smul_of_norm_mulVec_le`, applied to the identity matrix
and the matrix of sign patterns. It needs no completeness and no representation of the lattice by
functions.

## Main results

* `TauCeti.LatticePower.le_smul_of_norm_toLp_two_le_mul_rademacherMoment`: `P₂(x) ≤ A Zᵣ(x)`.
* `TauCeti.LatticePower.le_smul_of_rademacherMoment_le_mul_norm_toLp_two`: `Zᵣ(x) ≤ B P₂(x)`.
* `TauCeti.LatticePower.le_of_two_le`, `TauCeti.LatticePower.le_of_le_two` and
  `TauCeti.LatticePower.le_sqrt_smul`: the explicit constants `1` and, for `r ≥ 2`,
  `√(r - 1)` from monotonicity in the exponent and hypercontractivity.
* `TauCeti.LatticePower.norm_le_mul_rademacherMoment_one`: in a normed lattice,
  `‖P₂(x)‖ ≤ A 𝔼 ‖∑ i, εᵢ xᵢ‖` whenever `‖a‖₂ ≤ A K₁(a)` for real scalars.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume II,
  Proposition 7.2.14 and Theorem 7.2.15.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Theorem 1.d.6.
-/

public section

noncomputable section

open scoped ENNReal Matrix

namespace TauCeti

variable {ι E : Type*} [Fintype ι]

/-- The matrix of sign patterns `ε` of `ι`, scaled by `(2 ^ card ι) ^ (-1 / r)`: applied to a
scalar vector, its `ℓʳ` norm is the Rademacher moment `rademacherMoment r`. -/
private def signMatrix (r : ℝ) : Matrix (ι → ℤˣ) ι ℝ :=
  Matrix.of fun ε i ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) * ((ε i : ℤ) : ℝ)

private theorem sum_signMatrix_smul [AddCommGroup E] [Module ℝ E] (r : ℝ) (x : ι → E)
    (ε : ι → ℤˣ) :
    ∑ i, signMatrix r ε i • x i = (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i := by
  simp [signMatrix, Finset.smul_sum, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul]

variable [DecidableEq ι]

/-- Over an empty index type, the square function and the Rademacher average both vanish. -/
private theorem eq_zero_of_isEmpty [AddCommGroup E] [PartialOrder E] [Module ℝ E] [IsEmpty ι]
    {r : ℝ} {x : ι → E} {y z : E}
    (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal r)
      (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) z) :
    y = 0 ∧ z = 0 := by
  have hx : x = 0 := Subsingleton.elim _ _
  have hw : (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) = 0 := by
    ext ε
    simp
  rw [hx] at hy
  rw [hw] at hz
  exact ⟨latticePower_zero_iff.1 hy, latticePower_zero_iff.1 hz⟩

private theorem norm_toLp_signMatrix_mulVec {r : ℝ} (hr : 1 ≤ r) (a : ι → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal r) (signMatrix r *ᵥ a)‖ = rademacherMoment r a := by
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  have h : signMatrix r *ᵥ a =
      (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • fun ε : ι → ℤˣ ↦ ∑ i, ε i • a i := by
    ext ε
    simp [signMatrix, Matrix.mulVec, dotProduct, Finset.mul_sum, Units.smul_def, mul_assoc]
  rw [h, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    rademacherMoment_eq_mul_norm_toLp (zero_lt_one.trans_le hr)]

/-- The identity matrix applied to a family of vectors returns the family. -/
private theorem sum_one_smul [AddCommMonoid E] [Module ℝ E] (x : ι → E) (k : ι) :
    ∑ i, (1 : Matrix ι ι ℝ) k i • x i = x k := by
  simp [Matrix.one_apply]

/-- A comparison `Kₛ(a) ≤ A Kᵣ(a)` of Rademacher moments over a nonempty index type forces
`1 ≤ A`, by testing a single coordinate. -/
private theorem one_le_of_rademacherMoment_le_mul [Nonempty ι] {r s A : ℝ} (hr : r ≠ 0)
    (hs : s ≠ 0) (h : ∀ a : ι → ℝ, rademacherMoment s a ≤ A * rademacherMoment r a) : 1 ≤ A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa [rademacherMoment_single hr, rademacherMoment_single hs] using h (Pi.single i₀ 1)

section Order

variable [AddCommGroup E] [PartialOrder E] [Module ℝ E] [PosSMulMono ℝ E]

/-- **Lower Khintchine inequality in vector lattices.** If `‖a‖₂ ≤ A Kᵣ(a)` for all real vectors
`a` indexed by `ι`, then the square function `P₂(x)`, the lattice `ℓ²` sum of `x`, is at most
`A • Zᵣ(x)`, where the Rademacher average `Zᵣ(x)` is the lattice `ℓʳ` sum of
`ε ↦ (2 ^ card ι) ^ (-1 / r) • ∑ i, εᵢ • xᵢ`. -/
theorem LatticePower.le_smul_of_norm_toLp_two_le_mul_rademacherMoment {r : ℝ} (hr : 1 ≤ r)
    {x : ι → E} {y z : E} {A : ℝ} (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal r)
      (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) z)
    (hA : ∀ a : ι → ℝ, ‖WithLp.toLp 2 a‖ ≤ A * rademacherMoment r a) : y ≤ A • z := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  simp_rw [← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two] at hA
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_isEmpty hy hz
    simp
  have hA0 : 0 ≤ A := zero_le_one.trans (one_le_of_rademacherMoment_le_mul hr0.ne' two_ne_zero hA)
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  refine LatticePower.le_smul_of_norm_mulVec_le (p := 2) (r := ENNReal.ofReal r) (S := 1)
    (T := signMatrix r) (x := x)
    (by rwa [funext fun k ↦ sum_one_smul x k]) hA0 (fun a ↦ ?_) fun c hc ↦ ?_
  · rw [Matrix.one_mulVec, norm_toLp_signMatrix_mulVec hr,
      ← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two]
    exact hA a
  · simpa only [sum_signMatrix_smul] using hz.sum_smul_le hc

/-- **Upper Khintchine inequality in vector lattices.** If `Kᵣ(a) ≤ B ‖a‖₂` for all real vectors
`a` indexed by `ι`, then the Rademacher average `Zᵣ(x)`, the lattice `ℓʳ` sum of
`ε ↦ (2 ^ card ι) ^ (-1 / r) • ∑ i, εᵢ • xᵢ`, is at most `B • P₂(x)` for the square function
`P₂(x)`, the lattice `ℓ²` sum of `x`. -/
theorem LatticePower.le_smul_of_rademacherMoment_le_mul_norm_toLp_two {r : ℝ} (hr : 1 ≤ r)
    {x : ι → E} {y z : E} {B : ℝ}
    (hz : LatticePower (ENNReal.ofReal r)
      (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) z)
    (hy : LatticePower 2 x y)
    (hB : ∀ a : ι → ℝ, rademacherMoment r a ≤ B * ‖WithLp.toLp 2 a‖) : z ≤ B • y := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  simp_rw [← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two] at hB
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_isEmpty hy hz
    simp
  have hB0 : 0 ≤ B := zero_le_one.trans (one_le_of_rademacherMoment_le_mul two_ne_zero hr0.ne' hB)
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr⟩
  refine LatticePower.le_smul_of_norm_mulVec_le (p := ENNReal.ofReal r) (r := 2)
    (S := signMatrix r) (T := (1 : Matrix ι ι ℝ)) (x := x)
    (by simpa only [sum_signMatrix_smul] using hz) hB0 (fun a ↦ ?_) fun c hc ↦ ?_
  · rw [Matrix.one_mulVec, norm_toLp_signMatrix_mulVec hr,
      ← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two]
    exact hB a
  · simpa only [sum_one_smul] using hy.sum_smul_le hc

/-- For `r ≥ 2` the square function is below the Rademacher average: `P₂(x) ≤ Zᵣ(x)`. -/
theorem LatticePower.le_of_two_le {r : ℝ} (hr : 2 ≤ r) {x : ι → E} {y z : E}
    (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal r)
      (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) z) : y ≤ z := by
  simpa using hy.le_smul_of_norm_toLp_two_le_mul_rademacherMoment (A := 1) (one_le_two.trans hr)
    hz fun a ↦ by
      rw [← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two, one_mul]
      exact rademacherMoment_mono_exponent two_pos hr a

/-- For `1 ≤ r ≤ 2` the Rademacher average is below the square function: `Zᵣ(x) ≤ P₂(x)`. -/
theorem LatticePower.le_of_le_two {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2) {x : ι → E} {y z : E}
    (hz : LatticePower (ENNReal.ofReal r)
      (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) z)
    (hy : LatticePower 2 x y) : z ≤ y := by
  simpa using hz.le_smul_of_rademacherMoment_le_mul_norm_toLp_two (B := 1) hr hy fun a ↦ by
    rw [← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two, one_mul]
    exact rademacherMoment_mono_exponent (zero_lt_one.trans_le hr) hr2 a

/-- **Khintchine's inequality in vector lattices with the hypercontractive constant.** For
`r ≥ 2` the Rademacher average satisfies `Zᵣ(x) ≤ √(r - 1) • P₂(x)`. -/
theorem LatticePower.le_sqrt_smul {r : ℝ} (hr : 2 ≤ r) {x : ι → E} {y z : E}
    (hz : LatticePower (ENNReal.ofReal r)
      (fun ε : ι → ℤˣ ↦ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • ∑ i, ε i • x i) z)
    (hy : LatticePower 2 x y) : z ≤ √(r - 1) • y :=
  hz.le_smul_of_rademacherMoment_le_mul_norm_toLp_two (one_le_two.trans hr) hy fun a ↦ by
    have h := rademacherMoment_le_sqrt_mul one_lt_two hr a
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
    rwa [← rademacherSecondMoment_eq_norm_toLp_two ℝ, ← rademacherMoment_two]

end Order

section Normed

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [PosSMulMono ℝ E]

/-- **The lower Khintchine–Maurey estimate.** In a real normed lattice, if `‖a‖₂ ≤ A K₁(a)` for all
real vectors `a` indexed by `ι`, then the square function `P₂(x)`, the lattice `ℓ²` sum of `x`,
has norm at most `A 𝔼 ‖∑ i, εᵢ xᵢ‖`. -/
theorem LatticePower.norm_le_mul_rademacherMoment_one {x : ι → E} {y : E} {A : ℝ}
    (hy : LatticePower 2 x y)
    (hA : ∀ a : ι → ℝ, ‖WithLp.toLp 2 a‖ ≤ A * rademacherMoment 1 a) :
    ‖y‖ ≤ A * rademacherMoment 1 x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, latticePower_zero_iff] at hy
    simp [hy]
  have hA0 : 0 ≤ A := by
    refine zero_le_one.trans
      (one_le_of_rademacherMoment_le_mul (ι := ι) one_ne_zero two_ne_zero fun a ↦ ?_)
    rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two ℝ]
    exact hA a
  let w (ε : ι → ℤˣ) : E := (2 ^ Fintype.card ι : ℝ) ^ (-(1 / (1 : ℝ))) • ∑ i, ε i • x i
  have : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  -- The lattice `ℓ²` sum is dominated by `A • ∑ ε, |w ε|`, the lattice `ℓ¹` bound of `Z₁(x)`.
  have hle : y ≤ A • ∑ ε, |w ε| := by
    refine LatticePower.le_smul_of_norm_mulVec_le (p := 2) (r := ENNReal.ofReal 1) (S := 1)
      (T := signMatrix 1) (x := x)
      (by rwa [funext fun k ↦ sum_one_smul x k]) hA0 (fun a ↦ ?_) fun c hc ↦ ?_
    · rw [Matrix.one_mulVec, norm_toLp_signMatrix_mulVec le_rfl]
      exact hA a
    · have hc1 : ∀ ε ∈ Finset.univ, |c ε - (0 : (ι → ℤˣ) → ℝ) ε| ≤ 1 := fun ε _ ↦ by
        simpa using (PiLp.norm_apply_le _ ε).trans hc
      simpa only [sum_signMatrix_smul, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        zero_add, one_smul] using Finset.univ.sum_smul_le_sum_smul_add_smul_sum_abs hc1 w
  have hnorm : ∑ ε, ‖w ε‖ = rademacherMoment 1 x := by
    simp only [w, norm_smul, ← Finset.mul_sum, rademacherMoment_one, Finset.expect_eq_sum_div_card,
      Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, div_one, Real.rpow_neg_one,
      Nat.cast_pow, Nat.cast_ofNat, norm_pow, norm_inv, Real.norm_ofNat]
    ring
  calc ‖y‖ ≤ ‖A • ∑ ε, |w ε|‖ := by
        refine norm_le_norm_of_abs_le_abs ?_
        rw [abs_of_nonneg hy.nonneg, abs_of_nonneg (smul_nonneg hA0
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
        exact hle
    _ ≤ A * ∑ ε, ‖w ε‖ := by
        rw [norm_smul, Real.norm_of_nonneg hA0]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) hA0
        simp only [norm_abs_eq_norm]
    _ = A * rademacherMoment 1 x := by rw [hnorm]

end Normed

end TauCeti
