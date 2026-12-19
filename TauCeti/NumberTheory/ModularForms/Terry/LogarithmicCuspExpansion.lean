/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Logarithmic cusp expansions for a supplied nilpotent block

This file treats one fixed cusp monodromy whose logarithm is supplied as a scalar matrix plus a
nilpotent matrix. After the exponential gauge removes the monodromy, the existing scalar Laurent
construction is applied coordinate by coordinate. No Jordan classification or new automorphic
carrier is introduced.

This is the supplied scalar-plus-nilpotent-block specialization of the holomorphic logarithmic
expansion construction in Knopp–Mason §2.2.

## References

* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms*,
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, pp. 4–6.
-/

public noncomputable section

open Asymptotics Filter Function Matrix UpperHalfPlane
open scoped Manifold MatrixGroups Matrix.Norms.Operator Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential gauge which removes a supplied logarithm of cusp monodromy. -/
def logarithmicCuspGauge (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (z : ℍ) : ι → ℂ :=
  (NormedSpace.exp ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) • A)).mulVec (F z)

/-- The coordinate Laurent series of the periodic logarithmic gauge. -/
def logarithmicCuspLaurent (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (i : ι) : LaurentSeries ℂ :=
  UpperHalfPlane.laurentQExpansion w fun z ↦ logarithmicCuspGauge w A F z i

/-- A supplied nilpotence exponent truncates the analytic matrix exponential. -/
theorem _root_.Matrix.exp_smul_eq_sum_of_pow_eq_zero (t : ℂ) (N : Matrix ι ι ℂ) (ell : ℕ)
    (hN : N ^ ell = 0) :
    NormedSpace.exp (t • N) =
      ∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ • ((t ^ j) • N ^ j) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  change (∑' j : ℕ, (j.factorial : ℚ)⁻¹ • (t • N) ^ j) = _
  rw [tsum_eq_sum (s := Finset.range ell) (fun j hj ↦ by
    have hell : ell ≤ j := by simpa using hj
    rw [smul_pow, pow_eq_zero_of_le hell hN, smul_zero, smul_zero])]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [smul_pow]

/-- The analytic exponential of a scalar identity matrix is the scalar complex exponential. -/
theorem _root_.Matrix.exp_smul_one (t : ℂ) :
    NormedSpace.exp (t • (1 : Matrix ι ι ℂ)) = Complex.exp t • 1 := by
  rw [show t • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ t) by
    ext a b
    by_cases hab : a = b <;> simp [hab],
    Matrix.exp_diagonal]
  ext a b
  by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]

/-- With a supplied scalar-plus-nilpotent decomposition, the negative-exponent cusp gauge applied
to `F` is a scalar complex exponential times a finite matrix polynomial acting on `F`. -/
theorem logarithmicCuspGauge_eq_finite_nilpotent (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hA : A = r • (1 : Matrix ι ι ℂ) + N)
    (hN : N ^ ell = 0) (z : ℍ) :
    logarithmicCuspGauge w A F z =
      (Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) ^ j) • N ^ j))).mulVec (F z) := by
  let c : ℂ := -(2 * Real.pi * Complex.I * (z : ℂ) / w)
  have hcomm : Commute (c • (r • (1 : Matrix ι ι ℂ))) (c • N) :=
    (((Commute.one_left N).smul_left r).smul_left c).smul_right c
  rw [logarithmicCuspGauge, hA, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
    Matrix.exp_smul_eq_sum_of_pow_eq_zero c N ell hN, smul_smul, Matrix.exp_smul_one,
    smul_mul, one_mul]

private theorem mdifferentiableAt_logarithmicCuspGauge_scalar (w : ℝ) (z : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ ↦ -(2 * Real.pi * Complex.I * (z : ℂ) / w)) z := by
  have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (-((((fun _ : ℍ ↦ (2 : ℂ)) * fun _ ↦ (Real.pi : ℂ)) *
        fun _ ↦ Complex.I) * (fun z : ℍ ↦ (z : ℂ)) * fun _ ↦ ((w : ℂ)⁻¹))) z :=
    (((mdifferentiableAt_const.mul mdifferentiableAt_const).mul
      mdifferentiableAt_const).mul (mdifferentiable_coe z)).mul mdifferentiableAt_const |>.neg
  refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [Pi.neg_apply, Pi.mul_apply, div_eq_mul_inv]

private theorem mdifferentiableAt_logarithmicCuspGauge_entry
    (w : ℝ) (N : Matrix ι ι ℂ) (ell : ℕ) (i k : ι) (z : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ ↦ ∑ j ∈ Finset.range ell, ((j.factorial : ℂ)⁻¹) *
        ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) ^ j * (N ^ j) i k)) z := by
  let term : ℕ → ℍ → ℂ := fun j z ↦ ((j.factorial : ℂ)⁻¹) *
    ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) ^ j * (N ^ j) i k)
  have hterm (j : ℕ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (term j) z :=
    (mdifferentiableAt_const (c := ((j.factorial : ℂ)⁻¹))).mul
      (((mdifferentiableAt_logarithmicCuspGauge_scalar w z).pow j).mul
        (mdifferentiableAt_const (c := (N ^ j) i k)))
  have hsum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (∑ j ∈ Finset.range ell, term j) z :=
    MDifferentiableAt.sum fun j _hj ↦ hterm j
  refine hsum.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [term, Finset.sum_apply]

/-- Holomorphy of the original vector-valued function implies holomorphy of its logarithmic
gauge. Under the decomposition, only the nilpotent exponential truncates; a scalar exponential
times the resulting finite matrix polynomial acts on `F`. -/
theorem eventually_mdifferentiableAt_logarithmicCuspGauge_of_mdifferentiableAt
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hFhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ F z i) z) :
    ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ logarithmicCuspGauge w A F z i) z := by
  have hFall : ∀ᶠ z in atImInfty, ∀ i,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ F z i) z :=
    Filter.eventually_all.2 hFhol
  intro i
  filter_upwards [hFall] with z hz
  have hc := mdifferentiableAt_logarithmicCuspGauge_scalar w z
  have hexp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / w) * r)) z := by
    have hcomp := (Complex.differentiable_exp.mdifferentiable _).comp z
      (hc.mul (mdifferentiableAt_const (c := r)))
    refine hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply, Pi.mul_apply]
  have hfinite : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ ↦
        ((Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
          (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
            (((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) ^ j) • N ^ j))).mulVec
          (F z)) i) z := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    let term : ι → ℍ → ℂ := fun k z ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / w) * r) *
        (∑ j ∈ Finset.range ell, ((j.factorial : ℂ)⁻¹) *
          ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) ^ j * (N ^ j) i k)) * F z k
    have hterm (k : ι) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (term k) z := by
      have hentry := mdifferentiableAt_logarithmicCuspGauge_entry w N ell i k z
      exact (hexp.mul hentry).mul (hz k)
    have hsum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (∑ k ∈ Finset.univ, term k) z :=
      MDifferentiableAt.sum fun k _hk ↦ hterm k
    refine hsum.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _hk
    dsimp only [term]
    congr 2
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _hj
    simp [Matrix.smul_apply, Rat.smul_def, smul_eq_mul, mul_assoc]
  refine hfinite.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  exact congrFun (logarithmicCuspGauge_eq_finite_nilpotent w A N r ell F hA hN y) i

/-- Applying the inverse gauge recovers the original vector-valued function. -/
theorem exp_mulVec_logarithmicCuspGauge (w : ℝ) (A : Matrix ι ι ℂ)
    (F : ℍ → ι → ℂ) (z : ℍ) :
    (NormedSpace.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) • A)).mulVec
      (logarithmicCuspGauge w A F z) = F z := by
  rw [logarithmicCuspGauge, Matrix.mulVec_mulVec]
  have hneg : (-(2 * Real.pi * Complex.I * (z : ℂ) / w)) • A =
      -((2 * Real.pi * Complex.I * (z : ℂ) / w) • A) := by
    simp
  rw [hneg, show NormedSpace.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) • A) *
      NormedSpace.exp (-((2 * Real.pi * Complex.I * (z : ℂ) / w) • A)) = 1 by
    have hnative := SemiconjBy.exp_neg_mul_mul_exp_eq_self (𝔸 := Matrix ι ι ℂ)
      (show SemiconjBy (1 : Matrix ι ι ℂ)
        (-((2 * Real.pi * Complex.I * (z : ℂ) / w) • A))
        (-((2 * Real.pi * Complex.I * (z : ℂ) / w) • A)) by simp)
    convert hnative using 1
    simp only [NormedSpace.exp_eq_tsum_rat, mul_one, neg_neg]
    rfl,
    Matrix.one_mulVec]

/-- The exponential gauge is periodic when the supplied translation is the exponential of its
logarithm. -/
theorem periodic_logarithmicCuspGauge (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z)) :
    ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w := by
  by_cases hw : w = 0
  · subst w
    exact fun _ z ↦ by simp
  have hvadd : ∀ z, logarithmicCuspGauge w A F (w +ᵥ z) =
      logarithmicCuspGauge w A F z := by
    intro z
    rw [logarithmicCuspGauge, logarithmicCuspGauge, hF, Matrix.mulVec_mulVec]
    congr 1
    have hcomm : Commute
        ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) • A)
        ((-(2 * Real.pi * Complex.I)) • A) :=
      (Commute.refl A).smul_left _ |>.smul_right _
    have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    rw [show (-(2 * Real.pi * Complex.I * ((w +ᵥ z : ℍ) : ℂ) / w)) • A =
        (-(2 * Real.pi * Complex.I * (z : ℂ) / w)) • A +
          (-(2 * Real.pi * Complex.I)) • A by
        rw [UpperHalfPlane.coe_vadd]
        rw [show -(2 * Real.pi * Complex.I * ((w : ℂ) + (z : ℂ)) / w) =
            -(2 * Real.pi * Complex.I * (z : ℂ) / w) - 2 * Real.pi * Complex.I by
          field_simp [hwc]
          ring,
          sub_smul]
        rw [sub_eq_add_neg]
        congr 1
        exact (neg_smul (2 * (Real.pi : ℂ) * Complex.I) A).symm,
      Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc,
      show (-(2 * Real.pi * Complex.I)) • A = -((2 * Real.pi * Complex.I) • A) by simp,
      show NormedSpace.exp (-((2 * Real.pi * Complex.I) • A)) *
          NormedSpace.exp ((2 * Real.pi * Complex.I) • A) = 1 by
        have hnative := SemiconjBy.exp_neg_mul_mul_exp_eq_self
          (𝔸 := Matrix ι ι ℂ) (show SemiconjBy (1 : Matrix ι ι ℂ)
            ((2 * Real.pi * Complex.I) • A) ((2 * Real.pi * Complex.I) • A) by simp)
        convert hnative using 1
        simp only [NormedSpace.exp_eq_tsum_rat, mul_one]
        rfl,
      mul_one]
  intro i z
  simp only [Function.comp_apply]
  rcases le_or_gt z.im 0 with hz | hz
  · exact congrArg (fun u ↦ logarithmicCuspGauge w A F u i)
      (ofComplex_apply_eq_of_im_nonpos (by simpa using hz) hz)
  · have hzw : 0 < (z + (w : ℂ)).im := by simpa using hz
    rw [ofComplex_apply_of_im_pos hzw, ofComplex_apply_of_im_pos hz,
      show (⟨z + (w : ℂ), hzw⟩ : ℍ) = w +ᵥ (⟨z, hz⟩ : ℍ) from
        _root_.UpperHalfPlane.ext (by simp [add_comm])]
    exact congrFun (hvadd _) i

/-- The canonical translate of an upper-half-plane point whose real part lies in one period
strip.  It has the same imaginary part as the original point. -/
def periodStripRepresentative (w : ℝ) (z : ℍ) : ℍ :=
  (((-(Int.floor (z.re / w)) : ℤ) : ℝ) * w) +ᵥ z

@[simp]
theorem periodStripRepresentative_im (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z).im = z.im := by
  simp [periodStripRepresentative]

/-- For positive width, the canonical representative belongs to the half-open period strip. -/
theorem periodStripRepresentative_re_mem (w : ℝ) (z : ℍ) (hw : 0 < w) :
    (periodStripRepresentative w z).re ∈ Set.Ico 0 w := by
  let n := Int.floor (z.re / w)
  have hn₀ : (n : ℝ) * w ≤ z.re :=
    (le_div_iff₀ hw).mp (Int.floor_le (z.re / w))
  have hn₁ : z.re < ((n : ℝ) + 1) * w :=
    (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (z.re / w))
  change 0 ≤ ((-n : ℤ) : ℝ) * w + z.re ∧ ((-n : ℤ) : ℝ) * w + z.re < w
  push_cast
  constructor <;> linarith

/-- Periodicity identifies the logarithmic gauge with its value on the canonical period-strip
representative. -/
theorem logarithmicCuspGauge_periodStripRepresentative (w : ℝ) (A : Matrix ι ι ℂ)
    (F : ℍ → ι → ℂ)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (z : ℍ) :
    logarithmicCuspGauge w A F (periodStripRepresentative w z) =
      logarithmicCuspGauge w A F z := by
  funext i
  let n : ℤ := -Int.floor (z.re / w)
  have hp := (periodic_logarithmicCuspGauge w A F hF i).int_mul n (z : ℂ)
  simp only [Function.comp_apply] at hp
  have him : 0 < ((z : ℂ) + (n : ℂ) * (w : ℂ)).im := by simpa using z.im_pos
  convert hp using 1
  · apply congrArg (fun u : ℍ ↦ logarithmicCuspGauge w A F u i)
    rw [ofComplex_apply_of_im_pos him]
    ext
    simp [periodStripRepresentative, n, add_comm]
  · apply congrArg (fun u : ℍ ↦ logarithmicCuspGauge w A F u i)
    rw [ofComplex_apply_of_im_pos z.im_pos]

private theorem periodStripRepresentative_isBigO_im (w : ℝ) (hw : 0 < w) :
    (fun z : ℍ ↦ (periodStripRepresentative w z : ℂ)) =O[atImInfty]
      fun z ↦ z.im := by
  have him : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im :=
    (atImInfty_mem _).mpr ⟨1, fun _ hz ↦ hz⟩
  refine IsBigO.of_bound (w + 1) (him.mono fun z hz ↦ ?_)
  have hre := periodStripRepresentative_re_mem w z hw
  rw [Real.norm_of_nonneg z.im_pos.le]
  calc
    ‖(periodStripRepresentative w z : ℂ)‖ ≤
        |(periodStripRepresentative w z).re| + |(periodStripRepresentative w z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = (periodStripRepresentative w z).re + z.im := by
      rw [abs_of_nonneg hre.1, periodStripRepresentative_im, abs_of_pos z.im_pos]
    _ ≤ w + z.im := by linarith [hre.2.le]
    _ ≤ (w + 1) * z.im := by nlinarith [hw.le]

private theorem isBigO_logarithmicCuspGauge_scalar (w : ℝ) (hw : 0 < w) :
    (fun z : ℍ ↦ -(2 * Real.pi * Complex.I *
      (periodStripRepresentative w z : ℂ) / w)) =O[atImInfty] fun z ↦ z.im := by
  refine (((periodStripRepresentative_isBigO_im w hw).const_mul_left
    (-(2 * (Real.pi : ℂ) * Complex.I))).const_mul_left (w : ℂ)⁻¹).congr_left fun z ↦ ?_
  simp only [div_eq_mul_inv]
  ring

private theorem exists_isBigO_exp_logarithmicCuspGauge_scalar
    (w : ℝ) (r : ℂ) (hw : 0 < w) :
    ∃ D : ℝ, (fun z : ℍ ↦ Complex.exp
      (-(2 * Real.pi * Complex.I * (periodStripRepresentative w z : ℂ) / w) * r))
        =O[atImInfty] fun z ↦ Real.exp (D * z.im) := by
  let c : ℍ → ℂ := fun z ↦
    -(2 * Real.pi * Complex.I * (periodStripRepresentative w z : ℂ) / w)
  have hc : c =O[atImInfty] fun z ↦ z.im := by
    simpa only [c] using isBigO_logarithmicCuspGauge_scalar w hw
  have hcr : (fun z ↦ c z * r) =O[atImInfty] fun z ↦ z.im :=
    (hc.const_mul_left r).congr_left fun z ↦ by ring
  obtain ⟨D, _hD, hcrD⟩ := hcr.exists_pos
  refine ⟨D, IsBigO.of_bound 1 (hcrD.bound.mono fun z hz ↦ ?_)⟩
  rw [one_mul, Real.norm_eq_abs, Real.abs_exp]
  exact (Complex.norm_exp_le_exp_norm _).trans
    (Real.exp_le_exp.mpr (by simpa [c, Real.norm_of_nonneg z.im_pos.le] using hz))

/-- A uniform exponential bound for the original function on canonical period-strip
representatives implies exponential growth of every gauge coordinate.  Thus growth is not an
extra hypothesis on the gauge. -/
theorem isBigO_logarithmicCuspGauge_of_isBigO_periodStripRepresentative
    (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (hFgrowth : ∃ C : ℝ, ∀ i,
      (fun z ↦ F (periodStripRepresentative w z) i) =O[atImInfty]
        fun z ↦ Real.exp (C * z.im)) :
    ∀ i, ∃ C : ℝ, (fun z ↦ logarithmicCuspGauge w A F z i) =O[atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  obtain ⟨C, hFC⟩ := hFgrowth
  let c : ℍ → ℂ := fun z ↦
    -(2 * Real.pi * Complex.I * (periodStripRepresentative w z : ℂ) / w)
  have hc : c =O[atImInfty] fun z ↦ z.im := by
    simpa only [c] using isBigO_logarithmicCuspGauge_scalar w hw
  obtain ⟨D, hexp₀⟩ := exists_isBigO_exp_logarithmicCuspGauge_scalar w r hw
  have hexp : (fun z ↦ Complex.exp (c z * r)) =O[atImInfty]
      fun z ↦ Real.exp (D * z.im) := by
    simpa only [c] using hexp₀
  have hpowexp (j : ℕ) : (fun z : ℍ ↦ z.im ^ j) =O[atImInfty]
      fun z ↦ Real.exp z.im := by
    rw [UpperHalfPlane.atImInfty]
    have h := (isLittleO_pow_exp_pos_mul_atTop j zero_lt_one).isBigO.comp_tendsto
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)
    exact (h.congr_left (fun z ↦ rfl)).congr_right fun z ↦ by simp
  intro i
  refine ⟨D + 1 + C, ?_⟩
  have hterms (k : ι) (j : ℕ) :
      (fun z ↦ Complex.exp (c z * r) * (((j.factorial : ℂ)⁻¹) *
        (c z ^ j * (N ^ j) i k)) * F (periodStripRepresentative w z) k) =O[atImInfty]
        fun z ↦ Real.exp ((D + 1 + C) * z.im) := by
    have hj : (fun z ↦ ((j.factorial : ℂ)⁻¹) * (c z ^ j * (N ^ j) i k)) =O[atImInfty]
        fun z ↦ Real.exp z.im := by
      exact ((((hc.pow j).const_mul_left ((N ^ j) i k)).const_mul_left
        ((j.factorial : ℂ)⁻¹)).congr_left (fun z ↦ by ring)).trans (hpowexp j)
    have hJF := hj.mul (hFC k)
    have hEJF := hexp.mul hJF
    refine (hEJF.congr_left (fun z ↦ by ring)).congr_right fun z ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsum : (fun z ↦ ∑ k ∈ Finset.univ, ∑ j ∈ Finset.range ell,
      Complex.exp (c z * r) * (((j.factorial : ℂ)⁻¹) *
        (c z ^ j * (N ^ j) i k)) * F (periodStripRepresentative w z) k) =O[atImInfty]
      fun z ↦ Real.exp ((D + 1 + C) * z.im) :=
    IsBigO.fun_sum fun k _hk ↦ IsBigO.fun_sum fun j _hj ↦ hterms k j
  refine hsum.congr_left fun z ↦ ?_
  rw [← congrFun (logarithmicCuspGauge_periodStripRepresentative w A F hF z) i]
  rw [logarithmicCuspGauge_eq_finite_nilpotent w A N r ell F hA hN
    (periodStripRepresentative w z)]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, c]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _hj
  simp [Rat.smul_def]

/-- Exponential growth of every gauge coordinate gives a genuine meromorphic cusp function. -/
theorem meromorphicAt_cuspFunction_logarithmicCuspGauge
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (hw : 0 < w)
    (hper : ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ logarithmicCuspGauge w A F z i) z)
    (hgrowth : ∀ i, ∃ C : ℝ, (fun z ↦ logarithmicCuspGauge w A F z i) =O[atImInfty]
      fun z ↦ Real.exp (C * z.im)) (i : ι) :
    MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0 := by
  obtain ⟨C, hC⟩ := hgrowth i
  exact UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp hw (hper i) (hhol i) hC

/-- Actual exponential growth yields meromorphy together with one finite lower cutoff valid in
all coordinates. -/
theorem exists_logarithmicCuspLaurent_cutoff (w : ℝ) (A : Matrix ι ι ℂ)
    (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hper : ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ logarithmicCuspGauge w A F z i) z)
    (hgrowth : ∀ i, ∃ C : ℝ, (fun z ↦ logarithmicCuspGauge w A F z i) =O[atImInfty]
      fun z ↦ Real.exp (C * z.im)) :
    ∃ k : ℕ, (∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) ∧
      ∀ i n, n < -(k : ℤ) → (logarithmicCuspLaurent w A F i).coeff n = 0 := by
  classical
  have hmer := meromorphicAt_cuspFunction_logarithmicCuspGauge w A F hw hper hhol hgrowth
  choose k hk using fun i ↦ UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction w
    (fun z ↦ logarithmicCuspGauge w A F z i)
  let K := Finset.univ.sup k
  refine ⟨K, hmer, fun i n hn ↦ UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
    (k := K) ?_ hn⟩
  refine le_trans ?_ (hk i)
  exact WithTop.coe_le_coe.mpr (by
    have hki : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
    omega)

/-- On a sufficiently high half-plane, the native Laurent series sums pointwise to each gauge
coordinate. -/
theorem eventually_hasSum_logarithmicCuspLaurent (w : ℝ) (A : Matrix ι ι ℂ)
    (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hper : ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hmer : ∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) (i : ι) :
    ∀ᶠ z : ℍ in atImInfty, HasSum (fun n : ℤ ↦
      (logarithmicCuspLaurent w A F i).coeff n * Function.Periodic.qParam w z ^ n)
      (logarithmicCuspGauge w A F z i) := by
  exact UpperHalfPlane.hasSum_laurentQExpansion hw (hper i) (hmer i)

/-- After clearing the finite cusp pole, the shifted Laurent partial sums converge locally
uniformly on a disk to the pole-cleared gauge coordinate. -/
theorem exists_tendstoLocallyUniformlyOn_poleCleared_logarithmicCuspLaurent
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hmer : ∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) (i : ι) :
    ∃ (k : ℕ) (R : ENNReal), 0 < R ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n)
        (cuspFunction w fun z ↦ Function.Periodic.qParam w z ^ k *
          logarithmicCuspGauge w A F z i) atTop (Metric.eball 0 R) := by
  let g : ℍ → ℂ := fun z ↦ logarithmicCuspGauge w A F z i
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction w g
  have han : AnalyticAt ℂ (cuspFunction w fun z ↦
      Function.Periodic.qParam w z ^ k * g z) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul (hmer i) hk
  have hp := UpperHalfPlane.hasFPowerSeriesAt_cuspFunction han
  have hseries : (FormalMultilinearSeries.ofScalars ℂ fun m ↦
      (qExpansion w fun z ↦ Function.Periodic.qParam w z ^ k * g z).coeff m) =
      FormalMultilinearSeries.ofScalars ℂ (fun m ↦
        (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)) := by
    congr 1
    funext m
    exact (UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hw (hmer i) hk m).symm
  rw [hseries] at hp
  obtain ⟨R, hR⟩ := hp
  refine ⟨k, R, hR.r_pos, ?_⟩
  simpa [g] using hR.tendstoLocallyUniformlyOn

/-- The explicit finite scalar-plus-nilpotent factor recovers the original function from its
logarithmic gauge, at every point of the upper half-plane. -/
theorem exp_smul_sum_mulVec_logarithmicCuspGauge_eq
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0) (z : ℍ) :
    (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
      (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
        (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
      (logarithmicCuspGauge w A F z) = F z := by
  let c : ℂ := 2 * Real.pi * Complex.I * (z : ℂ) / w
  have hcomm : Commute (c • (r • (1 : Matrix ι ι ℂ))) (c • N) :=
    (((Commute.one_left N).smul_left r).smul_left c).smul_right c
  rw [← exp_mulVec_logarithmicCuspGauge w A F z, hA, smul_add,
    Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_eq_sum_of_pow_eq_zero c N ell hN,
    smul_smul, Matrix.exp_smul_one, smul_mul, one_mul]

private theorem tendstoLocallyUniformlyOn_const_complex
    {X J : Type*} [TopologicalSpace X] {l : Filter J} {s : Set X} (f : X → ℂ) :
    TendstoLocallyUniformlyOn (fun _ ↦ f) f l s := by
  intro u hu x _hx
  exact ⟨s, self_mem_nhdsWithin, Filter.Eventually.of_forall fun _ y _hy ↦
    refl_mem_uniformity hu⟩

private theorem tendstoLocallyUniformlyOn_finset_sum
    {X J K : Type*} [TopologicalSpace X] {l : Filter J} {s : Set X}
    (t : Finset K) (f : K → J → X → ℂ) (g : K → X → ℂ)
    (h : ∀ k ∈ t, TendstoLocallyUniformlyOn (f k) (g k) l s) :
    TendstoLocallyUniformlyOn
      (fun n x ↦ ∑ k ∈ t, f k n x) (fun x ↦ ∑ k ∈ t, g k x) l s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendstoLocallyUniformlyOn_const_complex (l := l) (s := s) (fun _ ↦ 0)
  | @insert a t ha ih =>
      have hadd := (h a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
      change TendstoLocallyUniformlyOn
        (fun n x ↦ f a n x + ∑ k ∈ t, f k n x)
        (fun x ↦ g a x + ∑ k ∈ t, g k x) l s at hadd
      simpa only [Finset.sum_insert ha] using hadd

private theorem tendstoLocallyUniformlyOn_logarithmicCuspCoordinate
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (k K : ℕ) (Y : ℝ)
    (R : ENNReal) (i : ι) (hw : 0 < w) (hk : k ≤ K)
    (hper : Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hlocal : TendstoLocallyUniformlyOn
      (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n)
      (cuspFunction w fun z ↦ Function.Periodic.qParam w z ^ k *
        logarithmicCuspGauge w A F z i) atTop (Metric.eball 0 R))
    (hY : ∀ z : ℍ, Y ≤ z.im → Function.Periodic.qParam w z ∈ Metric.eball 0 R) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℍ) ↦ Function.Periodic.qParam w z ^ (K - k) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n
            (Function.Periodic.qParam w z))
      (fun (z : ℍ) ↦ Function.Periodic.qParam w z ^ K * logarithmicCuspGauge w A F z i)
      atTop {z | Y ≤ z.im} := by
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam w z
  let S : Set ℍ := {z | Y ≤ z.im}
  have hqcont : Continuous q :=
    (Function.Periodic.continuous_qParam (h := w)).comp continuous_coe
  have hcomp := hlocal.comp q (fun z (hz : z ∈ S) ↦ hY z hz) hqcont.continuousOn
  have hpow := tendstoLocallyUniformlyOn_const_complex (l := (atTop : Filter ℕ)) (s := S)
    (fun z ↦ q z ^ (K - k))
  have hcompcont := hcomp.continuousOn (Filter.Eventually.of_forall fun n ↦ by
    have hp : Continuous fun x : ℂ ↦
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n x := by
      unfold FormalMultilinearSeries.partialSum
      fun_prop
    exact (hp.comp hqcont).continuousOn).frequently
  have hmul := hpow.mul₀ hcomp (hqcont.pow _).continuousOn hcompcont
  have hresult := hmul.congr_right fun z _hz ↦ by
    change q z ^ (K - k) *
      cuspFunction w (fun z ↦ Function.Periodic.qParam w z ^ k *
        logarithmicCuspGauge w A F z i) (q z) =
      q z ^ K * logarithmicCuspGauge w A F z i
    rw [eq_cuspFunction z hw.ne'
      (UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hper k)]
    change q z ^ (K - k) * (q z ^ k * logarithmicCuspGauge w A F z i) =
      q z ^ K * logarithmicCuspGauge w A F z i
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  refine hresult.congr fun n z _hz ↦ ?_
  rfl

private theorem sum_finiteNilpotentFactor_poleCleared
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell K : ℕ) (F : ℍ → ι → ℂ)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0) (z : ℍ) (i : ι) :
    (∑ a ∈ Finset.univ,
      (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))) i a *
        (Function.Periodic.qParam w z ^ K * logarithmicCuspGauge w A F z a)) =
      Function.Periodic.qParam w z ^ K * F z i := by
  rw [show (∑ a ∈ Finset.univ,
      (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))) i a *
        (Function.Periodic.qParam w z ^ K * logarithmicCuspGauge w A F z a)) =
      Function.Periodic.qParam w z ^ K *
        (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
          (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
            (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
          (logarithmicCuspGauge w A F z) i by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _ha
    ring]
  rw [congrFun (exp_smul_sum_mulVec_logarithmicCuspGauge_eq
    w A N r ell F hA hN z) i]

/-- On a sufficiently high half-plane, the pole-cleared gauge partial sums, after multiplication
by the full finite nilpotent reconstruction factor, converge locally uniformly to the
correspondingly pole-cleared original function. -/
theorem exists_tendstoLocallyUniformlyOn_poleCleared_mulVec_logarithmicCuspLaurent
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ)
    (hw : 0 < w) (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hper : ∀ a, Periodic ((fun z ↦ logarithmicCuspGauge w A F z a) ∘ ofComplex) w)
    (hmer : ∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) (i : ι) :
    ∃ (k : ι → ℕ) (K : ℕ) (Y : ℝ),
      TendstoLocallyUniformlyOn
        (fun n (z : ℍ) ↦
          (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
            (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
              (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
            (fun a ↦ Function.Periodic.qParam w z ^ (K - k a) *
              (FormalMultilinearSeries.ofScalars ℂ fun m ↦
                (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n
                  (Function.Periodic.qParam w z)) i)
        (fun (z : ℍ) ↦ Function.Periodic.qParam w z ^ K * F z i) atTop {z | Y ≤ z.im} := by
  classical
  choose k R hR hlocal using fun a ↦
    exists_tendstoLocallyUniformlyOn_poleCleared_logarithmicCuspLaurent w A F hw hmer a
  let K : ℕ := Finset.univ.sup k
  have hk (a : ι) : k a ≤ K := Finset.le_sup (Finset.mem_univ a)
  have hq (a : ι) : ∀ᶠ z : ℍ in atImInfty,
      Function.Periodic.qParam w z ∈ Metric.eball 0 (R a) :=
    (UpperHalfPlane.qParam_tendsto_atImInfty hw).eventually
      (Metric.eball_mem_nhds 0 (hR a))
  have hqall : ∀ᶠ z : ℍ in atImInfty, ∀ a,
      Function.Periodic.qParam w z ∈ Metric.eball 0 (R a) :=
    Filter.eventually_all.2 hq
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hqall
  refine ⟨k, K, Y, ?_⟩
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam w z
  let P : ℍ → Matrix ι ι ℂ := fun z ↦
    Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
      (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
        (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))
  let S : Set ℍ := {z | Y ≤ z.im}
  have hqcont : Continuous q :=
    (Function.Periodic.continuous_qParam (h := w)).comp continuous_coe
  have hPcont : Continuous P := by
    fun_prop
  have hcoord (a : ι) : TendstoLocallyUniformlyOn
      (fun n z ↦ q z ^ (K - k a) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n (q z))
      (fun z ↦ q z ^ K * logarithmicCuspGauge w A F z a) atTop S := by
    simpa only [q, S] using tendstoLocallyUniformlyOn_logarithmicCuspCoordinate
      w A F (k a) K Y (R a) a hw (hk a) (hper a) (hlocal a) (fun z hz ↦ hY z hz a)
  have hterm (a : ι) : TendstoLocallyUniformlyOn
      (fun n z ↦ P z i a * (q z ^ (K - k a) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n (q z)))
      (fun z ↦ P z i a * (q z ^ K * logarithmicCuspGauge w A F z a)) atTop S :=
    (tendstoLocallyUniformlyOn_const_complex (l := atTop) (s := S) (fun z ↦ P z i a)).mul₀
      (hcoord a) ((continuous_apply a).comp ((continuous_apply i).comp hPcont)).continuousOn
      ((hcoord a).continuousOn (Filter.Eventually.of_forall fun n ↦ by
        have hp : Continuous fun x : ℂ ↦
            (FormalMultilinearSeries.ofScalars ℂ fun m ↦
              (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n x := by
          unfold FormalMultilinearSeries.partialSum
          fun_prop
        exact ((hqcont.pow _).mul (hp.comp hqcont)).continuousOn).frequently)
  have hsum := tendstoLocallyUniformlyOn_finset_sum Finset.univ
    (fun a n z ↦ P z i a * (q z ^ (K - k a) *
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n (q z)))
    (fun a z ↦ P z i a * (q z ^ K * logarithmicCuspGauge w A F z a))
    (fun a _ha ↦ hterm a)
  refine (hsum.congr (fun n z _hz ↦ ?_)).congr_right fun z _hz ↦ ?_
  · simp only [P, q, Matrix.mulVec, dotProduct]
  · simpa only [P, q] using
      sum_finiteNilpotentFactor_poleCleared w A N r ell K F hA hN z i

/-- The vector of Laurent coefficients is uniquely determined by the gauge on every sufficiently
high half-plane. -/
theorem logarithmicCuspLaurent_eq_of_eventuallyEq (w : ℝ) (A : Matrix ι ι ℂ)
    (F H : ℍ → ι → ℂ) (hw : 0 < w)
    (hFH : logarithmicCuspGauge w A F =ᶠ[atImInfty] logarithmicCuspGauge w A H) :
    (fun i ↦ logarithmicCuspLaurent w A F i) =
      fun i ↦ logarithmicCuspLaurent w A H i := by
  funext i
  exact UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq hw
    (hFH.mono fun _ h ↦ congrFun h i)

/-- A supplied decomposition `A = r I + N` and nilpotence exponent give the finite logarithmic
polynomial multiplying the native coordinate Laurent expansions.  The equality holds on the same
sufficiently high half-plane on which all coordinate Laurent series converge. -/
theorem eventually_eq_exp_smul_sum_mulVec_tsum_logarithmicCuspLaurent
    (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hper : ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hmer : ∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) :
    ∀ᶠ z : ℍ in atImInfty, F z =
      (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
        (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
          Function.Periodic.qParam w z ^ n) := by
  have hs : ∀ᶠ z : ℍ in atImInfty, ∀ i, HasSum (fun n : ℤ ↦
      (logarithmicCuspLaurent w A F i).coeff n * Function.Periodic.qParam w z ^ n)
      (logarithmicCuspGauge w A F z i) :=
    Filter.eventually_all.2 fun i ↦
      eventually_hasSum_logarithmicCuspLaurent w A F hw hper hmer i
  filter_upwards [hs] with z hz
  have hgauge : (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
      Function.Periodic.qParam w z ^ n) = logarithmicCuspGauge w A F z := by
    funext i
    exact (hz i).tsum_eq
  rw [hgauge]
  exact (exp_smul_sum_mulVec_logarithmicCuspGauge_eq
    w A N r ell F hA hN z).symm

/-- Monodromy, holomorphy and actual exponential growth of the gauge produce both a common finite
lower cutoff and the finite nilpotent logarithmic reconstruction. -/
private theorem exists_cutoff_and_logarithmicCuspExpansion_of_gauge
    (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (hhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ logarithmicCuspGauge w A F z i) z)
    (hgrowth : ∀ i, ∃ C : ℝ, (fun z ↦ logarithmicCuspGauge w A F z i) =O[atImInfty]
      fun z ↦ Real.exp (C * z.im)) :
    ∃ k : ℕ,
      (∀ i, MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) ∧
      (∀ i n, n < -(k : ℤ) → (logarithmicCuspLaurent w A F i).coeff n = 0) ∧
      ∀ᶠ z : ℍ in atImInfty, F z =
        (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
          (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
            (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
          (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
            Function.Periodic.qParam w z ^ n) := by
  have hper := periodic_logarithmicCuspGauge w A F hF
  obtain ⟨k, hmer, hcut⟩ :=
    exists_logarithmicCuspLaurent_cutoff w A F hw hper hhol hgrowth
  exact ⟨k, hmer, hcut,
    eventually_eq_exp_smul_sum_mulVec_tsum_logarithmicCuspLaurent
      w A N r ell F hw hA hN hper hmer⟩

/-- Original-function endpoint: monodromy, coordinate holomorphy, and one uniform exponential
bound on canonical period-strip representatives imply the common Laurent cutoff, coordinate
meromorphy, and finite nilpotent reconstruction. Gauge holomorphy and growth used here are derived
separately by `eventually_mdifferentiableAt_logarithmicCuspGauge_of_mdifferentiableAt` and
`isBigO_logarithmicCuspGauge_of_isBigO_periodStripRepresentative`. -/
theorem exists_cutoff_and_eventually_eq_exp_smul_sum_mulVec_tsum_logarithmicCuspLaurent
    (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (hFhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ F z i) z)
    (hFgrowth : ∃ C : ℝ, ∀ i,
      (fun z ↦ F (periodStripRepresentative w z) i) =O[atImInfty]
        fun z ↦ Real.exp (C * z.im)) :
    ∃ k : ℕ,
      (∀ i, MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) ∧
      (∀ i n, n < -(k : ℤ) → (logarithmicCuspLaurent w A F i).coeff n = 0) ∧
      ∀ᶠ z : ℍ in atImInfty, F z =
        (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
          (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
            (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
          (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
            Function.Periodic.qParam w z ^ n) := by
  exact exists_cutoff_and_logarithmicCuspExpansion_of_gauge w A N r ell F hw hA hN hF
    (eventually_mdifferentiableAt_logarithmicCuspGauge_of_mdifferentiableAt
      w A N r ell F hA hN hFhol)
    (isBigO_logarithmicCuspGauge_of_isBigO_periodStripRepresentative
      w A N r ell F hw hA hN hF hFgrowth)

end TauCeti
