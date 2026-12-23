/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Fourier atoms

This file records the spatial Fourier atom used by the positive-definite and Bochner APIs.
It uses Mathlib's `2π` Fourier convention.

## Main declarations

* `TauCeti.fourierAtom`: the spatial atom `v ↦ exp (-2πi⟪v, q⟫)`.
* `TauCeti.posSemidef_fourierAtom`: the subtraction kernel attached to a
  Fourier atom is positive definite.
* `TauCeti.continuous_fourierAtom`: Fourier atoms are continuous in the spatial variable.
* `TauCeti.contDiff_fourierAtom`: Fourier atoms are smooth in the spatial variable.
* `TauCeti.contDiff_uncurry_fourierAtom`: Fourier atoms are jointly smooth in the frequency and
  the spatial variable.
* `TauCeti.norm_iteratedFDeriv_fourierAtom_le`: the `k`-th derivative of the Fourier atom at
  frequency `q` has norm at most `(2π ‖q‖) ^ k`.
* `Real.norm_iteratedFDeriv_fourierChar_inner_le`: the same bound `(2π ‖η‖) ^ k` for the plane
  wave `x ↦ 𝐞 ⟪x, η⟫ = TauCeti.fourierAtom (-η) x`.
* `TauCeti.norm_iteratedFDeriv_one_sub_fourierAtom_le`: for `‖q‖ ≤ 1`, the derivatives of
  `1 - fourierAtom q` at `v` are `O((1 + ‖v‖) ‖q‖)`.
* `TauCeti.contDiff_tsum_smul_fourierAtom`: a series of Fourier atoms with coefficients decaying
  faster than every power of the frequency is smooth.
* `TauCeti.continuous_and_isPositiveDefiniteSub_fourierAtom`: the Fourier atom
  `v ↦ fourierAtom v ξ` is continuous and positive definite.
* `TauCeti.norm_fourierAtom`: Fourier atoms have unit norm.
* `TauCeti.integrable_fourierAtom`: Fourier atoms are integrable against a finite measure.
* `TauCeti.fourierAtom_add_left` and `TauCeti.fourierAtom_add_right`: a Fourier atom is an
  additive character of each argument.
* `TauCeti.fourierAtom_nsmul_right`: natural multiples of the spatial argument give powers.
* `TauCeti.inner_eq_of_fourierAtom_eq`: atoms with phases in `(-1/2, 1/2)` agree only when
  the phases agree.
* `TauCeti.fourierAtom_zero_left` and `TauCeti.fourierAtom_zero_right`: a Fourier atom is `1`
  when either argument is `0`.
-/

public section

open Complex ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Fourier atom at frequency `q`, using Mathlib's `2π` Fourier convention. -/
public noncomputable def fourierAtom (q : V) (v : V) : ℂ :=
  (Real.fourierChar (-(inner ℝ v q)) : ℂ)

/-- The `Real.fourierChar` form of a Fourier atom. -/
theorem fourierAtom_eq_fourierChar (q : V) (v : V) :
    fourierAtom q v = (Real.fourierChar (-(inner ℝ v q)) : ℂ) :=
  by simp [fourierAtom]

/-- A Fourier atom at negative frequency is the positive-phase plane wave. -/
theorem fourierAtom_neg_eq_fourierChar (q v : V) :
    fourierAtom (-q) v = (Real.fourierChar (inner ℝ v q) : ℂ) := by
  rw [fourierAtom_eq_fourierChar, inner_neg_right, neg_neg]

/-- On the real line, the Fourier atom at a negated frequency `-τ` is the positive-phase
exponential `ξ ↦ exp (2πiξτ)`. -/
theorem fourierAtom_neg_real (τ ξ : ℝ) :
    fourierAtom (-τ) ξ = Complex.exp (2 * Real.pi * ξ * τ * I) := by
  rw [fourierAtom_neg_eq_fourierChar, Real.fourierChar_apply]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_ofNat]
  ring

/-- The raw exponential form of a Fourier atom. -/
@[simp]
theorem fourierAtom_apply (q : V) (v : V) :
    fourierAtom q v =
      Complex.exp (-2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ v q : ℝ) : ℂ)) := by
  rw [fourierAtom_eq_fourierChar, Real.fourierChar_apply]
  congr 1
  norm_num [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Fourier atoms are symmetric in their frequency and evaluation arguments over a real
inner product space. -/
theorem fourierAtom_comm (q v : V) : fourierAtom q v = fourierAtom v q := by
  simp only [fourierAtom_eq_fourierChar, real_inner_comm]

/-- A Fourier atom at the zero frequency is `1`.

Not a `@[simp]` lemma: `simp` already proves it through `fourierAtom_apply`, and the simpNF
linter reports the tagged form as a duplicate. -/
theorem fourierAtom_zero_left (v : V) : fourierAtom (0 : V) v = 1 := by
  simp [fourierAtom]

/-- A Fourier atom evaluated at the zero point is `1`. Not a `@[simp]` lemma, for the same
reason as `fourierAtom_zero_left`. -/
theorem fourierAtom_zero_right (q : V) : fourierAtom q (0 : V) = 1 := by
  simp [fourierAtom]

/-- A Fourier atom is an additive character of its first argument. -/
theorem fourierAtom_add_left (q r v : V) :
    fourierAtom (q + r) v = fourierAtom q v * fourierAtom r v := by
  simp only [fourierAtom, inner_add_right, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- A Fourier atom is an additive character of its second argument. -/
theorem fourierAtom_add_right (q v w : V) :
    fourierAtom q (v + w) = fourierAtom q v * fourierAtom q w := by
  simp only [fourierAtom, inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Natural multiples in the spatial argument give powers of a Fourier atom. -/
theorem fourierAtom_nsmul_right (q v : V) (k : ℕ) :
    fourierAtom q (k • v) = fourierAtom q v ^ k := by
  induction k with
  | zero => rw [zero_nsmul, fourierAtom_zero_right, pow_zero]
  | succ k hk => rw [succ_nsmul, fourierAtom_add_right, hk, pow_succ]

/-- Two Fourier atoms with phases in `(-1/2, 1/2)` agree only when the phases agree. -/
theorem inner_eq_of_fourierAtom_eq {q r v : V}
    (hq : |inner ℝ v q| < 1 / 2) (hr : |inner ℝ v r| < 1 / 2)
    (h : fourierAtom q v = fourierAtom r v) : inner ℝ v q = inner ℝ v r := by
  rw [fourierAtom_apply, fourierAtom_apply] at h
  have bounds (t : ℝ) (ht : |t| < 1 / 2) :
      -Real.pi < (-2 * (Real.pi : ℂ) * I * t).im ∧
        (-2 * (Real.pi : ℂ) * I * t).im ≤ Real.pi := by
    norm_num [mul_im, mul_re]
    constructor <;> nlinarith [mul_lt_mul_of_pos_left (abs_lt.mp ht).1 Real.pi_pos,
      mul_lt_mul_of_pos_left (abs_lt.mp ht).2 Real.pi_pos]
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (bounds _ hq).1 (bounds _ hq).2 (bounds _ hr).1 (bounds _ hr).2 h
  have hi : -2 * Real.pi * inner ℝ v q = -2 * Real.pi * inner ℝ v r := by
    simpa using congrArg Complex.im he
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hi

/-- Fourier atoms turn spatial subtraction into a rank-one positive-definite kernel. -/
theorem fourierAtom_sub (q v w : V) :
    fourierAtom q (v - w) =
      conj (Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ v q : ℝ) : ℂ))) *
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ w q : ℝ) : ℂ)) := by
  rw [fourierAtom_apply]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [inner_sub_left, Complex.ofReal_sub, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  ring_nf

/-- The spatial subtraction kernel supplied by a Fourier atom is positive definite. -/
theorem posSemidef_fourierAtom (q : V) :
    Matrix.PosSemidef fun v w : V => fourierAtom q (v - w) := by
  refine (congrArg Matrix.PosSemidef ?_).mp (Matrix.posSemidef_vecMulVec_star_self
    fun v : V => Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ v q : ℝ) : ℂ)))
  ext v w
  rw [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, ← fourierAtom_sub]

/-- Fourier atoms take values on the unit circle.

Not a `@[simp]` lemma: `simp` rewrites the atom through `fourierAtom_apply` first, and the
simpNF linter reports the tagged form as unusable for the same reason as
`fourierAtom_zero_left`. -/
theorem norm_fourierAtom (q v : V) : ‖fourierAtom q v‖ = 1 := by
  rw [fourierAtom_eq_fourierChar, Circle.norm_coe]

/-- Fourier atoms are continuous in the spatial variable. -/
theorem continuous_fourierAtom (q : V) : Continuous (fourierAtom q) := by
  convert
    (by fun_prop :
      Continuous fun v : V => ((Real.fourierChar (-(inner ℝ v q)) : Circle) : ℂ)) using 1
  ext v
  exact (fourierAtom_eq_fourierChar q v).symm

section ContDiff

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : WithTop ℕ∞}

/-- Fourier atoms are jointly smooth in the frequency and the spatial variable. -/
theorem contDiff_uncurry_fourierAtom : ContDiff ℝ n (Function.uncurry (fourierAtom (V := W))) := by
  simp_rw [Function.uncurry_def, fourierAtom_eq_fourierChar]
  exact (contDiff_inner.comp (contDiff_snd.prodMk contDiff_fst)).neg.fourierChar

/-- Fourier atoms are smooth in the spatial variable. -/
theorem contDiff_fourierAtom (q : W) : ContDiff ℝ n (fourierAtom q) :=
  contDiff_uncurry_fourierAtom.comp (contDiff_const.prodMk contDiff_id)

/-- The `k`-th derivative of the Fourier atom at frequency `q` has norm at most `(2π ‖q‖) ^ k`. -/
theorem norm_iteratedFDeriv_fourierAtom_le (q v : W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fourierAtom q) v‖ ≤ (2 * Real.pi * ‖q‖) ^ k := by
  -- The atom is `exp ∘ ℓ` for the real-linear phase `ℓ y = -2πi ⟪q, y⟫`.
  let ℓ : W →L[ℝ] ℂ := (-(2 * Real.pi * I)) • (ofRealCLM.comp (innerSL ℝ q))
  have hℓ (y : W) : ℓ y = -2 * ((Real.pi : ℝ) : ℂ) * I * ((inner ℝ y q : ℝ) : ℂ) := by
    simp [ℓ, real_inner_comm]
  have hatom : fourierAtom q = fun y ↦ Complex.exp (ℓ y) := by
    ext y
    rw [fourierAtom_apply, hℓ]
  have hnorm : ‖ℓ‖ ≤ 2 * Real.pi * ‖q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have h : ‖ℓ y‖ = 2 * Real.pi * |inner ℝ y q| := by
      rw [hℓ]
      simp [abs_of_pos Real.pi_pos]
    calc ‖ℓ y‖ ≤ 2 * Real.pi * (‖q‖ * ‖y‖) := by
          rw [h]
          gcongr
          exact abs_real_inner_le_norm y q |>.trans_eq (mul_comm _ _)
      _ = 2 * Real.pi * ‖q‖ * ‖y‖ := by ring
  have hv : ‖Complex.exp (ℓ v)‖ = 1 := by
    rw [← norm_fourierAtom q v, hatom]
  rw [hatom]
  refine (ℓ.norm_iteratedFDeriv_cexp_comp_le k v).trans ?_
  rw [hv, one_mul]
  gcongr

/-- **Derivatives of a plane wave.** The derivative of order `k` of the plane wave
`x ↦ 𝐞 ⟪x, η⟫ = exp(2πi ⟪x, η⟫)`, the Fourier atom of frequency `-η`, is bounded by `(2π ‖η‖) ^ k`
at every point. -/
theorem _root_.Real.norm_iteratedFDeriv_fourierChar_inner_le (η : W) (k : ℕ) (x : W) :
    ‖iteratedFDeriv ℝ k (fun x : W ↦ (Real.fourierChar (inner ℝ x η) : ℂ)) x‖ ≤
      (2 * Real.pi * ‖η‖) ^ k := by
  have h : (fun x : W ↦ (Real.fourierChar (inner ℝ x η) : ℂ)) = fourierAtom (-η) :=
    funext fun x ↦ (fourierAtom_neg_eq_fourierChar η x).symm
  rw [h, ← norm_neg η]
  exact norm_iteratedFDeriv_fourierAtom_le (-η) x k

/-- For a frequency `q` of norm at most `1`, the `k`-th derivative of `1 - fourierAtom q` at `v`
has norm at most `(2π) ^ (k + 1) (1 + ‖v‖) ‖q‖`: the atom is `1` at `q = 0`, uniformly on bounded
sets of `v` together with all its derivatives. -/
theorem norm_iteratedFDeriv_one_sub_fourierAtom_le {q : W} (hq : ‖q‖ ≤ 1) (v : W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun w ↦ 1 - fourierAtom q w) v‖ ≤
      (2 * Real.pi) ^ (k + 1) * (1 + ‖v‖) * ‖q‖ := by
  rcases k with _ | k
  · -- `‖1 - exp (-2πi ⟪v, q⟫)‖ ≤ 2π |⟪v, q⟫|`.
    rw [norm_iteratedFDeriv_zero, norm_sub_rev, fourierAtom_apply]
    have harg : -2 * ((Real.pi : ℝ) : ℂ) * I * ((inner ℝ v q : ℝ) : ℂ) =
        I * ((-(2 * Real.pi * inner ℝ v q) : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * |inner ℝ v q| ≤ 2 * Real.pi * (‖v‖ * ‖q‖) := by
          gcongr; exact abs_real_inner_le_norm v q
      _ ≤ 2 * Real.pi * ((1 + ‖v‖) * ‖q‖) := by
          gcongr
          linarith
      _ = (2 * Real.pi) ^ (0 + 1) * (1 + ‖v‖) * ‖q‖ := by ring
  · -- The derivatives of positive order are those of `-fourierAtom q`.
    have hderiv : iteratedFDeriv ℝ (k + 1) (fun w ↦ 1 - fourierAtom q w) v =
        -iteratedFDeriv ℝ (k + 1) (fourierAtom q) v := by
      rw [fun_iteratedFDeriv_sub_apply contDiffAt_const (contDiff_fourierAtom q).contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp
    have h2π : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [hderiv, norm_neg]
    calc ‖iteratedFDeriv ℝ (k + 1) (fourierAtom q) v‖ ≤ (2 * Real.pi * ‖q‖) ^ (k + 1) :=
          norm_iteratedFDeriv_fourierAtom_le q v _
      _ = (2 * Real.pi) ^ (k + 1) * ‖q‖ ^ (k + 1) := mul_pow _ _ _
      _ ≤ (2 * Real.pi) ^ (k + 1) * ‖q‖ := by
          gcongr
          exact pow_le_of_le_one (norm_nonneg _) hq (Nat.succ_ne_zero k)
      _ ≤ (2 * Real.pi) ^ (k + 1) * (2 * Real.pi * (1 + ‖v‖) * ‖q‖) := by
          have h : 1 ≤ 2 * Real.pi * (1 + ‖v‖) := by nlinarith [norm_nonneg v]
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg q) h
      _ = _ := by ring

open scoped ContDiff in
/-- A series `v ↦ ∑ i, b i • fourierAtom (q i) v` of Fourier atoms is smooth when its coefficients
decay faster than every power of the frequency: `∑ i, (1 + ‖q i‖) ^ k ‖b i‖ < ∞` for every `k`. -/
theorem contDiff_tsum_smul_fourierAtom {ι : Type*} {b : ι → ℂ} {q : ι → W}
    (hb : ∀ k : ℕ, Summable fun i ↦ (1 + ‖q i‖) ^ k * ‖b i‖) :
    ContDiff ℝ ∞ fun v ↦ ∑' i, b i • fourierAtom (q i) v := by
  refine contDiff_tsum (fun i ↦ (contDiff_fourierAtom (q i)).const_smul (b i))
    (v := fun k i ↦ (2 * Real.pi) ^ k * ((1 + ‖q i‖) ^ k * ‖b i‖))
    (fun k _ ↦ (hb k).mul_left _) fun k i v _ ↦ ?_
  rw [iteratedFDeriv_const_smul_apply' (contDiff_fourierAtom _).contDiffAt, norm_smul]
  calc ‖b i‖ * ‖iteratedFDeriv ℝ k (fourierAtom (q i)) v‖
      ≤ ‖b i‖ * (2 * Real.pi * ‖q i‖) ^ k := by
        gcongr
        exact norm_iteratedFDeriv_fourierAtom_le _ _ _
    _ ≤ ‖b i‖ * ((2 * Real.pi) ^ k * (1 + ‖q i‖) ^ k) := by
        rw [mul_pow]
        gcongr
        linarith
    _ = _ := by ring

end ContDiff

/-- The Fourier atom `v ↦ fourierAtom v ξ` is continuous and positive definite: by symmetry of
the real inner product it is the atom `fourierAtom ξ`, whose subtraction kernel is positive
definite. -/
theorem continuous_and_isPositiveDefiniteSub_fourierAtom (ξ : V) :
    Continuous (fun v => fourierAtom v ξ) ∧ IsPositiveDefiniteSub (fun v => fourierAtom v ξ) := by
  have h : (fun v => fourierAtom v ξ) = fourierAtom ξ :=
    funext fun v => fourierAtom_comm v ξ
  rw [h]
  exact ⟨continuous_fourierAtom ξ, .of_posSemidef (posSemidef_fourierAtom ξ)⟩

/-- A Fourier atom, having unit norm and being continuous, is integrable against a finite
measure. -/
theorem integrable_fourierAtom [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] (q : V) :
    MeasureTheory.Integrable (fourierAtom q) μ :=
  (MeasureTheory.integrable_const (1 : ℝ)).mono'
    (continuous_fourierAtom q).aestronglyMeasurable
    (.of_forall fun v => (norm_fourierAtom q v).le)

end TauCeti
