/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ExpSeries
import TauCeti.Analysis.SpecialFunctions.Mathieu.FourierSeries

/-!
# Ince's equation

This file proves the first facts about Ince's equation (DLMF 28.31.3)

`w'' + ξ sin 2z w' + (η - p ξ cos 2z) w = 0`

for entire functions `w : ℂ → ℂ` and complex parameters `ξ, η, p`.

The substitution `W = w e^{-ξ cos 2z / 4}` turns it into the Whittaker–Hill equation
`W'' + (η - ξ²/8 - (p + 1) ξ cos 2z + (ξ²/8) cos 4z) W = 0`.

An exponential series `w(z) = ∑_{n ∈ ℤ} c_n e^{i(ν+2n)z}` with `∑ ‖c_n‖ < ∞` solves the equation
exactly when `c` solves a three-term recurrence. In both cases the coefficients decay faster than
every geometric sequence, so that the series converges on all of `ℂ`: every bounded solution of the
recurrence decays in this way, and so do the Fourier coefficients of an entire function.

The four trigonometric series of DLMF 28.31.4–28.31.5, in `cos 2ℓz`, `cos (2ℓ + 1)z`,
`sin (2ℓ + 1)z` and `sin (2ℓ + 2)z`, are the cases `ν ∈ {0, 1}` with `c` symmetric or antisymmetric
under `n ↦ -ν - n`, and the recurrence becomes one of DLMF 28.31.6–28.31.9.

Ince's theorem on the coexistence of periodic solutions of Mathieu's equation is in
`TauCeti.Analysis.SpecialFunctions.Mathieu.Ince`.

## Main definitions

* `TauCeti.IsInceSolution ξ η p w`: `w` is an entire solution of Ince's equation.
* `TauCeti.IsInceRecurrence ξ η p ν c`: `c : ℤ → ℂ` solves the recurrence for the exponent `ν`.

## Main results

* `TauCeti.whittakerHill_of_ince`: the equivalence with the Whittaker–Hill equation.
* `TauCeti.IsInceSolution.add`, `TauCeti.IsInceSolution.smul`, `TauCeti.IsInceRecurrence.add`,
  `TauCeti.IsInceRecurrence.smul`, with zero, negatives and differences: the solutions of the
  equation, and of the recurrence, form a linear space.
* `TauCeti.IsInceRecurrence.superGeometricDecay`: bounded solutions of the recurrence decay faster
  than every geometric sequence.
* `TauCeti.isInceSolution_tsum_iff`: `∑ c_n e^{i(ν+2n)z}` solves Ince's equation if and only if `c`
  solves the recurrence.
* `TauCeti.isInceSolution_tsum_cos_even_iff`, `TauCeti.isInceSolution_tsum_cos_odd_iff`,
  `TauCeti.isInceSolution_tsum_sin_odd_iff`, `TauCeti.isInceSolution_tsum_sin_even_iff`: the four
  trigonometric series and their recurrences.

## References

* NIST *Digital Library of Mathematical Functions*, (28.31.1)–(28.31.9),
  <https://dlmf.nist.gov/28.31>.
* The statements on the trigonometric series and the proof through the two-sided exponential series
  follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
  `DLMF/Mathieu/Basic/InceEquation.lean` and `DLMF/Mathieu/Hill/InceSeries.lean`.
-/

public section

open Complex Finset

namespace TauCeti

variable {ξ η p ν : ℂ} {c : ℤ → ℂ} {w : ℂ → ℂ}

/-- `w` is an entire solution of Ince's equation
`w'' + ξ sin 2z w' + (η - p ξ cos 2z) w = 0` (DLMF 28.31.3). -/
def IsInceSolution (ξ η p : ℂ) (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z + ξ * Complex.sin (2 * z) * deriv w z +
    (η - p * ξ * Complex.cos (2 * z)) * w z = 0

/-- Unfolding `IsInceSolution`. -/
theorem isInceSolution_def : IsInceSolution ξ η p w ↔
    Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z + ξ * Complex.sin (2 * z) * deriv w z +
      (η - p * ξ * Complex.cos (2 * z)) * w z = 0 :=
  Iff.rfl

/-- An entire function satisfying Ince's equation is an Ince solution. -/
theorem IsInceSolution.mk (hw : Differentiable ℂ w)
    (heq : ∀ z, deriv (deriv w) z + ξ * Complex.sin (2 * z) * deriv w z +
      (η - p * ξ * Complex.cos (2 * z)) * w z = 0) : IsInceSolution ξ η p w :=
  ⟨hw, heq⟩

/-- An Ince solution is entire. -/
theorem IsInceSolution.differentiable (hw : IsInceSolution ξ η p w) : Differentiable ℂ w :=
  hw.1

/-- Ince's equation at a point. -/
theorem IsInceSolution.deriv_deriv_add (hw : IsInceSolution ξ η p w) (z : ℂ) :
    deriv (deriv w) z + ξ * Complex.sin (2 * z) * deriv w z +
      (η - p * ξ * Complex.cos (2 * z)) * w z = 0 :=
  hw.2 z

/-- The derivative of an Ince solution satisfies the first-order form of the equation. -/
theorem IsInceSolution.hasDerivAt_deriv (hw : IsInceSolution ξ η p w) (z : ℂ) :
    HasDerivAt (deriv w) (-(ξ * Complex.sin (2 * z) * deriv w z +
      (η - p * ξ * Complex.cos (2 * z)) * w z)) z := by
  convert (hw.differentiable.deriv z).hasDerivAt using 1
  linear_combination -hw.deriv_deriv_add z

/-- Sums of solutions of Ince's equation are solutions. -/
theorem IsInceSolution.add {u : ℂ → ℂ} (hu : IsInceSolution ξ η p u)
    (hw : IsInceSolution ξ η p w) : IsInceSolution ξ η p (u + w) := by
  refine .mk (hu.differentiable.add hw.differentiable) fun z => ?_
  have h : deriv (u + w) = deriv u + deriv w :=
    funext fun y => deriv_add (hu.differentiable y) (hw.differentiable y)
  rw [h, deriv_add (hu.differentiable.deriv z) (hw.differentiable.deriv z), Pi.add_apply,
    Pi.add_apply]
  linear_combination hu.deriv_deriv_add z + hw.deriv_deriv_add z

/-- A constant multiple of an Ince solution is a solution. -/
theorem IsInceSolution.smul (c : ℂ) (hw : IsInceSolution ξ η p w) :
    IsInceSolution ξ η p (c • w) := by
  refine .mk (hw.differentiable.const_smul c) fun z => ?_
  have h : deriv (c • w) = c • deriv w := funext fun y => deriv_const_smul c (hw.differentiable y)
  rw [h, deriv_const_smul c (hw.differentiable.deriv z)]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * hw.deriv_deriv_add z

/-- The zero function solves Ince's equation. -/
@[simp]
theorem isInceSolution_zero (ξ η p : ℂ) : IsInceSolution ξ η p 0 :=
  .mk (differentiable_const 0) fun z => by simp [Pi.zero_def]

/-- The negative of an Ince solution is a solution. -/
theorem IsInceSolution.neg (hw : IsInceSolution ξ η p w) : IsInceSolution ξ η p (-w) := by
  simpa using hw.smul (-1)

/-- Differences of solutions of Ince's equation are solutions. -/
theorem IsInceSolution.sub {u : ℂ → ℂ} (hu : IsInceSolution ξ η p u)
    (hw : IsInceSolution ξ η p w) : IsInceSolution ξ η p (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

/-! ### The Whittaker–Hill equation -/

/-- **Ince's equation and the Whittaker–Hill equation** (DLMF 28.31.2–28.31.3). For entire `w`,
`w` solves Ince's equation `w'' + ξ sin 2z w' + (η - p ξ cos 2z) w = 0` if and only if
`W = w e^{-ξ cos 2z / 4}` solves the Whittaker–Hill equation
`W'' + (η - ξ²/8 - (p + 1) ξ cos 2z + (ξ²/8) cos 4z) W = 0`. -/
theorem whittakerHill_of_ince (hw : Differentiable ℂ w) :
    (∀ z, deriv (deriv w) z + ξ * Complex.sin (2 * z) * deriv w z +
      (η - p * ξ * Complex.cos (2 * z)) * w z = 0) ↔
    ∀ z, deriv (deriv fun z => w z * cexp (-(ξ * Complex.cos (2 * z)) / 4)) z +
      (η - ξ ^ 2 / 8 - (p + 1) * ξ * Complex.cos (2 * z) + ξ ^ 2 / 8 * Complex.cos (4 * z)) *
        (w z * cexp (-(ξ * Complex.cos (2 * z)) / 4)) = 0 := by
  -- The product rule rewrites below match the exponential in the goal by unfolding E.
  let E : ℂ → ℂ := fun z => cexp (-(ξ * Complex.cos (2 * z)) / 4)
  have h2 (z : ℂ) : HasDerivAt (fun z : ℂ => 2 * z) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hE (z : ℂ) : HasDerivAt E (E z * (ξ * Complex.sin (2 * z) / 2)) z :=
    ((((h2 z).ccos).const_mul ξ).fun_neg.div_const 4).cexp.congr_deriv (by ring)
  have hg (z : ℂ) : HasDerivAt (fun z => ξ * Complex.sin (2 * z) / 2)
      (ξ * Complex.cos (2 * z)) z :=
    (((h2 z).csin).const_mul ξ).div_const 2 |>.congr_deriv (by ring)
  have hW : deriv (fun z => w z * E z) =
      fun z => (deriv w z + w z * (ξ * Complex.sin (2 * z) / 2)) * E z :=
    funext fun z => ((hw z).hasDerivAt.fun_mul (hE z)).deriv.trans (by ring)
  refine forall_congr' fun z => ?_
  have hW' := ((((hw.deriv z).hasDerivAt.fun_add
    ((hw z).hasDerivAt.fun_mul (hg z))).fun_mul (hE z))).deriv
  have hcos : Complex.cos (4 * z) = 1 - 2 * Complex.sin (2 * z) ^ 2 := by
    rw [show 4 * z = 2 * (2 * z) by ring, Complex.cos_two_mul, Complex.cos_sq']
    ring
  rw [hW, hW', hcos, ← mul_eq_zero_iff_right (exp_ne_zero (-(ξ * Complex.cos (2 * z)) / 4))]
  refine Eq.congr_left ?_
  simp only [E]
  ring

/-! ### The recurrence for exponential series -/

/-- `c : ℤ → ℂ` solves the three-term recurrence of the Fourier coefficients of a solution
`∑ c_n e^{i(ν+2n)z}` of Ince's equation:
`(η - (ν + 2n)²) c_n + (ξ/2) ((ν + 2n - 2 - p) c_{n-1} - (ν + 2n + 2 + p) c_{n+1}) = 0`. -/
def IsInceRecurrence (ξ η p ν : ℂ) (c : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, (η - (ν + 2 * n) ^ 2) * c n +
    ξ / 2 * ((ν + 2 * n - 2 - p) * c (n - 1) - (ν + 2 * n + 2 + p) * c (n + 1)) = 0

/-- Unfolding `IsInceRecurrence`. -/
theorem isInceRecurrence_def : IsInceRecurrence ξ η p ν c ↔
    ∀ n : ℤ, (η - (ν + 2 * n) ^ 2) * c n +
      ξ / 2 * ((ν + 2 * n - 2 - p) * c (n - 1) - (ν + 2 * n + 2 + p) * c (n + 1)) = 0 :=
  Iff.rfl

/-- The recurrence at an index. -/
theorem IsInceRecurrence.apply (h : IsInceRecurrence ξ η p ν c) (n : ℤ) :
    (η - (ν + 2 * n) ^ 2) * c n +
      ξ / 2 * ((ν + 2 * n - 2 - p) * c (n - 1) - (ν + 2 * n + 2 + p) * c (n + 1)) = 0 :=
  h n

/-- The zero sequence solves the recurrence. -/
@[simp]
theorem isInceRecurrence_zero (ξ η p ν : ℂ) : IsInceRecurrence ξ η p ν 0 :=
  fun n => by simp

/-- Sums of solutions of the recurrence are solutions. -/
theorem IsInceRecurrence.add {d : ℤ → ℂ} (hc : IsInceRecurrence ξ η p ν c)
    (hd : IsInceRecurrence ξ η p ν d) : IsInceRecurrence ξ η p ν (c + d) := fun n => by
  simp only [Pi.add_apply]
  linear_combination hc n + hd n

/-- A constant multiple of a solution of the recurrence is a solution. -/
theorem IsInceRecurrence.smul (r : ℂ) (hc : IsInceRecurrence ξ η p ν c) :
    IsInceRecurrence ξ η p ν (r • c) := fun n => by
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination r * hc n

/-- The negative of a solution of the recurrence is a solution. -/
theorem IsInceRecurrence.neg (hc : IsInceRecurrence ξ η p ν c) :
    IsInceRecurrence ξ η p ν (-c) := by
  simpa using hc.smul (-1)

/-- Differences of solutions of the recurrence are solutions. -/
theorem IsInceRecurrence.sub {d : ℤ → ℂ} (hc : IsInceRecurrence ξ η p ν c)
    (hd : IsInceRecurrence ξ η p ν d) : IsInceRecurrence ξ η p ν (c - d) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

private theorem norm_le_of_ince_step {n : ℤ} {x y z : ℂ} {r : ℝ} (hr : 0 < r)
    (hn : ⌈‖ν‖ + ‖η‖ + ‖ξ‖ * (3 + ‖p‖) / r⌉₊ + 1 ≤ n.natAbs)
    (h : (η - (ν + 2 * n) ^ 2) * y +
      ξ / 2 * ((ν + 2 * n - 2 - p) * x - (ν + 2 * n + 2 + p) * z) = 0) :
    ‖y‖ ≤ r * (‖x‖ + ‖z‖) := by
  set m := ‖ν + 2 * n‖
  set K := ‖ξ‖ * (3 + ‖p‖) / r
  have hK : r * K = ‖ξ‖ * (3 + ‖p‖) := by simp only [K]; field_simp
  have hK0 : 0 ≤ K := by positivity
  have hη := norm_nonneg η
  have hm : ‖η‖ + K + 1 ≤ m := by
    have h1 : ‖ν‖ + ‖η‖ + K + 1 ≤ n.natAbs := by
      refine le_trans ?_ (Nat.cast_le.2 hn)
      rw [Nat.cast_add_one]
      gcongr
      exact Nat.le_ceil _
    have hfreq := norm_mul_natAbs_le_norm_add ν 2 n
    rw [Complex.norm_two] at hfreq
    linarith only [h1, hfreq, Nat.cast_nonneg (α := ℝ) n.natAbs]
  have hm2 : m ^ 2 - ‖η‖ ≤ ‖η - (ν + 2 * n) ^ 2‖ := by
    rw [norm_sub_rev, ← norm_pow]
    exact norm_sub_norm_le _ _
  have hp := norm_nonneg p
  have hξ := norm_nonneg ξ
  have hpos : 0 < ‖η - (ν + 2 * n) ^ 2‖ := by nlinarith
  have hcoef : ‖ξ‖ * (m + 2 + ‖p‖) ≤ r * ‖η - (ν + 2 * n) ^ 2‖ := by
    calc ‖ξ‖ * (m + 2 + ‖p‖) ≤ ‖ξ‖ * ((3 + ‖p‖) * m) := by gcongr; nlinarith
      _ = r * (K * m) := by rw [← mul_assoc, ← hK]; ring
      _ ≤ r * ‖η - (ν + 2 * n) ^ 2‖ := by gcongr; nlinarith
  have h1 : ‖ν + 2 * n - 2 - p‖ ≤ m + 2 + ‖p‖ :=
    (norm_sub_le _ _).trans (by gcongr; simpa using norm_sub_le (ν + 2 * n) 2)
  have h2 : ‖ν + 2 * n + 2 + p‖ ≤ m + 2 + ‖p‖ :=
    (norm_add_le _ _).trans (by gcongr; simpa using norm_add_le (ν + 2 * n) 2)
  refine le_of_mul_le_mul_left ?_ hpos
  calc ‖η - (ν + 2 * n) ^ 2‖ * ‖y‖
      = ‖ξ / 2 * ((ν + 2 * n - 2 - p) * x - (ν + 2 * n + 2 + p) * z)‖ := by
        rw [← norm_mul, eq_neg_of_add_eq_zero_left h, norm_neg]
    _ ≤ ‖ξ‖ * ((m + 2 + ‖p‖) * ‖x‖ + (m + 2 + ‖p‖) * ‖z‖) := by
        rw [norm_mul, norm_div, Complex.norm_two]
        refine mul_le_mul (by linarith) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hξ
        rw [norm_mul, norm_mul]
        gcongr
    _ = ‖ξ‖ * (m + 2 + ‖p‖) * (‖x‖ + ‖z‖) := by ring
    _ ≤ r * ‖η - (ν + 2 * n) ^ 2‖ * (‖x‖ + ‖z‖) := by gcongr
    _ = ‖η - (ν + 2 * n) ^ 2‖ * (r * (‖x‖ + ‖z‖)) := by ring

/-- **Decay of bounded solutions of the recurrence.** A bounded solution of the recurrence of
Ince's equation decays faster than every geometric sequence. -/
theorem IsInceRecurrence.superGeometricDecay (h : IsInceRecurrence ξ η p ν c) {M : ℝ}
    (hM : ∀ n, ‖c n‖ ≤ M) : SuperGeometricDecay c := by
  refine .of_norm_le_mul_norm_add_norm hM fun r hr =>
    ⟨⌈‖ν‖ + ‖η‖ + ‖ξ‖ * (3 + ‖p‖) / r⌉₊ + 1, fun n hn => ?_⟩
  exact norm_le_of_ince_step (ν := ν) (η := η) (ξ := ξ) (p := p) hr hn (h n)

/-- Termwise substitution of `w = ∑ c_n e^{i(ν+2n)z}` into the left side of Ince's equation: the
coefficient of `e^{i(ν+2n)z}` is the left side of the recurrence. -/
private theorem hasSum_inceOperator (hc : SuperGeometricDecay c) (ξ η p ν z : ℂ) :
    HasSum (fun n : ℤ => ((η - (ν + 2 * n) ^ 2) * c n +
        ξ / 2 * ((ν + 2 * n - 2 - p) * c (n - 1) - (ν + 2 * n + 2 + p) * c (n + 1))) *
          cexp (I * (ν + 2 * n) * z))
      (deriv (deriv fun z => ∑' n, c n * cexp (I * (ν + 2 * n) * z)) z +
        ξ * Complex.sin (2 * z) * deriv (fun z => ∑' n, c n * cexp (I * (ν + 2 * n) * z)) z +
        (η - p * ξ * Complex.cos (2 * z)) * ∑' n, c n * cexp (I * (ν + 2 * n) * z)) := by
  have hfreq (n : ℤ) : I * (ν + 2 * n) = I * ν + n * (2 * I) := by ring
  simp only [hfreq]
  have hc' := hc.mul_add_mul (I * ν) (2 * I)
  rw [hc.deriv_tsum_mul_cexp, hc'.deriv_tsum_mul_cexp]
  have h0 := (hc.summable_norm_mul_cexp (I * ν) (2 * I) z).of_norm.hasSum
  have h1 := (hc'.summable_norm_mul_cexp (I * ν) (2 * I) z).of_norm.hasSum
  have h2 := ((hc'.mul_add_mul (I * ν) (2 * I)).summable_norm_mul_cexp
    (I * ν) (2 * I) z).of_norm.hasSum
  have hsin := Complex.two_sin (2 * z)
  have hcos := Complex.two_cos (2 * z)
  have hE : 2 * I * z = 2 * z * I := by ring
  have key := (h2.add (h0.mul_left η)).add
    ((((hasSum_sub_one_mul_cexp h1).sub (hasSum_add_one_mul_cexp h1)).mul_left (-(ξ * I / 2))).sub
      (((hasSum_sub_one_mul_cexp h0).add (hasSum_add_one_mul_cexp h0)).mul_left (p * ξ / 2)))
  rw [hE, ← neg_mul] at key
  convert key using 1
  · funext n
    push_cast
    linear_combination (-(cexp ((I * ν + n * (2 * I)) * z)) * ((ν + 2 * n) ^ 2 * c n -
      ξ / 2 * ((ν + 2 * n - 2) * c (n - 1) - (ν + 2 * n + 2) * c (n + 1)))) * I_sq
  · linear_combination (ξ / 2 * (∑' n, c n * (I * ν + n * (2 * I)) *
      cexp ((I * ν + n * (2 * I)) * z))) * hsin -
      (p * ξ / 2 * ∑' n, c n * cexp ((I * ν + n * (2 * I)) * z)) * hcos

/-- **Solutions of Ince's equation and the recurrence.** If `∑ ‖c_n‖ < ∞`, then
`∑ c_n e^{i(ν+2n)z}` is an entire solution of Ince's equation if and only if `c` solves the
recurrence. In both cases the `c_n` decay faster than every geometric sequence, so the series
converges on all of `ℂ`: see `superGeometricDecay_of_forall_ofReal_eq_tsum_I_mul` for a solution
of the equation and `IsInceRecurrence.superGeometricDecay` for a solution of the recurrence. -/
theorem isInceSolution_tsum_iff (hs : Summable fun n => ‖c n‖) :
    IsInceSolution ξ η p (fun z => ∑' n, c n * cexp (I * (ν + 2 * n) * z)) ↔
      IsInceRecurrence ξ η p ν c := by
  by_cases hc : SuperGeometricDecay c
  swap
  · exact iff_of_false
      (fun h => hc (superGeometricDecay_of_forall_ofReal_eq_tsum_I_mul hs h.differentiable
        fun _ => rfl))
      fun h => hc (h.superGeometricDecay (fun i => hs.le_tsum i fun _ _ => norm_nonneg _))
  have hfreq (n : ℤ) : I * (ν + 2 * n) = I * ν + n * (2 * I) := by ring
  have hdiff : Differentiable ℂ fun z => ∑' n, c n * cexp (I * (ν + 2 * n) * z) := by
    simpa only [hfreq] using hc.differentiable_tsum_mul_cexp (I * ν) (2 * I)
  have hsum := hasSum_inceOperator hc ξ η p ν
  refine ⟨fun h m => ?_, fun h => .mk hdiff fun z => ?_⟩
  · set R : ℤ → ℂ := fun n => (η - (ν + 2 * n) ^ 2) * c n +
      ξ / 2 * ((ν + 2 * n - 2 - p) * c (n - 1) - (ν + 2 * n + 2 + p) * c (n + 1))
    have hR : Summable fun n => ‖R n‖ := by
      simpa only [mul_zero, Complex.exp_zero, mul_one] using (hsum 0).summable.norm
    refine (fourierCoeffOn_tsum_mul_cexp_I_mul hR ν m).symm.trans ?_
    simp only [R, (hsum _).tsum_eq, h.deriv_deriv_add, mul_zero]
    simp [AddCircle.fourierCoeffOn_eq_integral]
  · refine (hsum z).unique ?_
    simpa only [h _, zero_mul] using hasSum_zero

/-! ### The four trigonometric forms -/

section Trigonometric

variable {m : ℤ} {ε : ℂ} {a A B : ℕ → ℂ}

/-- For `m ∈ {0, 1}`, the extension of `a : ℕ → ℂ` to `ℤ` with `c_{-m-n} = ε c_n`: the exponential
coefficients of the series `∑ a_ℓ (e^{i(m+2ℓ)z} + ε e^{-i(m+2ℓ)z})`. -/
private def reflectExt (m : ℤ) (ε : ℂ) (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then a n.toNat else ε * a (-m - n).toNat

/-- The extension agrees with `a` on the natural numbers. -/
private theorem reflectExt_natCast (m : ℤ) (ε : ℂ) (a : ℕ → ℂ) (ℓ : ℕ) :
    reflectExt m ε a ℓ = a ℓ := by
  simp [reflectExt]

/-- The value at `ℓ + 1`. -/
private theorem reflectExt_natCast_add_one (m : ℤ) (ε : ℂ) (a : ℕ → ℂ) (ℓ : ℕ) :
    reflectExt m ε a (ℓ + 1) = a (ℓ + 1) :=
  mod_cast reflectExt_natCast m ε a (ℓ + 1)

/-- The value at `(ℓ + 1) - 1`. -/
private theorem reflectExt_natCast_add_one_sub_one (m : ℤ) (ε : ℂ) (a : ℕ → ℂ) (ℓ : ℕ) :
    reflectExt m ε a ((ℓ + 1 : ℕ) - 1) = a ℓ := by
  rw [Nat.cast_add_one, add_sub_cancel_right, reflectExt_natCast]

/-- For `m ≤ 1`, the values of the extension at negative integers: `c_n = ε c_{-m-n}`. -/
private theorem reflectExt_of_neg (hm1 : m ≤ 1) {n : ℤ} (hn : n < 0) :
    reflectExt m ε a n = ε * reflectExt m ε a (-m - n) := by
  have h : 0 ≤ -m - n := by omega
  simp only [reflectExt, hn.not_ge, h, ite_true, ite_false]

/-- For `m ≤ 1`, the symmetry `c_n = ε c_{-m-n}` holds at all `n ≤ 0` if it holds at `n = 0`. -/
private theorem reflectExt_of_nonpos (hm1 : m ≤ 1)
    (h0 : reflectExt m ε a 0 = ε * reflectExt m ε a (-m)) {n : ℤ} (hn : n ≤ 0) :
    reflectExt m ε a n = ε * reflectExt m ε a (-m - n) := by
  rcases hn.lt_or_eq with hn | rfl
  · exact reflectExt_of_neg hm1 hn
  · rwa [sub_zero]

/-- The extension of a rapidly decaying sequence decays super-geometrically. -/
private theorem superGeometricDecay_reflectExt
    (ha : SuperGeometricDecay (fun n => a n.natAbs)) :
    SuperGeometricDecay (reflectExt m ε a) := by
  refine superGeometricDecay_def.2 fun r hr => ?_
  obtain ⟨C, hC⟩ := superGeometricDecay_natAbs_iff.mp ha r hr
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  set s := r + r⁻¹
  have hrs : r ≤ s := le_add_of_nonneg_right (inv_nonneg.2 hr.le)
  have hrs' : r⁻¹ ≤ s := le_add_of_nonneg_left hr.le
  have hs1 : 1 ≤ s := by
    rcases le_total 1 r with h | h
    · exact h.trans hrs
    · exact (one_le_inv₀ hr).2 h |>.trans hrs'
  -- Shifting the exponent by at most `|m|` costs at most the factor `s ^ |m|`.
  have hshift (k j : ℕ) (hkj : k ≤ j + m.natAbs) (hjk : j ≤ k + m.natAbs) :
      r ^ k ≤ s ^ m.natAbs * r ^ j := by
    rcases le_total j k with h | h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_comm]
      gcongr
      exact (pow_le_pow_left₀ hr.le hrs i).trans (pow_le_pow_right₀ hs1 (by omega))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      have hi : r⁻¹ ^ i * r ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
      calc r ^ k = r ^ k * (r⁻¹ ^ i * r ^ i) := by rw [hi, mul_one]
        _ ≤ s ^ m.natAbs * r ^ (k + i) := by
          rw [pow_add, ← mul_assoc, mul_comm (r ^ k), mul_assoc]
          gcongr
          exact (pow_le_pow_left₀ (by positivity) hrs' i).trans
            (pow_le_pow_right₀ hs1 (by omega))
  refine ⟨C * (1 + ‖ε‖ * s ^ m.natAbs), fun n => ?_⟩
  have hCr : 0 ≤ C * r ^ n.natAbs := by positivity
  unfold reflectExt
  split_ifs with hn
  · refine (hC _).trans ?_
    rw [show n.toNat = n.natAbs by omega]
    nlinarith [mul_nonneg hCr (mul_nonneg (norm_nonneg ε) (pow_nonneg (zero_le_one.trans hs1)
      m.natAbs))]
  · rw [norm_mul]
    calc ‖ε‖ * ‖a (-m - n).toNat‖ ≤ ‖ε‖ * (C * (s ^ m.natAbs * r ^ n.natAbs)) := by
          gcongr
          exact (hC _).trans (by gcongr; exact hshift _ _ (by omega) (by omega))
      _ ≤ C * (1 + ‖ε‖ * s ^ m.natAbs) * r ^ n.natAbs := by nlinarith

/-- If `m ≤ 1` and `c_n = ε c_{-m-n}` for `n ≤ 0`, then the recurrence at the natural numbers
implies the recurrence at all integers. -/
private theorem isInceRecurrence_iff_natCast (hm1 : m ≤ 1)
    (hc : ∀ n ≤ 0, c n = ε * c (-m - n)) :
    IsInceRecurrence ξ η p m c ↔ ∀ ℓ : ℕ, (η - (m + 2 * ℓ) ^ 2) * c ℓ +
      ξ / 2 * ((m + 2 * ℓ - 2 - p) * c (ℓ - 1) - (m + 2 * ℓ + 2 + p) * c (ℓ + 1)) = 0 := by
  refine ⟨fun h ℓ => mod_cast h ℓ, fun h n => ?_⟩
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    exact mod_cast h n
  · obtain ⟨ℓ, hℓ⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - n by omega)
    have h0 := h ℓ
    have hn' : (n : ℂ) = -m - ℓ := by
      have : n = -m - ℓ := by omega
      exact_mod_cast this
    rw [hc n (by omega), hc (n - 1) (by omega), hc (n + 1) (by omega), hℓ,
      show -m - (n - 1) = ℓ + 1 by omega, show -m - (n + 1) = ℓ - 1 by omega, hn']
    linear_combination ε * h0

/-- A bounded one-sided sequence decays super-geometrically if the Ince recurrence
holds from some index onward. The initial equations play no role in this estimate. -/
theorem superGeometricDecay_of_ince_recurrence {M : ℝ} {N : ℕ} (hM : ∀ ℓ, ‖a ℓ‖ ≤ M)
    (h : ∀ ℓ : ℕ, N ≤ ℓ → (η - (ν + 2 * (ℓ + 1)) ^ 2) * a (ℓ + 1) +
      ξ / 2 * ((ν + 2 * ℓ - p) * a ℓ - (ν + 2 * (ℓ + 2) + p) * a (ℓ + 2)) = 0) :
    SuperGeometricDecay (fun n => a n.natAbs) := by
  refine .of_norm_succ_le_mul_norm_add_norm hM fun r hr => ?_
  refine ⟨max N ⌈‖ν‖ + ‖η‖ + ‖ξ‖ * (3 + ‖p‖) / r⌉₊, fun ℓ hℓ => ?_⟩
  apply norm_le_of_ince_step (ν := ν) (η := η) (ξ := ξ) (p := p) (n := ↑(ℓ + 1 : ℕ)) hr
  · rw [Int.natAbs_natCast]
    exact Nat.succ_le_succ (max_le_iff.mp hℓ).2
  · push_cast
    linear_combination h ℓ (max_le_iff.mp hℓ).1

/-- Decay of bounded coefficients satisfying the tail recurrence of DLMF 28.31.6. -/
theorem superGeometricDecay_of_ince_cos_even {M : ℝ} (hM : ∀ ℓ, ‖a ℓ‖ ≤ M)
    (h : ∀ ℓ : ℕ, (p / 2 - ℓ - 1) * ξ * a (ℓ + 1) + (4 * (ℓ + 2) ^ 2 - η) * a (ℓ + 2) +
        (p / 2 + ℓ + 3) * ξ * a (ℓ + 3) = 0) :
    SuperGeometricDecay (fun n => a n.natAbs) := by
  refine superGeometricDecay_of_ince_recurrence (ν := 0) (η := η) (ξ := ξ) (p := p)
    (N := 1) hM ?_
  rintro (_ | ℓ) hℓ
  · exact absurd hℓ (by omega)
  push_cast
  linear_combination -h ℓ

/-- Decay of bounded coefficients satisfying the tail recurrence of DLMF 28.31.7 and 28.31.8. -/
theorem superGeometricDecay_of_ince_odd {M : ℝ} (hM : ∀ ℓ, ‖a ℓ‖ ≤ M)
    (h : ∀ ℓ : ℕ, (p / 2 - ℓ - 1 / 2) * ξ * a ℓ + ((2 * ℓ + 3) ^ 2 - η) * a (ℓ + 1) +
        (p / 2 + ℓ + 5 / 2) * ξ * a (ℓ + 2) = 0) :
    SuperGeometricDecay (fun n => a n.natAbs) := by
  refine superGeometricDecay_of_ince_recurrence (ν := 1) (η := η) (ξ := ξ) (p := p)
    (N := 0) hM ?_
  intro ℓ _
  linear_combination -h ℓ

/-- Decay of bounded coefficients satisfying the tail recurrence of DLMF 28.31.9. -/
theorem superGeometricDecay_of_ince_sin_even {M : ℝ} (hM : ∀ ℓ, ‖a ℓ‖ ≤ M)
    (h : ∀ ℓ : ℕ, (p / 2 - ℓ - 1) * ξ * a ℓ + (4 * (ℓ + 2) ^ 2 - η) * a (ℓ + 1) +
        (p / 2 + ℓ + 3) * ξ * a (ℓ + 2) = 0) :
    SuperGeometricDecay (fun n => a n.natAbs) := by
  refine superGeometricDecay_of_ince_recurrence (ν := 2) (η := η) (ξ := ξ) (p := p)
    (N := 0) hM ?_
  intro ℓ _
  linear_combination -h ℓ

/-- The exponential series of the extension of a rapidly decaying sequence converges. -/
private theorem summable_reflectExt_mul_cexp (ha : SuperGeometricDecay (fun n => a n.natAbs))
    (z : ℂ) : Summable fun n : ℤ => reflectExt m ε a n * cexp (I * ((m : ℂ) + 2 * n) * z) := by
  refine ((superGeometricDecay_reflectExt (m := m) (ε := ε) ha).summable_norm_mul_cexp
    (I * m) (2 * I) z).of_norm.congr fun n => ?_
  ring_nf

/-- The extension of an absolutely summable sequence is absolutely summable. -/
private theorem summable_norm_reflectExt (hs : Summable fun ℓ => ‖a ℓ‖) :
    Summable fun n => ‖reflectExt m ε a n‖ := by
  refine .of_nat_of_neg_add_one (by simpa only [reflectExt_natCast] using hs) ?_
  refine (summable_nat_add_iff m.natAbs).1 ?_
  have hinj : Function.Injective fun ℓ : ℕ => (-m + (ℓ + m.natAbs + 1)).toNat := fun i j hij => by
    simp only at hij
    omega
  refine ((hs.comp_injective hinj).mul_left ‖ε‖).congr fun ℓ => ?_
  rw [Function.comp_apply, reflectExt, ite_eq_right (by omega), norm_mul, sub_neg_eq_add,
    Nat.cast_add]

/-- If `f` is entire and on the real line it is the exponential series of the extension of `a`, then
`a` decays super-geometrically. -/
private theorem superGeometricDecay_of_eq_tsum_reflectExt (hs : Summable fun ℓ => ‖a ℓ‖)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ x : ℝ, (Summable fun n : ℤ => reflectExt m ε a n * cexp (I * ((m : ℂ) + 2 * n) * x)) →
      f x = ∑' n, reflectExt m ε a n * cexp (I * ((m : ℂ) + 2 * n) * x)) :
    SuperGeometricDecay (fun n => a n.natAbs) := by
  have hs' := summable_norm_reflectExt (m := m) (ε := ε) hs
  have hdecay := superGeometricDecay_of_forall_ofReal_eq_tsum_I_mul hs' hf fun x => h x <|
    .of_norm <| hs'.congr fun n => by
      rw [norm_mul, show I * ((m : ℂ) + 2 * n) * x = ((m + 2 * n) * x : ℝ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
  refine superGeometricDecay_natAbs_iff.2 fun r hr => ?_
  obtain ⟨C, hC⟩ := superGeometricDecay_def.1 hdecay r hr
  exact ⟨C, fun ℓ => by simpa only [reflectExt_natCast, Int.natAbs_natCast] using hC ℓ⟩

/-- The exponential series of `reflectExt 1 ε a`, with its terms paired. -/
private theorem hasSum_reflectExt_one {z : ℂ}
    (h : Summable fun n : ℤ => reflectExt 1 ε a n * cexp (I * (((1 : ℤ) : ℂ) + 2 * n) * z)) :
    HasSum (fun ℓ : ℕ => a ℓ *
        (cexp ((2 * ℓ + 1) * z * I) + ε * cexp (-((2 * ℓ + 1) * z) * I)))
      (∑' n, reflectExt 1 ε a n * cexp (I * (((1 : ℤ) : ℂ) + 2 * n) * z)) := by
  have hneg (ℓ : ℕ) : reflectExt 1 ε a (-(ℓ + 1)) = ε * a ℓ := by
    rw [reflectExt_of_neg le_rfl (by omega), show (-1 : ℤ) - -(ℓ + 1) = ℓ by ring,
      reflectExt_natCast]
  convert h.hasSum.nat_add_neg_add_one using 2 with ℓ
  rw [hneg, Int.cast_natCast, reflectExt_natCast]
  push_cast
  ring_nf

/-- The common form of the two series with odd frequencies. -/
private theorem isInceSolution_tsum_odd_iff (hε : ε * ε = 1) (hs : Summable fun ℓ => ‖a ℓ‖) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, a ℓ *
        (cexp ((2 * ℓ + 1) * z * I) + ε * cexp (-((2 * ℓ + 1) * z) * I))) ↔
      ((1 - η + ε * (p / 2 + 1 / 2) * ξ) * a 0 + (p / 2 + 3 / 2) * ξ * a 1 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ - 1 / 2) * ξ * a ℓ + ((2 * ℓ + 3) ^ 2 - η) * a (ℓ + 1) +
        (p / 2 + ℓ + 5 / 2) * ξ * a (ℓ + 2) = 0 := by
  by_cases ha : SuperGeometricDecay (fun n => a n.natAbs)
  swap
  · exact iff_of_false (fun h => ha (superGeometricDecay_of_eq_tsum_reflectExt (m := 1) hs
      h.differentiable fun x hx => (hasSum_reflectExt_one hx).tsum_eq))
      fun h => ha (superGeometricDecay_of_ince_odd
        (fun i => hs.le_tsum i fun _ _ => norm_nonneg _) h.2)
  have hsymm : ∀ n ≤ 0, reflectExt 1 ε a n = ε * reflectExt 1 ε a (-1 - n) :=
    fun n ↦ reflectExt_of_nonpos le_rfl (by
      rw [reflectExt_of_neg (n := -1) le_rfl (by norm_num), show (-1 : ℤ) - -1 = 0 by norm_num,
        ← mul_assoc, hε, one_mul])
  have hneg (ℓ : ℕ) : reflectExt 1 ε a (-(ℓ + 1)) = ε * a ℓ := by
    rw [reflectExt_of_neg le_rfl (by omega), show (-1 : ℤ) - -(ℓ + 1) = ℓ by ring,
      reflectExt_natCast]
  have hfun : (fun z => ∑' ℓ : ℕ, a ℓ *
      (cexp ((2 * ℓ + 1) * z * I) + ε * cexp (-((2 * ℓ + 1) * z) * I))) =
      fun z => ∑' n, reflectExt 1 ε a n * cexp (I * (((1 : ℤ) : ℂ) + 2 * n) * z) :=
    funext fun z => (hasSum_reflectExt_one (summable_reflectExt_mul_cexp ha z)).tsum_eq
  rw [hfun, isInceSolution_tsum_iff (summable_norm_reflectExt hs),
    isInceRecurrence_iff_natCast le_rfl hsymm]
  rw [← Nat.and_forall_add_one]
  refine and_congr ?_ (forall_congr' fun ℓ => ?_)
  · rw [show ((0 : ℕ) : ℤ) - 1 = -((0 : ℕ) + 1) by simp, hneg, reflectExt_natCast_add_one,
      reflectExt_natCast, ← neg_eq_zero]
    refine Eq.congr_left ?_
    push_cast
    ring
  · rw [reflectExt_natCast_add_one, reflectExt_natCast, reflectExt_natCast_add_one_sub_one,
      ← neg_eq_zero]
    refine Eq.congr_left ?_
    push_cast
    ring

/-- The exponential series of `reflectExt 0 ε a`, with its terms paired. -/
private theorem hasSum_reflectExt_zero {z : ℂ}
    (hz : Summable fun n : ℤ => reflectExt 0 ε a n * cexp (I * (((0 : ℤ) : ℂ) + 2 * n) * z)) :
    HasSum (fun ℓ : ℕ => a (ℓ + 1) *
        (cexp ((2 * ℓ + 2) * z * I) + ε * cexp (-((2 * ℓ + 2) * z) * I)))
      (∑' n, reflectExt 0 ε a n * cexp (I * (((0 : ℤ) : ℂ) + 2 * n) * z) - a 0) := by
  have hneg (ℓ : ℕ) : reflectExt 0 ε a (-(ℓ + 1 : ℕ)) = ε * a (ℓ + 1) := by
    rw [reflectExt_of_neg (n := -((ℓ + 1 : ℕ) : ℤ)) zero_le_one (by omega), neg_zero, zero_sub,
      neg_neg, reflectExt_natCast]
  convert (hasSum_nat_add_iff' 1).2 hz.hasSum.nat_add_neg using 1
  · funext ℓ
    rw [hneg, Int.cast_neg, Int.cast_natCast, reflectExt_natCast]
    push_cast
    ring_nf
  · have h0 : reflectExt 0 ε a 0 = a 0 := mod_cast reflectExt_natCast 0 ε a 0
    simp [h0]

/-- The common form of the two series with even frequencies. -/
private theorem isInceSolution_tsum_even_iff (ha0 : ε * a 0 = a 0)
    (hs : Summable fun ℓ => ‖a ℓ‖) :
    IsInceSolution ξ η p (fun z => a 0 + ∑' ℓ : ℕ, a (ℓ + 1) *
        (cexp ((2 * ℓ + 2) * z * I) + ε * cexp (-((2 * ℓ + 2) * z) * I))) ↔
      (-2 * η * a 0 + (1 + ε) * (2 + p) * ξ * a 1 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ) * ξ * a ℓ + ((2 * ℓ + 2) ^ 2 - η) * a (ℓ + 1) +
        (p / 2 + ℓ + 2) * ξ * a (ℓ + 2) = 0 := by
  by_cases ha : SuperGeometricDecay (fun n => a n.natAbs)
  swap
  · refine iff_of_false (fun h => ha (superGeometricDecay_of_eq_tsum_reflectExt (m := 0) (ε := ε)
      hs h.differentiable fun x hx => ?_)) fun h => ha ?_
    · rw [(hasSum_reflectExt_zero hx).tsum_eq, add_sub_cancel]
    · refine superGeometricDecay_of_ince_recurrence (ν := 0) (η := η) (ξ := ξ) (p := p) (N := 0)
        (fun i => hs.le_tsum i fun _ _ => norm_nonneg _) fun ℓ _ => ?_
      linear_combination -h.2 ℓ
  have hc0 : reflectExt 0 ε a 0 = a 0 := mod_cast reflectExt_natCast 0 ε a 0
  have hsymm : ∀ n ≤ 0, reflectExt 0 ε a n = ε * reflectExt 0 ε a (-0 - n) :=
    fun n ↦ reflectExt_of_nonpos zero_le_one (by rw [neg_zero, hc0, ha0])
  simp only [(hasSum_reflectExt_zero (summable_reflectExt_mul_cexp ha _)).tsum_eq, add_sub_cancel]
  rw [isInceSolution_tsum_iff (summable_norm_reflectExt hs),
    isInceRecurrence_iff_natCast zero_le_one hsymm,
    ← Nat.and_forall_add_one]
  refine and_congr ?_ (forall_congr' fun ℓ => ?_)
  · have h1 : reflectExt 0 ε a (((0 : ℕ) : ℤ) - 1) = ε * a 1 := by
      rw [reflectExt_of_neg zero_le_one (by norm_num), ← reflectExt_natCast 0 ε a 1]
      norm_num
    rw [h1, reflectExt_natCast_add_one, reflectExt_natCast,
      ← mul_eq_zero_iff_left (show (-2 : ℂ) ≠ 0 by norm_num)]
    refine Eq.congr_left ?_
    push_cast
    ring
  · rw [reflectExt_natCast_add_one, reflectExt_natCast, reflectExt_natCast_add_one_sub_one,
      ← neg_eq_zero]
    refine Eq.congr_left ?_
    push_cast
    ring

/-- Where the exponential series of the extension of `a` converges, it is the cosine series with
coefficients `a 0, 2 * a 1, 2 * a 2, …`. -/
private theorem hasSum_mul_cos_two_mul (ha0 : a 0 = A 0) (ha1 : ∀ ℓ, a (ℓ + 1) = 1 / 2 * A (ℓ + 1))
    {z : ℂ}
    (hz : Summable fun n : ℤ => reflectExt 0 1 a n * cexp (I * (((0 : ℤ) : ℂ) + 2 * n) * z)) :
    HasSum (fun ℓ : ℕ => A ℓ * Complex.cos (2 * ℓ * z))
      (∑' n, reflectExt 0 1 a n * cexp (I * (((0 : ℤ) : ℂ) + 2 * n) * z)) := by
  have hterm (ℓ : ℕ) : a (ℓ + 1) * (cexp ((2 * ℓ + 2) * z * I) +
      1 * cexp (-((2 * ℓ + 2) * z) * I)) = A (ℓ + 1) * Complex.cos (2 * (ℓ + 1 : ℕ) * z) := by
    rw [ha1, Complex.cos]
    push_cast
    ring_nf
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h0 := hasSum_reflectExt_zero hz
  simp only [hterm] at h0
  simpa [ha0] using h0

/-- **Even solutions of period `π` of Ince's equation** (DLMF 28.31.4 and 28.31.6). If
`∑ ‖A_ℓ‖ < ∞`, then `w(z) = ∑ A_ℓ cos 2ℓz` solves Ince's equation if and only if
`-2η A₀ + (2 + p) ξ A₁ = 0`,
`p ξ A₀ + (4 - η) A₁ + (p/2 + 2) ξ A₂ = 0` and, for `ℓ ≥ 0`,
`(p/2 - ℓ - 1) ξ A_{ℓ+1} + (4(ℓ + 2)² - η) A_{ℓ+2} + (p/2 + ℓ + 3) ξ A_{ℓ+3} = 0`. DLMF writes
`A_{2ℓ}` for `A_ℓ`. -/
theorem isInceSolution_tsum_cos_even_iff (hA : Summable fun ℓ => ‖A ℓ‖) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, A ℓ * Complex.cos (2 * ℓ * z)) ↔
      (-2 * η * A 0 + (2 + p) * ξ * A 1 = 0) ∧
      (p * ξ * A 0 + (4 - η) * A 1 + (p / 2 + 2) * ξ * A 2 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ - 1) * ξ * A (ℓ + 1) + (4 * (ℓ + 2) ^ 2 - η) * A (ℓ + 2) +
        (p / 2 + ℓ + 3) * ξ * A (ℓ + 3) = 0 := by
  set a : ℕ → ℂ := fun ℓ => if ℓ = 0 then A 0 else 1 / 2 * A ℓ
  have ha0 : a 0 = A 0 := rfl
  have ha1 (ℓ : ℕ) : a (ℓ + 1) = 1 / 2 * A (ℓ + 1) := ite_eq_right (Nat.succ_ne_zero ℓ)
  have hs : Summable fun ℓ => ‖a ℓ‖ := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa only [ha1, norm_mul] using ((summable_nat_add_iff 1).2 hA).mul_left _
  have h := isInceSolution_tsum_even_iff (ξ := ξ) (η := η) (p := p) (one_mul _) hs
  have hrec : ((-2 * η * A 0 + (2 + p) * ξ * A 1 = 0) ∧
      (p * ξ * A 0 + (4 - η) * A 1 + (p / 2 + 2) * ξ * A 2 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ - 1) * ξ * A (ℓ + 1) + (4 * (ℓ + 2) ^ 2 - η) * A (ℓ + 2) +
        (p / 2 + ℓ + 3) * ξ * A (ℓ + 3) = 0) ↔
      (-2 * η * a 0 + (1 + 1) * (2 + p) * ξ * a 1 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ) * ξ * a ℓ + ((2 * ℓ + 2) ^ 2 - η) * a (ℓ + 1) +
        (p / 2 + ℓ + 2) * ξ * a (ℓ + 2) = 0 := by
    conv_rhs => rw [← Nat.and_forall_add_one, ha0]
    refine and_congr ?_ (and_congr ?_ (forall_congr' fun ℓ => ?_))
    · refine Eq.congr_left ?_
      rw [ha1]
      ring
    all_goals
      rw [← mul_eq_zero_iff_left (one_div_ne_zero (two_ne_zero' ℂ))]
      refine Eq.congr_left ?_
      simp only [ha1]
      push_cast
      ring
  rw [hrec, ← h]
  by_cases ha : SuperGeometricDecay (fun n => a n.natAbs)
  · refine iff_of_eq (congrArg _ (funext fun z => ?_))
    have hz := summable_reflectExt_mul_cexp (m := 0) (ε := 1) ha z
    rw [(hasSum_mul_cos_two_mul ha0 ha1 hz).tsum_eq, (hasSum_reflectExt_zero hz).tsum_eq,
      add_sub_cancel]
  · refine iff_of_false
      (fun h' => ha (superGeometricDecay_of_eq_tsum_reflectExt hs h'.differentiable
        fun x hx => (hasSum_mul_cos_two_mul ha0 ha1 hx).tsum_eq))
      fun h' => ha (superGeometricDecay_of_eq_tsum_reflectExt (m := 0) (ε := 1) hs
        h'.differentiable fun x hx => ?_)
    rw [(hasSum_reflectExt_zero hx).tsum_eq, add_sub_cancel]

/-- **Even solutions of period `2π`, antiperiodic under `z ↦ z + π`, of Ince's equation**
(DLMF 28.31.4 and 28.31.7). If `∑ ‖A_ℓ‖ < ∞`, then `w(z) = ∑ A_ℓ cos (2ℓ + 1)z` solves
Ince's equation if and only if
`(1 - η + (p/2 + 1/2) ξ) A₀ + (p/2 + 3/2) ξ A₁ = 0` and, for `ℓ ≥ 0`,
`(p/2 - ℓ - 1/2) ξ A_ℓ + ((2ℓ + 3)² - η) A_{ℓ+1} + (p/2 + ℓ + 5/2) ξ A_{ℓ+2} = 0`. DLMF writes
`A_{2ℓ+1}` for `A_ℓ`. -/
theorem isInceSolution_tsum_cos_odd_iff (hA : Summable fun ℓ => ‖A ℓ‖) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, A ℓ * Complex.cos ((2 * ℓ + 1) * z)) ↔
      ((1 - η + (p / 2 + 1 / 2) * ξ) * A 0 + (p / 2 + 3 / 2) * ξ * A 1 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ - 1 / 2) * ξ * A ℓ + ((2 * ℓ + 3) ^ 2 - η) * A (ℓ + 1) +
        (p / 2 + ℓ + 5 / 2) * ξ * A (ℓ + 2) = 0 := by
  have h := isInceSolution_tsum_odd_iff (ξ := ξ) (η := η) (p := p) (one_mul 1)
    (a := fun ℓ => 1 / 2 * A ℓ) (by simpa only [norm_mul] using hA.mul_left _)
  have hκ : (1 / 2 : ℂ) ≠ 0 := by norm_num
  convert h using 1
  · congr! 4 with z ℓ
    rw [Complex.cos]
    ring
  · refine and_congr ?_ (forall_congr' fun ℓ => ?_) <;>
    · rw [← mul_eq_zero_iff_left hκ]
      refine Eq.congr_left ?_
      ring

/-- **Odd solutions of period `2π`, antiperiodic under `z ↦ z + π`, of Ince's equation**
(DLMF 28.31.5 and 28.31.8). If `∑ ‖B_ℓ‖ < ∞`, then `w(z) = ∑ B_ℓ sin (2ℓ + 1)z` solves
Ince's equation if and only if
`(1 - η - (p/2 + 1/2) ξ) B₀ + (p/2 + 3/2) ξ B₁ = 0` and, for `ℓ ≥ 0`,
`(p/2 - ℓ - 1/2) ξ B_ℓ + ((2ℓ + 3)² - η) B_{ℓ+1} + (p/2 + ℓ + 5/2) ξ B_{ℓ+2} = 0`. DLMF writes
`B_{2ℓ+1}` for `B_ℓ`. -/
theorem isInceSolution_tsum_sin_odd_iff (hB : Summable fun ℓ => ‖B ℓ‖) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, B ℓ * Complex.sin ((2 * ℓ + 1) * z)) ↔
      ((1 - η - (p / 2 + 1 / 2) * ξ) * B 0 + (p / 2 + 3 / 2) * ξ * B 1 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ - 1 / 2) * ξ * B ℓ + ((2 * ℓ + 3) ^ 2 - η) * B (ℓ + 1) +
        (p / 2 + ℓ + 5 / 2) * ξ * B (ℓ + 2) = 0 := by
  have h := isInceSolution_tsum_odd_iff (ξ := ξ) (η := η) (p := p) (ε := -1) (by norm_num)
    (a := fun ℓ => -I / 2 * B ℓ) (by simpa only [norm_mul] using hB.mul_left _)
  have hκ : (-I / 2 : ℂ) ≠ 0 := by simp
  convert h using 1
  · congr! 4 with z ℓ
    rw [Complex.sin]
    ring
  · refine and_congr ?_ (forall_congr' fun ℓ => ?_) <;>
    · rw [← mul_eq_zero_iff_left hκ]
      refine Eq.congr_left ?_
      ring

/-- **Odd solutions of period `π` of Ince's equation** (DLMF 28.31.5 and 28.31.9). If
`∑ ‖B_ℓ‖ < ∞`, then `w(z) = ∑ B_ℓ sin (2ℓ + 2)z` solves Ince's equation if and only if
`(4 - η) B₀ + (p/2 + 2) ξ B₁ = 0` and, for `ℓ ≥ 0`,
`(p/2 - ℓ - 1) ξ B_ℓ + (4(ℓ + 2)² - η) B_{ℓ+1} + (p/2 + ℓ + 3) ξ B_{ℓ+2} = 0`. DLMF writes
`B_{2ℓ+2}` for `B_ℓ`. -/
theorem isInceSolution_tsum_sin_even_iff (hB : Summable fun ℓ => ‖B ℓ‖) :
    IsInceSolution ξ η p (fun z => ∑' ℓ : ℕ, B ℓ * Complex.sin ((2 * ℓ + 2) * z)) ↔
      ((4 - η) * B 0 + (p / 2 + 2) * ξ * B 1 = 0) ∧
      ∀ ℓ : ℕ, (p / 2 - ℓ - 1) * ξ * B ℓ + (4 * (ℓ + 2) ^ 2 - η) * B (ℓ + 1) +
        (p / 2 + ℓ + 3) * ξ * B (ℓ + 2) = 0 := by
  set a : ℕ → ℂ := fun ℓ => ℓ.casesOn 0 fun k => -I / 2 * B k
  have ha0 : a 0 = 0 := rfl
  have ha1 (ℓ : ℕ) : a (ℓ + 1) = -I / 2 * B ℓ := rfl
  have ha : Summable fun ℓ => ‖a ℓ‖ := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa only [ha1, norm_mul] using hB.mul_left _
  have h := isInceSolution_tsum_even_iff (ξ := ξ) (η := η) (p := p) (ε := -1) (by simp [ha0]) ha
  rw [← Nat.and_forall_add_one] at h
  have hκ : (-I / 2 : ℂ) ≠ 0 := by simp
  convert h using 1
  · congr! 2 with z
    rw [ha0, zero_add]
    refine tsum_congr fun ℓ => ?_
    rw [ha1, Complex.sin]
    ring
  · have h0 : -2 * η * 0 + (1 + -1) * (2 + p) * ξ * a 1 = 0 := by ring
    rw [ha0, and_iff_right h0]
    refine and_congr ?_ (forall_congr' fun ℓ => ?_) <;>
    · rw [← mul_eq_zero_iff_left hκ]
      refine Eq.congr_left ?_
      simp only [ha1]
      push_cast
      ring

end Trigonometric

end TauCeti
