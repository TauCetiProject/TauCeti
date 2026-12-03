/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support.Stieltjes
import TauCeti.MeasureTheory.Measure.Support.SumDirac

/-!
# Orthogonality measures and the moment pairing

A positive measure `μ` on `ℝ` is an *orthogonality measure* if every power `xⁿ` is
`μ`-integrable and the support of `μ` is infinite (Chihara, *An Introduction to Orthogonal
Polynomials*, Ch. I, Definition 3.1, p. 13; Andrews–Askey–Roy, *Special Functions*, §5.2,
p. 244; DLMF 18.2.4_5). The moment pairing of two real polynomials is
`pairing μ p q = ∫ p(x) q(x) dμ(x)`.

For a measure with finite moments every polynomial is integrable and square integrable, and the
pairing is positive definite on the polynomials whose degree is below the number of points of the
support. In particular it is positive definite on all polynomials for an orthogonality measure.

The standard examples are orthogonality measures: a weight `w` on a set `s` with finite moments
and positive total mass, which covers finite and infinite intervals (DLMF 18.2.1, 18.2.1_5);
positive weights on an infinite set of points with finite moments (DLMF 18.2.2–18.2.4), whose
pairing is the weighted sum of the values; and the Stieltjes measure of a Stieltjes function with
infinitely many points of increase and finite moments.

The finiteness, square integrability and positivity statements correspond to
`IsOrthogonalPolynomials.isFiniteMeasure`, `IsOrthogonalPolynomials.memLp_eval` and
`IsOrthogonalPolynomials.integral_eval_sq_pos` in the file
`DLMF/OrthogonalPolynomials/Basic/General.lean` of the lean-DLMF project
(https://github.com/bjbraams/lean-DLMF), where they are stated for a measure carrying a sequence
of orthogonal polynomials; here they are stated for the measure itself.

## Main definitions

* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure` — all moments are finite and the support is
  infinite.
* `TauCeti.OrthogonalPolynomials.pairing` — the moment pairing `∫ p q dμ` of two real polynomials.

## Main results

* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.isFiniteMeasure`: an orthogonality measure
  is finite.
* `TauCeti.OrthogonalPolynomials.memLp_eval`: for a measure with finite moments, every polynomial
  is in `L²`.
* `TauCeti.OrthogonalPolynomials.pairing_self_pos_of_natDegree_lt_encard`: for a measure with finite
  moments, `pairing μ q q > 0` for every nonzero `q` of degree below the number of points of the
  support.
* `TauCeti.OrthogonalPolynomials.pairing_self_pos`: for an orthogonality measure,
  `pairing μ q q > 0` for every nonzero `q`.
* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_withDensity`: a weight on a set with
  positive total mass and finite moments.
* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_sum_dirac`,
  `TauCeti.OrthogonalPolynomials.pairing_sum_dirac`: positive weights on an infinite set of points
  with finite moments, and the pairing of such a weighted sum of Dirac masses.
* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_stieltjesFunction_measure_iff`: the
  Stieltjes measure of a Stieltjes function is an orthogonality measure exactly when it has finite
  moments and the function has infinitely many points of increase.
-/

public section

noncomputable section

open Polynomial MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.OrthogonalPolynomials

/-- An orthogonality measure on `ℝ`: every power `xⁿ` is integrable and the support is
infinite. -/
structure IsOrthogonalityMeasure (μ : Measure ℝ) : Prop where
  /-- Every power `xⁿ` is integrable. -/
  integrable_pow : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ
  /-- The support is infinite. -/
  support_infinite : μ.support.Infinite

/-- The moment pairing `⟨p, q⟩ = ∫ p(x) q(x) dμ(x)` of two real polynomials. -/
def pairing (μ : Measure ℝ) (p q : ℝ[X]) : ℝ :=
  ∫ x, p.eval x * q.eval x ∂μ

variable {μ : Measure ℝ}

/-- The moment pairing is the integral of the product of the two polynomials. -/
theorem pairing_def (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ p q = ∫ x, p.eval x * q.eval x ∂μ :=
  (rfl)

/-- The moment pairing is symmetric. -/
theorem pairing_comm (μ : Measure ℝ) (p q : ℝ[X]) : pairing μ p q = pairing μ q p := by
  simp only [pairing, mul_comm]

/-- The moment pairing vanishes when its left argument is zero. -/
@[simp] theorem pairing_zero_left (μ : Measure ℝ) (q : ℝ[X]) : pairing μ 0 q = 0 := by
  simp [pairing_def]

/-- The moment pairing vanishes when its right argument is zero. -/
@[simp] theorem pairing_zero_right (μ : Measure ℝ) (p : ℝ[X]) : pairing μ p 0 = 0 := by
  rw [pairing_comm, pairing_zero_left]

/-- A constant factor in the left argument factors out of the moment pairing. -/
@[simp] theorem pairing_C_mul_left (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    pairing μ (C c * p) q = c * pairing μ p q := by
  simp only [pairing_def, eval_mul, eval_C, mul_assoc, integral_const_mul]

/-- A constant factor in the right argument factors out of the moment pairing. -/
@[simp] theorem pairing_C_mul_right (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    pairing μ p (C c * q) = c * pairing μ p q := by
  rw [pairing_comm, pairing_C_mul_left, pairing_comm μ q p]

/-- Negating the left argument negates the moment pairing, without a moment hypothesis. -/
@[simp] theorem pairing_neg_left (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ (-p) q = -pairing μ p q := by
  simp only [pairing_def, eval_neg, neg_mul, integral_neg]

/-- Negating the right argument negates the moment pairing, without a moment hypothesis. -/
@[simp] theorem pairing_neg_right (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ p (-q) = -pairing μ p q := by
  rw [pairing_comm, pairing_neg_left, pairing_comm μ q p]

/-- The moment pairing of a polynomial with itself is nonnegative. -/
theorem pairing_self_nonneg (μ : Measure ℝ) (q : ℝ[X]) : 0 ≤ pairing μ q q :=
  integral_nonneg fun _ => mul_self_nonneg _

/-- For a measure with finite moments, every polynomial is integrable. -/
theorem integrable_eval (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (q : ℝ[X]) :
    Integrable (fun x => q.eval x) μ :=
  (TauCeti.representsUpTo_iff.2 fun k _ => ⟨hint k, rfl⟩ :
    TauCeti.RepresentsUpTo μ (fun k => ∫ x, x ^ k ∂μ) q.natDegree).integrable_eval le_rfl

/-- For a measure with finite moments, the product of two polynomials is integrable. -/
theorem integrable_eval_mul_eval (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (p q : ℝ[X]) : Integrable (fun x => p.eval x * q.eval x) μ := by
  simpa only [eval_mul] using integrable_eval hint (p * q)

/-- For a measure with finite moments, the moment pairing is additive in its left argument. -/
theorem pairing_add_left (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (p q r : ℝ[X]) : pairing μ (p + q) r = pairing μ p r + pairing μ q r := by
  simp only [pairing_def, eval_add, add_mul]
  exact integral_add (integrable_eval_mul_eval hint p r) (integrable_eval_mul_eval hint q r)

/-- For a measure with finite moments, the moment pairing is additive in its right argument. -/
theorem pairing_add_right (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (p q r : ℝ[X]) : pairing μ p (q + r) = pairing μ p q + pairing μ p r := by
  rw [pairing_comm, pairing_add_left hint, pairing_comm μ q p, pairing_comm μ r p]

/-- For a measure with finite moments, the moment pairing preserves subtraction on the left. -/
theorem pairing_sub_left (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (p q r : ℝ[X]) : pairing μ (p - q) r = pairing μ p r - pairing μ q r := by
  rw [sub_eq_add_neg, pairing_add_left hint, pairing_neg_left, sub_eq_add_neg]

/-- For a measure with finite moments, the moment pairing preserves subtraction on the right. -/
theorem pairing_sub_right (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (p q r : ℝ[X]) : pairing μ p (q - r) = pairing μ p q - pairing μ p r := by
  rw [pairing_comm, pairing_sub_left hint, pairing_comm μ q p, pairing_comm μ r p]

/-- For a measure with finite moments, the moment pairing preserves finite sums on the left. -/
theorem pairing_sum_left (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (q : ℝ[X]) :
    pairing μ (∑ i ∈ s, p i) q = ∑ i ∈ s, pairing μ (p i) q := by
  simp only [pairing_def, eval_finsetSum, Finset.sum_mul]
  exact integral_finsetSum s fun i _ => integrable_eval_mul_eval hint (p i) q

/-- For a measure with finite moments, the moment pairing preserves finite sums on the right. -/
theorem pairing_sum_right (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    {ι : Type*} (s : Finset ι) (p : ℝ[X]) (q : ι → ℝ[X]) :
    pairing μ p (∑ i ∈ s, q i) = ∑ i ∈ s, pairing μ p (q i) := by
  simp_rw [pairing_comm μ p, pairing_sum_left hint]

/-- For a measure with finite moments, every polynomial is in `L²`. -/
theorem memLp_eval (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (q : ℝ[X]) :
    MemLp (fun x => q.eval x) 2 μ :=
  (memLp_two_iff_integrable_sq q.continuous.aestronglyMeasurable).2 <| by
    simpa only [sq] using integrable_eval_mul_eval hint q q

/-- For a measure with finite moments, the pairing is positive on every nonzero polynomial whose
degree is less than the number of points of the support (DLMF §18.2(i)). -/
theorem pairing_self_pos_of_natDegree_lt_encard
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {q : ℝ[X]} (hq : q ≠ 0)
    (hdeg : (q.natDegree : ℕ∞) < μ.support.encard) : 0 < pairing μ q q := by
  refine (pairing_self_nonneg μ q).lt_of_ne' fun h0 => hdeg.not_ge ?_
  have hae : (fun x => q.eval x * q.eval x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _)
      (integrable_eval_mul_eval hint q q)).1 h0
  -- the square of `q` vanishes on the support, so the support consists of roots of `q`
  have hsub : μ.support ⊆ (q.roots.toFinset : Set ℝ) := fun x hx => by
    have := Measure.eqOn_support_of_ae_eq (by fun_prop) continuous_const hae hx
    simpa [hq] using mul_self_eq_zero.1 this
  calc μ.support.encard ≤ (q.roots.toFinset : Set ℝ).encard := encard_le_encard hsub
    _ = q.roots.toFinset.card := encard_coe_eq_coe_finsetCard _
    _ ≤ q.natDegree := by
        exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' q)

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- An orthogonality measure is finite. -/
theorem isFiniteMeasure : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).1 <| by simpa using hμ.integrable_pow 0

/-- For an orthogonality measure, every polynomial is in `L²`. -/
theorem memLp_eval (q : ℝ[X]) : MemLp (fun x => q.eval x) 2 μ :=
  OrthogonalPolynomials.memLp_eval hμ.integrable_pow q

/-- For an orthogonality measure, every polynomial is integrable. -/
theorem integrable_eval (q : ℝ[X]) : Integrable (fun x => q.eval x) μ :=
  OrthogonalPolynomials.integrable_eval hμ.integrable_pow q

/-- For an orthogonality measure, the product of two polynomials is integrable. -/
theorem integrable_eval_mul_eval (p q : ℝ[X]) :
    Integrable (fun x => p.eval x * q.eval x) μ :=
  OrthogonalPolynomials.integrable_eval_mul_eval hμ.integrable_pow p q

end IsOrthogonalityMeasure

/-- For an orthogonality measure, the pairing is positive on every nonzero polynomial (Chihara,
Ch. I, Definition 3.1, p. 13; DLMF §18.2(i)). -/
theorem pairing_self_pos (hμ : IsOrthogonalityMeasure μ) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < pairing μ q q :=
  pairing_self_pos_of_natDegree_lt_encard hμ.integrable_pow hq <| by
    simp [hμ.support_infinite.encard_eq]

/-- A weight `w` on a set `s` with positive total mass and finite moments gives an orthogonality
measure `w(x) dx` on `s` (DLMF 18.2.1, 18.2.1_5). The weight is not required to be measurable or
nonnegative: the moment condition makes it almost everywhere measurable on `s`, and its negative
part is cut off by `ENNReal.ofReal`. -/
theorem isOrthogonalityMeasure_withDensity {s : Set ℝ} {w : ℝ → ℝ} (hpos : 0 < ∫ x in s, w x)
    (hmom : ∀ n : ℕ, IntegrableOn (fun x => |x| ^ n * w x) s) :
    IsOrthogonalityMeasure ((volume.restrict s).withDensity fun x => ENNReal.ofReal (w x)) := by
  have hw : IntegrableOn w s := by simpa using hmom 0
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hw.aemeasurable
  refine ⟨fun n => ?_, fun hfin => ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀' hmeas (ae_of_all _ fun _ => by simp)]
    refine (hmom n).norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (hmeas.ennreal_toReal.smul (by fun_prop)).aestronglyMeasurable
    · have h1 : max (w x) 0 ≤ |w x| := max_le (le_abs_self _) (abs_nonneg _)
      simp only [smul_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs,
        ENNReal.toReal_ofReal', abs_of_nonneg (le_max_right (w x) 0)]
      rw [mul_comm]
      gcongr
  · -- a finite support would be a null set of full measure, so the measure would vanish
    set ν := (volume.restrict s).withDensity fun x => ENNReal.ofReal (w x)
    have hν : ν = 0 := by
      refine Measure.measure_univ_eq_zero.1 <| le_antisymm ?_ zero_le
      calc ν univ ≤ ν ν.support + ν ν.supportᶜ := measure_univ_le_add_compl ν.support
        _ = 0 := by rw [hfin.measure_zero, Measure.measure_compl_support, add_zero]
    have hae := withDensity_eq_zero hmeas hν
    refine hpos.not_ge (integral_nonpos_of_ae ?_)
    filter_upwards [hae] with x hx
    simpa using hx

/-- Positive weights `w x` at the points `x` of an infinite set `X` with finite moments
`Σ_x |x|ⁿ w x < ∞` give an orthogonality measure `Σ_{x ∈ X} w x δ_x` (DLMF 18.2.2, 18.2.4). -/
theorem isOrthogonalityMeasure_sum_dirac {X : Set ℝ} (hX : X.Infinite) (w : ℝ → ℝ≥0)
    (hw : ∀ x ∈ X, 0 < w x) (hmom : ∀ n : ℕ, Summable fun x : X => |(x : ℝ)| ^ n * w x) :
    IsOrthogonalityMeasure (Measure.sum fun x : X => (w x : ℝ≥0∞) • Measure.dirac (x : ℝ)) := by
  refine ⟨fun n => ?_, ?_⟩
  · -- the moment condition for `n = 0` forces `X` to be countable
    have : Countable X := by
      have hsupp := (hmom 0).countable_support
      rw [Function.support_eq_univ fun x => by simpa using (hw x x.property).ne'] at hsupp
      exact countable_univ_iff.1 hsupp
    refine integrable_sum_dirac (fun _ => ENNReal.coe_ne_top) ?_
    simpa [mul_comm] using hmom n
  · refine hX.mono fun x hx => ?_
    exact Measure.mem_support_sum_smul_dirac (fun y : X => (y : ℝ))
      (c := fun y : X => (w y : ℝ≥0∞)) (i := ⟨x, hx⟩) (by simpa using (hw x hx).ne')

/-- The pairing of a weighted sum of Dirac masses at the points of a set `S` is the weighted sum
`Σ_{x ∈ S} w x p(x) q(x)` of the values (DLMF 18.2.2). Both sides are `0` when the sum does not
converge absolutely. -/
theorem pairing_sum_dirac (S : Set ℝ) (w : ℝ → ℝ≥0) (p q : ℝ[X]) :
    pairing (Measure.sum fun x : S => (w x : ℝ≥0∞) • Measure.dirac (x : ℝ)) p q =
      ∑' x : S, w x * (p.eval (x : ℝ) * q.eval (x : ℝ)) := by
  set f : ℝ → ℝ := fun x => p.eval x * q.eval x
  rw [pairing_def]
  by_cases hf : Integrable f (Measure.sum fun x : S => (w x : ℝ≥0∞) • Measure.dirac (x : ℝ))
  · rw [integral_sum_measure hf]
    refine tsum_congr fun x => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  · rw [integral_undef hf, tsum_eq_zero_of_not_summable]
    -- an absolutely summable family of values makes `f` integrable
    refine fun hs => hf ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac]
    have hs' := hs.abs
    calc ∑' x : S, (w x : ℝ≥0∞) * ‖f x‖ₑ = ∑' x : S, ENNReal.ofReal |w x * f x| := by
          refine tsum_congr fun x => ?_
          rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
            ← Real.eNorm_eq_ofReal_abs]
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hs']
          exact ENNReal.ofReal_lt_top

/-- The Stieltjes measure of a Stieltjes function `α` is an orthogonality measure exactly when it
has finite moments and `α` has infinitely many points of increase, the points `x` with
`α a < α b` whenever `a < x < b` (Andrews–Askey–Roy, §5.2, p. 244; DLMF 18.2.4_5). -/
theorem isOrthogonalityMeasure_stieltjesFunction_measure_iff (α : StieltjesFunction ℝ) :
    IsOrthogonalityMeasure α.measure ↔
      (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) α.measure) ∧
        {x | ∀ a b, a < x → x < b → α a < α b}.Infinite := by
  rw [← α.support_measure]
  exact ⟨fun h => ⟨h.integrable_pow, h.support_infinite⟩, fun h => ⟨h.1, h.2⟩⟩

end TauCeti.OrthogonalPolynomials
