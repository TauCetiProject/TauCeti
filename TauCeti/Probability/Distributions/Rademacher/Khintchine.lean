/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.MeasureTheory.Integral.SumSqPow
import TauCeti.Probability.Distributions.Rademacher.Norm

/-!
# Khintchine's inequality for even moments

Let `εᵢ` be independent random signs, each with law `TauCeti.Probability.rademacherMeasure`, and
let `zᵢ` be vectors of a real inner product space. **Khintchine's inequality** for the even
moment of order `2m` reads
`𝔼 ‖∑ i ∈ s, εᵢ • zᵢ‖ ^ (2m) ≤ (2m - 1)‼ (∑ i ∈ s, ‖zᵢ‖ ^ 2) ^ m`.
The constant `(2m - 1)‼` is the `2m`-th moment of a standard Gaussian, and
`(2m - 1)‼ ≤ m ^ m` gives the form `𝔼 ‖∑ i ∈ s, εᵢ • zᵢ‖ ^ (2m) ≤ m ^ m (∑ i ∈ s, ‖zᵢ‖ ^ 2) ^ m`.
Complex scalars are the case `E = ℂ`, where `(εᵢ : ℝ) • zᵢ = εᵢ zᵢ`. For `m = 1` both bounds
hold with equality, by `TauCeti.Probability.integral_norm_sum_smul_sq_eq_sum_norm_sq`.

For real scalars the proof is an induction on the number of signs. Adding an independent sign
`ε` with coefficient `a` to a sum `S`, the binomial expansion of `(ε a + S) ^ (2m)` keeps only the
even powers of `ε` in expectation, so
`𝔼 (ε a + S) ^ (2m) = ∑ l ≤ m, C(2m, 2l) a ^ (2l) 𝔼 S ^ (2(m - l))`,
and `C(2m, 2l) (2(m - l) - 1)‼ ≤ (2m - 1)‼ C(m, l)` (`Nat.choose_two_mul_mul_doubleFactorial_le`)
turns the bounds for `S` into the bound for `ε a + S`. For vectors, write the sum in coordinates
`Xₖ` along an orthonormal basis of the span of the `zᵢ`. Each coordinate is a real Rademacher
sum, and `‖∑ i ∈ s, εᵢ • zᵢ‖ ^ 2 = ∑ k, Xₖ ^ 2`. The convexity of `t ↦ t ^ m`, applied with weights
proportional to the coordinate variances, combines the coordinatewise bounds
(`TauCeti.integral_sum_sq_pow_le`). The integrands are integrable by
`Finset.integrable_norm_sum_smul_rademacher_pow`.

## Main declarations

* `TauCeti.Probability.integral_norm_sum_smul_pow_le_doubleFactorial_mul`: Khintchine's inequality
  with constant `(2m - 1)‼`.
* `TauCeti.Probability.integral_norm_sum_smul_pow_le_pow_mul`: Khintchine's inequality with
  constant `m ^ m`.

## References

* A. Khintchine, *Über dyadische Brüche*, Math. Z. 18 (1923), 109–116.
* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §7, where moment inequalities of this kind feed the Croot–Sisask lemma.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace Nat

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ι → Ω → ℝ}

/-- Every power of a finite real combination of Rademacher signs is integrable: the real case of
`Finset.integrable_norm_sum_smul_rademacher_pow`. -/
private theorem integrable_sum_mul_pow [IsFiniteMeasure μ] (s : Finset ι)
    (hlaw : ∀ i ∈ s, HasLaw (ε i) rademacherMeasure μ) (a : ι → ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (∑ i ∈ s, ε i ω * a i) ^ n) μ :=
  (s.integrable_norm_sum_smul_rademacher_pow a hlaw n).mono'
    ((Finset.aemeasurable_fun_sum s fun i hi ↦
      (hlaw i hi).aemeasurable.mul_const (a i)).pow_const n).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simp [norm_pow])

/-- The inductive step of Khintchine's inequality for real scalars: if the even moments of `Y`
are bounded by those of a centred Gaussian of variance `σ`, then so are those of `η a + Y` with
variance `a ^ 2 + σ`, for a Rademacher sign `η` with `η a` independent of `Y`. -/
private theorem integral_mul_add_pow_le {η Y : Ω → ℝ} {a : ℝ}
    (hη : HasLaw η rademacherMeasure μ) (hind : IndepFun (fun ω ↦ η ω * a) Y μ)
    (hYint : ∀ n, Integrable (fun ω ↦ Y ω ^ n) μ) {σ : ℝ} (hσ : 0 ≤ σ) {m : ℕ}
    (hmom : ∀ l ≤ m, ∫ ω, Y ω ^ (2 * l) ∂μ ≤ (2 * l - 1)‼ * σ ^ l) :
    ∫ ω, (η ω * a + Y ω) ^ (2 * m) ∂μ ≤ (2 * m - 1)‼ * (a ^ 2 + σ) ^ m := by
  have hηa (k : ℕ) : Integrable (fun ω ↦ (η ω * a) ^ k) μ :=
    hη.integrable_comp_rademacherMeasure fun x ↦ (x * a) ^ k
  have hindk (k : ℕ) : IndepFun (fun ω ↦ (η ω * a) ^ k) (fun ω ↦ Y ω ^ (2 * m - k)) μ :=
    hind.comp (show Measurable fun x : ℝ ↦ x ^ k by fun_prop)
      (show Measurable fun y : ℝ ↦ y ^ (2 * m - k) by fun_prop)
  -- Each term of the binomial expansion factors, and the odd powers of `η` average to zero.
  have hterm (k : ℕ) : ∫ ω, (η ω * a) ^ k * Y ω ^ (2 * m - k) * ((2 * m).choose k : ℝ) ∂μ =
      (if Even k then a ^ k else 0) * (∫ ω, Y ω ^ (2 * m - k) ∂μ) * (2 * m).choose k := by
    rw [integral_mul_const, (hindk k).integral_fun_mul_eq_mul_integral
      (hηa k).aestronglyMeasurable (hYint _).aestronglyMeasurable]
    simp only [mul_pow, integral_mul_const, hη.integral_pow_rademacherMeasure]
    split_ifs <;> ring
  simp_rw [add_pow]
  rw [integral_finsetSum _ fun k _ ↦ by
      simpa only [Pi.mul_apply] using ((hindk k).integrable_mul (hηa k) (hYint _)).mul_const
        ((2 * m).choose k : ℝ),
    sum_congr rfl fun k _ ↦ hterm k, sum_range_two_mul_add_one,
    sum_eq_zero (s := range m) fun l _ ↦ by simp, add_zero, mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  simp only [even_two_mul, ↓reduceIte]
  rw [show 2 * m - 2 * l = 2 * (m - l) by omega]
  calc a ^ (2 * l) * (∫ ω, Y ω ^ (2 * (m - l)) ∂μ) * ((2 * m).choose (2 * l) : ℝ)
      ≤ a ^ (2 * l) * ((2 * (m - l) - 1)‼ * σ ^ (m - l)) * ((2 * m).choose (2 * l) : ℝ) := by
        gcongr
        · exact (even_two_mul l).pow_nonneg a
        · exact hmom _ (Nat.sub_le _ _)
    _ = (a ^ 2) ^ l * σ ^ (m - l) * (((2 * m).choose (2 * l) * (2 * (m - l) - 1)‼ : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ (a ^ 2) ^ l * σ ^ (m - l) * (((2 * m - 1)‼ * m.choose l : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_two_mul_mul_doubleFactorial_le l m)
          (by positivity)
    _ = (2 * m - 1)‼ * ((a ^ 2) ^ l * σ ^ (m - l) * (m.choose l : ℝ)) := by
        push_cast
        ring

/-- Khintchine's inequality for real scalars, with the Gaussian constant `(2m - 1)‼`. -/
private theorem integral_sum_mul_pow_le [IsProbabilityMeasure μ] (hindep : iIndepFun ε μ)
    (a : ι → ℝ) (s : Finset ι) (hlaw : ∀ i ∈ s, HasLaw (ε i) rademacherMeasure μ) (m : ℕ) :
    ∫ ω, (∑ i ∈ s, ε i ω * a i) ^ (2 * m) ∂μ ≤ (2 * m - 1)‼ * (∑ i ∈ s, a i ^ 2) ^ m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => rcases m with _ | m <;> simp
  | insert j s hj ih =>
    simp_rw [sum_insert hj]
    -- Signs outside `insert j s` are replaced by `0`, so that every summand is measurable.
    have hind := ((hindep.comp (fun i x ↦ if i ∈ insert j s then x * a i else 0) fun i ↦ by
        by_cases hi : i ∈ insert j s <;> simp only [hi, ↓reduceIte] <;> fun_prop)
      |>.indepFun_finsetSum_of_notMem₀ (fun i ↦ by
        by_cases hi : i ∈ insert j s
        · simpa [hi, Function.comp_def] using (hlaw i hi).aemeasurable.mul_const (a i)
        · simp [hi, Function.comp_def, aemeasurable_const]) hj).symm
    have hs : ∀ i ∈ s, i ∈ insert j s := fun i ↦ mem_insert_of_mem
    simp only [Finset.sum_fn, Function.comp_def, mem_insert_self, ↓reduceIte] at hind
    rw [show (fun ω ↦ ∑ i ∈ s, if i ∈ insert j s then ε i ω * a i else 0) =
        fun ω ↦ ∑ i ∈ s, ε i ω * a i from
      funext fun ω ↦ sum_congr rfl fun i hi ↦ ite_eq_left (hs i hi)] at hind
    exact integral_mul_add_pow_le (hlaw j (mem_insert_self j s)) hind
      (integrable_sum_mul_pow s (fun i hi ↦ hlaw i (hs i hi)) a)
      (sum_nonneg fun _ _ ↦ sq_nonneg _) fun l _ ↦ ih (fun i hi ↦ hlaw i (hs i hi)) l

/-- **Khintchine's inequality** for even moments, with the Gaussian constant `(2m - 1)‼`: for
independent signs `ε i` with law `rademacherMeasure` and vectors `z i` of a real inner product
space, `𝔼 ‖∑ i ∈ s, ε i • z i‖ ^ (2m) ≤ (2m - 1)‼ (∑ i ∈ s, ‖z i‖ ^ 2) ^ m`. -/
theorem integral_norm_sum_smul_pow_le_doubleFactorial_mul [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hindep : iIndepFun ε μ)
    (s : Finset ι) (hlaw : ∀ i ∈ s, HasLaw (ε i) rademacherMeasure μ) (z : ι → E) (m : ℕ) :
    ∫ ω, ‖∑ i ∈ s, ε i ω • z i‖ ^ (2 * m) ∂μ ≤ (2 * m - 1)‼ * (∑ i ∈ s, ‖z i‖ ^ 2) ^ m := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  -- Coordinates along an orthonormal basis `b` of the span `K` of the vectors `z i`, `i ∈ s`.
  let K := Submodule.span ℝ (s.image z : Set E)
  let b := stdOrthonormalBasis ℝ K
  have hnorm (v : E) (hv : v ∈ K) : ‖v‖ ^ 2 = ∑ k, ⟪(b k : E), v⟫ ^ 2 := by
    simpa using (b.sum_sq_inner_right ⟨v, hv⟩).symm
  have hzK (i : ι) (hi : i ∈ s) : z i ∈ K :=
    Submodule.subset_span (by simpa using mem_image_of_mem z hi)
  have hpt (ω : Ω) : ‖∑ i ∈ s, ε i ω • z i‖ ^ (2 * m) =
      (∑ k, (∑ i ∈ s, ε i ω * ⟪(b k : E), z i⟫) ^ 2) ^ m := by
    rw [pow_mul, hnorm _ (K.sum_mem fun i hi ↦ K.smul_mem _ (hzK i hi))]
    simp only [inner_sum, real_inner_smul_right]
  have hA : ∑ i ∈ s, ‖z i‖ ^ 2 = ∑ k, ∑ i ∈ s, ⟪(b k : E), z i⟫ ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi ↦ hnorm _ (hzK i hi)
  simp_rw [hpt]
  rw [hA]
  refine integral_sum_sq_pow_le hm (fun k ↦ sum_nonneg fun i _ ↦ sq_nonneg _) (fun k hk ω ↦ ?_)
    (fun k ↦ integrable_sum_mul_pow s hlaw _ _)
    (fun k ↦ integral_sum_mul_pow_le hindep _ s hlaw m)
  have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hk
  exact sum_eq_zero fun i hi ↦ by rw [pow_eq_zero_iff two_ne_zero |>.1 (h0 i hi), mul_zero]

/-- **Khintchine's inequality** for even moments, with constant `m ^ m`: for independent signs
`ε i` with law `rademacherMeasure` and vectors `z i` of a real inner product space,
`𝔼 ‖∑ i ∈ s, ε i • z i‖ ^ (2m) ≤ m ^ m (∑ i ∈ s, ‖z i‖ ^ 2) ^ m`. -/
theorem integral_norm_sum_smul_pow_le_pow_mul [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hindep : iIndepFun ε μ)
    (s : Finset ι) (hlaw : ∀ i ∈ s, HasLaw (ε i) rademacherMeasure μ) (z : ι → E) (m : ℕ) :
    ∫ ω, ‖∑ i ∈ s, ε i ω • z i‖ ^ (2 * m) ∂μ ≤ m ^ m * (∑ i ∈ s, ‖z i‖ ^ 2) ^ m := by
  refine (integral_norm_sum_smul_pow_le_doubleFactorial_mul hindep s hlaw z m).trans ?_
  gcongr
  exact_mod_cast Nat.doubleFactorial_two_mul_sub_one_le_pow m

end TauCeti.Probability
