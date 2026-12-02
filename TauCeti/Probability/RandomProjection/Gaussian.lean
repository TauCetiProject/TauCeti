/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.ChiSquared.Tail
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Gaussian random projections

Let `R` be a random `k × d` matrix whose entries are independent standard Gaussian variables, and
let `x` be a fixed vector of `ℝ^d`. This file computes the law of the projection `Rx` and proves
the distributional Johnson–Lindenstrauss lemma for `R`: the squared length of the sketch
`Rx / √k` is close to that of `x`, with an exponential tail in `k`.

* The coordinates `(Rx)ᵢ = ∑ⱼ Rᵢⱼ xⱼ` are functions of disjoint rows of `R`, hence independent,
  and each has the law `N(0, ‖x‖²)`, so `Rx` has the law of a product of these Gaussian laws
  (`TauCeti.Probability.hasLaw_mulVec_pi_gaussianReal`).
* Consequently `‖Rx‖²` has the law of `‖x‖²` times a chi-squared variable with `k` degrees of
  freedom (`TauCeti.Probability.hasLaw_mulVec_dotProduct_self`).
* With `g(ε) = ε² / 2 - ε³ / 3`, a chi-squared variable `Z` with `k` degrees of freedom satisfies
  `P(Z ≥ (1 + ε) k) ≤ exp (-k g(ε) / 2)` and `P(Z < (1 - ε) k) ≤ exp (-k g(ε) / 2)` for every
  `ε ≥ 0` (`TauCeti.Probability.chiSquared_tail_upper_jl` and
  `TauCeti.Probability.chiSquared_tail_lower_jl`). These follow from the rate-function bounds
  `TauCeti.Probability.chiSquared_tail_upper_rate` and
  `TauCeti.Probability.chiSquared_tail_lower_rate` together with the estimates
  `ε - log (1 + ε) ≥ g(ε)` and `-ε - log (1 - ε) ≥ ε² / 2`.
* The distributional Johnson–Lindenstrauss lemma (`TauCeti.Probability.gaussian_jl_tail`): for
  every `ε ≥ 0`, `P(|‖Rx‖² / k - ‖x‖²| > ε ‖x‖²) ≤ 2 exp (-k g(ε) / 2)`.

Squared Euclidean norms are written `v ⬝ᵥ v`, matrices act on vectors by `Matrix.mulVec`, and rows
and columns may be indexed by arbitrary finite types, `k` being the number of rows. The
deviation event is strict, so it is empty for `x = 0`. For `k = 0` the sketch is `0` and the
bound is `2`. For `ε ≥ 3 / 2`, `g(ε) ≤ 0` and the bound is at least `2`.

## References

* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures and Algorithms 22 (2003), 60–65. Lemma 2.2 bounds the tails of the squared
  length of a random projection by the same optimised Chernoff bounds, and the proof of
  Theorem 2.1 on p. 62 uses the two estimates of the logarithm above. Dasgupta and Gupta project
  onto a uniformly random subspace; here the projection is a Gaussian matrix, whose sketch has an
  exactly chi-squared squared length.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Matrix

namespace TauCeti.Probability

/-- The upper chi-squared tail with the Johnson–Lindenstrauss exponent: for `Z` of law `χ²ₖ` and
`ε ≥ 0`, `P(Z ≥ (1 + ε) k) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`. The bound holds for every real `k`,
trivially for `k < 0`. -/
theorem chiSquared_tail_upper_jl {k ε : ℝ} (hε : 0 ≤ ε) :
    (chiSquaredMeasure k).real {z | (1 + ε) * k ≤ z} ≤
      exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  refine (chiSquared_tail_upper_rate (by linarith)).trans (exp_le_exp.2 ?_)
  -- `ε - log (1 + ε) ≥ ε² / 2 - ε³ / 3`.
  have := log_one_add_le_cubic hε
  have : k * (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ k * ((1 + ε) - 1 - log (1 + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  linarith

/-- The lower chi-squared tail with the Johnson–Lindenstrauss exponent: for `Z` of law `χ²ₖ` and
`ε ≥ 0`, `P(Z < (1 - ε) k) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`. The bound holds for every real `k`,
trivially for `k < 0`; for `ε ≥ 1` the event is null, since `Z ≥ 0` almost surely. -/
theorem chiSquared_tail_lower_jl {k ε : ℝ} (hε : 0 ≤ ε) :
    (chiSquaredMeasure k).real {z | z < (1 - ε) * k} ≤
      exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp only [chiSquaredMeasure_of_neg hk, measureReal_zero]
    positivity
  have := isProbabilityMeasure_chiSquaredMeasure hk
  rcases lt_or_ge ε 1 with hε1 | hε1
  · refine (measureReal_mono fun z hz ↦ le_of_lt hz.out).trans
      ((chiSquared_tail_lower_rate (β := 1 - ε) (by linarith)).trans (exp_le_exp.2 ?_))
    -- `-ε - log (1 - ε) ≥ ε² / 2 ≥ ε² / 2 - ε³ / 3`.
    have := Real.neg_log_one_sub_sub_sum_Icc_nonneg hε hε1 2
    norm_num [Finset.sum_Icc_succ_top] at this
    have : k * (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ k * ((1 - ε) - 1 - log (1 - ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hε 3]) hk
    linarith
  · -- The event lies in the null half-line `z < 0`.
    have hnull : (chiSquaredMeasure k).real {z | z < (1 - ε) * k} = 0 := by
      refine (measureReal_eq_zero_iff (measure_ne_top _ _)).2 <| measure_mono_null (fun z hz ↦ ?_)
        (ae_iff.1 (ae_nonneg_chiSquaredMeasure k))
      exact not_le.2 (hz.out.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) hk))
    rw [hnull]
    positivity

variable {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype m] [Fintype n] {R : Ω → Matrix m n ℝ}

/-- If the entries of a random matrix `R` are independent standard Gaussian variables, then for
every vector `x` the coordinates of `Rx` are independent with law `N(0, x ⬝ᵥ x)`: the law of `Rx`
is the product of these Gaussian laws. -/
theorem hasLaw_mulVec_pi_gaussianReal (x : n → ℝ)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ R ω *ᵥ x) (Measure.pi fun _ : m ↦ gaussianReal 0 (x ⬝ᵥ x).toNNReal) μ := by
  -- The joint law of the entries is the product of standard Gaussian laws.
  have hjoint : HasLaw (fun ω (p : m × n) ↦ R ω p.1 p.2)
      (Measure.pi fun _ : m × n ↦ gaussianReal 0 1) μ := by
    refine ⟨AEMeasurable.of_eval fun p ↦ (hlaw p).aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hlaw p).aemeasurable).1 hind]
    simp_rw [(hlaw _).map_eq]
  -- A row, a vector of independent standard Gaussians, is mapped by `y ↦ x ⬝ᵥ y` to
  -- `N(0, x ⬝ᵥ x)`, so the rows are mapped to the product of these laws.
  have hx0 : 0 ≤ x ⬝ᵥ x := Fintype.sum_nonneg fun j ↦ mul_self_nonneg (x j)
  have hvar : (∑ j, ‖x j‖₊ ^ 2) = (x ⬝ᵥ x).toNNReal := by
    ext
    rw [Real.coe_toNNReal _ hx0]
    push_cast
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hmeas : Measurable fun y : n → ℝ ↦ x ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  have hrow : HasLaw (fun y : n → ℝ ↦ x ⬝ᵥ y) (gaussianReal 0 (x ⬝ᵥ x).toNNReal)
      (Measure.pi fun _ : n ↦ gaussianReal 0 1) :=
    ⟨hmeas.aemeasurable, by simpa [hvar] using map_dotProduct_pi_gaussianReal x 0 fun _ ↦ 1⟩
  have hrows : HasLaw (fun (M : m → n → ℝ) i ↦ x ⬝ᵥ M i)
      (Measure.pi fun _ : m ↦ gaussianReal 0 (x ⬝ᵥ x).toNNReal)
      (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1) := by
    refine ⟨(Measurable.of_eval fun i ↦ hmeas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ hrow.aemeasurable]
    simp_rw [hrow.map_eq]
  -- Currying the entries into rows carries the product law to the product of row laws.
  have hcurry := (measurePreserving_curry fun (_ : m) (_ : n) ↦ gaussianReal (0 : ℝ) 1).hasLaw
  convert (hrows.comp hcurry).comp hjoint using 2 with ω
  ext i
  simp only [Function.comp_apply, MeasurableEquiv.coe_curry, Matrix.mulVec, dotProduct_comm x]
  -- `Function.curry f i` is `fun j ↦ f (i, j)` by definition.
  rfl

/-- If the entries of a random `k × d` matrix `R` are independent standard Gaussian variables,
then for every vector `x` the squared length `‖Rx‖²` has the law of `‖x‖²` times a chi-squared
variable with `k` degrees of freedom. -/
theorem hasLaw_mulVec_dotProduct_self (x : n → ℝ)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ (R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x))
      ((chiSquaredMeasure (Fintype.card m)).map ((x ⬝ᵥ x) * ·)) μ := by
  have hx0 : 0 ≤ x ⬝ᵥ x := Fintype.sum_nonneg fun j ↦ mul_self_nonneg (x j)
  have hsq : (fun y : m → ℝ ↦ y ⬝ᵥ y) = fun y ↦ ∑ i, y i ^ 2 := by
    funext y
    simp [dotProduct, sq]
  have hS : HasLaw (fun y : m → ℝ ↦ y ⬝ᵥ y)
      ((chiSquaredMeasure (Fintype.card m)).map ((x ⬝ᵥ x) * ·))
      (Measure.pi fun _ : m ↦ gaussianReal 0 (x ⬝ᵥ x).toNNReal) := by
    rw [hsq]
    refine ⟨(by fun_prop : Measurable fun y : m → ℝ ↦ ∑ i, y i ^ 2).aemeasurable, ?_⟩
    rw [map_sum_sq_pi_gaussianReal, Real.coe_toNNReal _ hx0]
  exact hS.comp (hasLaw_mulVec_pi_gaussianReal x hind hlaw)

/-- **The distributional Johnson–Lindenstrauss lemma for Gaussian matrices.** If the entries of a
random `k × d` matrix `R` are independent standard Gaussian variables, then for every vector `x`
and every `ε ≥ 0`, the squared length `‖Rx‖² / k` of the sketch `Rx / √k` differs from `‖x‖²` by
more than `ε ‖x‖²` with probability at most `2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem gaussian_jl_tail (x : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) (gaussianReal 0 1) μ) :
    μ.real {ω | ε * (x ⬝ᵥ x) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - x ⬝ᵥ x|} ≤
      2 * exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have hv0 : 0 ≤ x ⬝ᵥ x := Fintype.sum_nonneg fun j ↦ mul_self_nonneg (x j)
  rcases hv0.eq_or_lt with hv | hv
  · -- For `x = 0` the event is empty.
    obtain rfl : x = 0 := dotProduct_self_eq_zero.1 hv.symm
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, abs_zero, lt_self_iff_false,
      ofPred_false, measureReal_empty]
    positivity
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm | hm
  · -- For `k = 0` the bound is `2`.
    rw [hm, Nat.cast_zero, neg_zero, zero_mul, zero_div, exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  set k : ℝ := (Fintype.card m : ℝ)
  have hk : 0 < k := Nat.cast_pos.2 hm
  set S : Ω → ℝ := fun ω ↦ (R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)
  set v := x ⬝ᵥ x
  have hS := hasLaw_mulVec_dotProduct_self x hind hlaw
  -- The probability that `S` lies in a measurable set `T` is `χ²ₖ` of `{z | v * z ∈ T}`.
  have hprob (p : ℝ → Prop) (hp : MeasurableSet {s | p s}) :
      μ.real {ω | p (S ω)} = (chiSquaredMeasure k).real {z | p (v * z)} := by
    rw [hS.measureReal_eq hp, map_measureReal_apply (measurable_const_mul v) hp,
      preimage_ofPred_eq]
  have hup : μ.real {ω | v * ((1 + ε) * k) ≤ S ω} ≤ exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
    rw [hprob _ measurableSet_Ici]
    simp_rw [mul_le_mul_iff_of_pos_left hv]
    exact chiSquared_tail_upper_jl hε
  have hlow : μ.real {ω | S ω < v * ((1 - ε) * k)} ≤ exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
    rw [hprob _ measurableSet_Iio]
    simp_rw [mul_lt_mul_iff_of_pos_left hv]
    exact chiSquared_tail_lower_jl hε
  -- The deviation event lies in the union of the two tails.
  have hsub : {ω | ε * v < |k⁻¹ * S ω - v|} ⊆
      {ω | v * ((1 + ε) * k) ≤ S ω} ∪ {ω | S ω < v * ((1 - ε) * k)} := by
    intro ω hω
    have hkS : k * (k⁻¹ * S ω) = S ω := by field_simp
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_abs.1 hω.out with h | h
    · left
      nlinarith [mul_lt_mul_of_pos_left h hk]
    · right
      nlinarith [mul_lt_mul_of_pos_left h hk]
  calc μ.real {ω | ε * v < |k⁻¹ * S ω - v|}
      ≤ μ.real ({ω | v * ((1 + ε) * k) ≤ S ω} ∪ {ω | S ω < v * ((1 - ε) * k)}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hup hlow
    _ = 2 * exp (-k * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := (two_mul _).symm

end TauCeti.Probability
