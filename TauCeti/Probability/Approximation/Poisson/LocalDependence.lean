/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Integral.Bool
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Poisson approximation under local dependence

A family of indicators indexed by a finite type `ι` is described by its joint law, a probability
measure `ξ` on `ι → Bool`. This file bounds the total variation distance between the law of the
number of indicators that are `true` and the Poisson law with the same mean, by the Chen-Stein
method. The bound has the three terms `b₁`, `b₂` and `b₃′` of Arratia, Goldstein and Gordon, where
`b₃′` measures how far each indicator is from independent of the number of indicators outside its
neighbourhood that are `true`; no independence is assumed. Conditioning on all the indicators
outside the neighbourhood, instead of on their number, gives a larger term `b₃`, which is often
easier to compute. For dependency neighbourhoods, where each indicator is independent of those
outside its neighbourhood, both vanish.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`. At intensity `0` the factor `(1 - exp (-λ)) / λ` is Lean's `0`, and the bounds hold as
written there.

The number of occurrences `TauCeti.Probability.occurrences` and the intensity
`TauCeti.Probability.intensity` are in `TauCeti.Probability.Approximation.Poisson.ChenStein`.

## Main statements

* `TauCeti.Probability.abs_integral_stein_le_of_neighbourhoods`: the Chen-Stein estimate of
  Arratia, Goldstein and Gordon with the term `b₃′`, for a bounded test function with bounded
  increments.
* `TauCeti.Probability.tvDist_le_of_neighbourhoods_sum_compl`: the theorem of Arratia, Goldstein
  and Gordon with the term `b₃′`.
* `TauCeti.Probability.integral_abs_condExp_sum_compl_sub_le`: the inequality `b₃′ ≤ b₃`, for each
  index.
* `TauCeti.Probability.integral_abs_condExp_sub_eq_of_ae_eq` and
  `TauCeti.Probability.integral_abs_condExp_sub_eq_zero_of_ae_eq_const`: the summand of `b₃` for an
  indicator that is almost surely equal to one outside its neighbourhood, and the summand of `b₃` or
  `b₃′` when the conditioning variable is almost surely constant.
* `TauCeti.Probability.tvDist_le_of_neighbourhoods`: the theorem with the term `b₃`.
* `TauCeti.Probability.tvDist_le_of_dependencyNeighbourhoods`: the local dependence theorem of
  Arratia, Goldstein and Gordon, with `b₃ = 0`.
* `TauCeti.Probability.tvDist_poissonBinomialMeasure_le`: the bound of Barbour and Hall for
  independent indicators, `2 (1 - e^(-λ)) / λ · ∑ pᵢ²`.
* `TauCeti.Probability.two_mul_one_sub_exp_neg_div_mul_sum_sq_lt`: unless every `pᵢ` is `0`, this is
  smaller than the bound of Le Cam, `2 ∑ pᵢ²`.
* `TauCeti.Probability.tvDist_binomial_poissonMeasure_mul_le`: the bound of Barbour and Hall for
  binomial laws, `2 p (1 - e^(-n p))`.

## Implementation notes

For `A ⊆ ℕ` and the Stein solution `f = TauCeti.Probability.poissonSteinSolution λ A`, the
difference `P(W ∈ A) - Po(λ)(A)` is `E[λ f(W + 1) - W f(W)]`. With `Wᵢ` the count without the
`i`-th indicator and `Vᵢ` the count outside `N i`, each summand of this expectation splits as
`pᵢ (f(W + 1) - f(Wᵢ + 1)) + (pᵢ - xᵢ) (f(Wᵢ + 1) - f(Vᵢ + 1)) + (pᵢ - xᵢ) f(Vᵢ + 1)`. The
Lipschitz bound on `f` bounds the first two terms. The last term has the mean of
`(pᵢ - E[xᵢ | Vᵢ]) f(Vᵢ + 1)`, and the size bound `|f| ≤ min(1, λ^(-1/2))` gives the term `b₃′`.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1.
* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorems 4.6 and 4.7.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The pointwise form of the Chen-Stein decomposition for one index `i ∈ N`. With `W` the count,
`Wᵢ` the count without `i` and `V` the count outside `N`, the summand
`p f(W + 1) - xᵢ f(W)` is `G + (p - xᵢ) f(V + 1)`, where
`G = p (f(W + 1) - f(Wᵢ + 1)) + (p - xᵢ) (f(Wᵢ + 1) - f(V + 1))` is bounded by the Lipschitz
constant `D` of `f`. -/
private theorem exists_stein_decomposition [DecidableEq ι] {N : Finset ι} {i : ι} (hi : i ∈ N)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) {p : ℝ}
    (hp : 0 ≤ p) (x : ι → Bool) :
    ∃ G : ℝ, p * f (occurrences x + 1) - (x i).toNat * f (occurrences x) =
        G + (p - (x i).toNat) * f (occurrences (fun j ↦ if j ∈ N then false else x j) + 1) ∧
      |G| ≤ D * (p * (x i).toNat +
        ∑ j ∈ N.erase i, (p * (x j).toNat + (x i).toNat * (x j).toNat)) := by
  have hW := occurrences_ite_add_sum_toNat {i} x
  rw [Finset.sum_singleton] at hW
  have hV := occurrences_ite_add_sum_toNat N x
  rw [← Finset.add_sum_erase N _ hi] at hV
  set W := occurrences x
  set Wi := occurrences fun j ↦ if j ∈ ({i} : Finset ι) then false else x j
  set V := occurrences fun j ↦ if j ∈ N then false else x j
  have hcomp : ((x i).toNat : ℝ) * f W = (x i).toNat * f (Wi + 1) := by
    cases h : x i
    · simp
    · rw [h, Bool.toNat_true] at hW
      rw [← hW]
  have hWV : (Wi : ℝ) = V + ∑ j ∈ N.erase i, ((x j).toNat : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (hW.trans hV.symm)
    push_cast at this
    linarith
  have h1 := hf (W + 1) (Wi + 1)
  rw [show ((W + 1 : ℕ) : ℝ) - (Wi + 1 : ℕ) = (x i).toNat by rw [← hW]; push_cast; ring,
    Nat.abs_cast] at h1
  have h2 := hf (Wi + 1) (V + 1)
  rw [show ((Wi + 1 : ℕ) : ℝ) - (V + 1 : ℕ) = ∑ j ∈ N.erase i, ((x j).toNat : ℝ) by
    push_cast; linarith,
    abs_of_nonneg (a := ∑ j ∈ N.erase i, ((x j).toNat : ℝ))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)] at h2
  have : (0 : ℝ) ≤ (x i).toNat := Nat.cast_nonneg _
  have hpe : |p - (x i).toNat| ≤ p + (x i).toNat := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨p * (f (W + 1) - f (Wi + 1)) + (p - (x i).toNat) * (f (Wi + 1) - f (V + 1)),
    by rw [hcomp]; ring, ?_⟩
  calc _ ≤ |p * (f (W + 1) - f (Wi + 1))| + |(p - (x i).toNat) * (f (Wi + 1) - f (V + 1))| :=
        abs_add_le _ _
    _ ≤ p * (D * (x i).toNat) + (p + (x i).toNat) * (D * ∑ j ∈ N.erase i, ((x j).toNat : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hp)
        (mul_le_mul hpe h2 (abs_nonneg _) (by linarith))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- The Chen-Stein bound for one index `i ∈ N`, for a function `f` with Lipschitz constant `D`, up
to the mean of `(pᵢ - xᵢ) f(V + 1)`, where `V` is the count outside `N`. -/
private theorem abs_integral_stein_summand_le [DecidableEq ι] {ξ : Measure (ι → Bool)}
    [IsFiniteMeasure ξ] {N : Finset ι} {i : ι} (hi : i ∈ N)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) -
        (x i).toNat * f (occurrences x)) ∂ξ| ≤
      D * (ξ.real {x | x i = true} ^ 2 + ∑ j ∈ N.erase i,
        (ξ.real {x | x i = true} * ξ.real {x | x j = true} +
          ξ.real {x | x i = true ∧ x j = true})) +
      |∫ x, (ξ.real {x | x i = true} - (x i).toNat) *
        f (occurrences (fun j ↦ if j ∈ N then false else x j) + 1) ∂ξ| := by
  choose G hG hGb using fun x ↦ exists_stein_decomposition hi hf measureReal_nonneg x
  rw [integral_congr_ae (.of_forall hG), integral_add .of_finite .of_finite]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine abs_integral_le_integral_abs.trans ((integral_mono .of_finite .of_finite hGb).trans_eq ?_)
  have hm (j : ι) : AEMeasurable (fun x : ι → Bool ↦ x j) ξ := (measurable_pi_apply j).aemeasurable
  have hsum : ∀ j, ∫ x, (ξ.real {x | x i = true} * ((x j).toNat : ℝ) +
      (x i).toNat * (x j).toNat) ∂ξ = ξ.real {x | x i = true} * ξ.real {x | x j = true} +
        ξ.real {x | x i = true ∧ x j = true} := fun j ↦ by
    rw [integral_add .of_finite .of_finite, integral_const_mul, (hm j).integral_toNat,
      (hm i).integral_toNat_mul_toNat (hm j)]
  rw [integral_const_mul, integral_add .of_finite .of_finite, integral_const_mul,
    (hm i).integral_toNat, integral_finsetSum _ fun _ _ ↦ .of_finite]
  simp only [hsum, sq]

/-- The Chen-Stein bound for neighbourhoods, for a function `f` with Lipschitz constant `D`, up to
the means of `(pᵢ - xᵢ) f(Vᵢ + 1)`, where `Vᵢ` is the count outside `N i`:
`|E[λ f(W + 1) - W f(W)]| ≤ D (b₁ + b₂) + ∑ᵢ |E[(pᵢ - xᵢ) f(Vᵢ + 1)]|`. -/
private theorem abs_integral_stein_le_add [DecidableEq ι] {ξ : Measure (ι → Bool)}
    [IsFiniteMeasure ξ] {N : ι → Finset ι} (hN : ∀ i, i ∈ N i)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ| ≤
      D * (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
        ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) +
      ∑ i, |∫ x, (ξ.real {x | x i = true} - (x i).toNat) *
        f (occurrences (fun j ↦ if j ∈ N i then false else x j) + 1) ∂ξ| := by
  refine (abs_integral_stein_le_sum fun i ↦ abs_integral_stein_summand_le (hN i) hf).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (hN i), Finset.sum_add_distrib, sq]
  ring

/-- Without independence, the mean of `(pᵢ - xᵢ) g(V)`, for `V` the count outside `N` and `|g| ≤ M`,
is at most `M` times the mean distance between `pᵢ` and the conditional expectation of `xᵢ` given
`V`. -/
private theorem abs_integral_sub_toNat_mul_le [DecidableEq ι] {ξ : Measure (ι → Bool)}
    [IsFiniteMeasure ξ] {N : Finset ι} {i : ι} {g : ℕ → ℝ} {M : ℝ}
    (hg : ∀ n, |g n| ≤ M) :
    |∫ x, (ξ.real {x | x i = true} - (x i).toNat) *
        g (occurrences fun j ↦ if j ∈ N then false else x j) ∂ξ| ≤
      M * ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
        MeasurableSpace.comap (fun x : ι → Bool ↦ ∑ j ∈ Nᶜ, (x j).toNat) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ := by
  set V := fun x : ι → Bool ↦ ∑ j ∈ Nᶜ, (x j).toNat
  have hV (x : ι → Bool) : occurrences (fun j ↦ if j ∈ N then false else x j) = V x := by
    have h₁ := occurrences_ite_add_sum_toNat N x
    have h₂ := Finset.sum_compl_add_sum N fun j ↦ (x j).toNat
    rw [← occurrences_eq_sum_toNat] at h₂
    exact Nat.add_right_cancel (h₁.trans h₂.symm)
  simp only [hV]
  have hG : Measurable[MeasurableSpace.comap V inferInstance] fun x ↦ g (V x) :=
    (measurable_of_countable g).comp (comap_measurable V)
  have h0 := TauCeti.MeasureTheory.integral_mul_sub_condExp (μ := ξ)
    (measurable_of_finite V).comap_le hG.aestronglyMeasurable
    (g := fun x ↦ ((x i).toNat : ℝ)) .of_finite
  have heq : ∫ x, (ξ.real {x | x i = true} - (x i).toNat) * g (V x) ∂ξ =
      ∫ x, g (V x) * (ξ.real {x | x i = true} -
        ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap V inferInstance] x) ∂ξ := by
    rw [← sub_zero (∫ x, g (V x) * _ ∂ξ), ← h0, ← integral_sub .of_finite .of_finite]
    congr 1
    funext x
    ring
  rw [heq, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun x ↦ ?_)
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)

/-- Conditioning on the number of indicators outside `N` that are `true`, instead of on all the
indicators outside `N`, does not increase the mean distance between the conditional expectation of
`f` and a constant `c`. For `f` the `i`-th indicator and `c` its probability, the two sides are
the `i`-th summands of the terms `b₃′` and `b₃` of Arratia, Goldstein and Gordon, so
`b₃′ ≤ b₃`. -/
theorem integral_abs_condExp_sum_compl_sub_le [DecidableEq ι] (ξ : Measure (ι → Bool))
    [IsFiniteMeasure ξ] (N : Finset ι) (f : (ι → Bool) → ℝ) (c : ℝ) :
    ∫ x, |ξ[f | MeasurableSpace.comap (fun x : ι → Bool ↦ ∑ j ∈ Nᶜ, (x j).toNat)
        inferInstance] x - c| ∂ξ ≤
      ∫ x, |ξ[f | MeasurableSpace.comap (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j)
        inferInstance] x - c| ∂ξ := by
  -- The count is a function of the indicators outside `N`.
  have hle : MeasurableSpace.comap (fun x : ι → Bool ↦ ∑ j ∈ Nᶜ, (x j).toNat) inferInstance ≤
      MeasurableSpace.comap (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) inferInstance := by
    refine Measurable.comap_le ?_
    convert (measurable_of_finite fun y : {j // j ∉ N} → Bool ↦ ∑ j, (y j).toNat).comp
      (comap_measurable fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) using 1
    funext x
    exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_compl) _
  exact TauCeti.MeasureTheory.integral_norm_condExp_sub_mono hle
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.val).comap_le f
    aestronglyMeasurable_const

omit [Fintype ι] in
/-- If the `i`-th indicator is almost surely determined by the σ-algebra `m`, the mean distance
between its conditional expectation given `m` and its probability `p` is `2 p (1 - p)`. -/
theorem integral_abs_condExp_sub_eq_of_aestronglyMeasurable {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ] {m : MeasurableSpace (ι → Bool)} (hm : m ≤ MeasurableSpace.pi) {i : ι}
    (hi : AEStronglyMeasurable[m] (fun x : ι → Bool ↦ ((x i).toNat : ℝ)) ξ) :
    ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | m] x - ξ.real {x | x i = true}| ∂ξ =
      2 * ξ.real {x | x i = true} * (1 - ξ.real {x | x i = true}) := by
  have h : AEMeasurable (fun x : ι → Bool ↦ x i) ξ := (measurable_pi_apply i).aemeasurable
  rw [integral_congr_ae ((condExp_of_aestronglyMeasurable' hm hi h.integrable_toNat).mono
    fun x hx ↦ congrArg (fun t ↦ |t - ξ.real {x | x i = true}|) hx),
    h.integral_abs_toNat_sub_measureReal, mul_assoc]

omit [Fintype ι] in
/-- If the `i`-th indicator is almost surely equal to an indicator outside `N`, the mean distance
between its conditional expectation given the indicators outside `N` and its probability `p` is
`2 p (1 - p)`. For `N` the neighbourhood of `i`, this is the `i`-th summand of the term `b₃` of
Arratia, Goldstein and Gordon. -/
theorem integral_abs_condExp_sub_eq_of_ae_eq {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    {N : Finset ι} {i j : ι} (hj : j ∉ N) (hij : ∀ᵐ x ∂ξ, x i = x j) :
    ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap
      (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) inferInstance] x -
        ξ.real {x | x i = true}| ∂ξ =
      2 * ξ.real {x | x i = true} * (1 - ξ.real {x | x i = true}) := by
  refine integral_abs_condExp_sub_eq_of_aestronglyMeasurable
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.val).comap_le ?_
  exact ⟨fun x ↦ ((x j).toNat : ℝ),
    ((measurable_of_finite fun b : Bool ↦ (b.toNat : ℝ)).comp <|
      (measurable_pi_apply (⟨j, hj⟩ : {j // j ∉ N})).comp
        (comap_measurable fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j)).stronglyMeasurable,
    hij.mono fun x hx ↦ congrArg (fun b : Bool ↦ (b.toNat : ℝ)) hx⟩

omit [Fintype ι] in
/-- The conditional expectation of an indicator given an almost surely constant random element `V`
is almost surely its probability, so their mean distance is `0`. -/
theorem integral_abs_condExp_sub_eq_zero_of_ae_eq_const {β : Type*} [MeasurableSpace β]
    {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ] {V : (ι → Bool) → β} (hV : Measurable V)
    {c : β} (hc : ∀ᵐ x ∂ξ, V x = c) (i : ι) :
    ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap V inferInstance] x -
      ξ.real {x | x i = true}| ∂ξ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [TauCeti.MeasureTheory.condExp_comap_ae_eq_average_of_ae_eq_const hV hc
    fun x ↦ ((x i).toNat : ℝ)] with x hx
  have hi : AEMeasurable (fun x : ι → Bool ↦ x i) ξ := (measurable_pi_apply i).aemeasurable
  simp [hx, average_eq_integral, hi.integral_toNat]

/-- **The Chen-Stein estimate of Arratia, Goldstein and Gordon** with the term `b₃′`, for a test
function `f` with Lipschitz constant `D` and `|f(n + 1)| ≤ M` for every `n`. Let `ξ` be the law of a
family of indicators and let each `i` lie in its neighbourhood `N i`, with no independence
assumed. With `W` the number of occurrences, `λ` the intensity, `pᵢ = P(xᵢ = true)`,
`b₁ = ∑ᵢ ∑_{j ∈ N i} pᵢ pⱼ`, `b₂ = ∑ᵢ ∑_{j ∈ N i, j ≠ i} P(xᵢ = xⱼ = true)` and
`b₃′ = ∑ᵢ E|E[xᵢ | Vᵢ] - pᵢ|`, where `Vᵢ = ∑_{j ∉ N i} xⱼ` is the count outside `N i`,

`|E[λ f(W + 1) - W f(W)]| ≤ D (b₁ + b₂) + M b₃′`.

Applied to the solutions of the Stein equation of the Poisson law, this bounds the distance
between the law of `W` and `Po(λ)`. The estimate holds for every finite measure `ξ`, with
expectations read as integrals. -/
theorem abs_integral_stein_le_of_neighbourhoods [DecidableEq ι] (ξ : Measure (ι → Bool))
    [IsFiniteMeasure ξ] (N : ι → Finset ι) (hN : ∀ i, i ∈ N i) {f : ℕ → ℝ} {D M : ℝ}
    (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) (hM : ∀ n : ℕ, |f (n + 1)| ≤ M) :
    |∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ| ≤
      D * (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
        ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) +
      M * ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
        MeasurableSpace.comap (fun x : ι → Bool ↦ ∑ j ∈ (N i)ᶜ, (x j).toNat) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ := by
  refine (abs_integral_stein_le_add hN hf).trans (add_le_add_right ?_ _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ abs_integral_sub_toNat_mul_le (g := fun n ↦ f (n + 1)) hM

/-- **The theorem of Arratia, Goldstein and Gordon**. Let `ξ` be the law of a family of indicators
and let each `i` lie in its neighbourhood `N i`, with no independence assumed. With `λ` the
intensity, `pᵢ = P(xᵢ = true)`, `b₁ = ∑ᵢ ∑_{j ∈ N i} pᵢ pⱼ`,
`b₂ = ∑ᵢ ∑_{j ∈ N i, j ≠ i} P(xᵢ = xⱼ = true)` and `b₃′ = ∑ᵢ E|E[xᵢ | Vᵢ] - pᵢ|`, where
`Vᵢ = ∑_{j ∉ N i} xⱼ` is the count outside `N i`, the law of the number of occurrences is within
`2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, λ^(-1/2)) · b₃′)` of `Po(λ)`. -/
theorem tvDist_le_of_neighbourhoods_sum_compl [DecidableEq ι] (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] (N : ι → Finset ι) (hN : ∀ i, i ∈ N i) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ *
          (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
            ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) +
        min 1 ((intensity ξ : ℝ) ^ (-(1 / 2 : ℝ))) *
          ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
            MeasurableSpace.comap (fun x : ι → Bool ↦ ∑ j ∈ (N i)ᶜ, (x j).toNat) inferInstance] x -
              ξ.real {x | x i = true}| ∂ξ) := by
  refine tvDist_le_of_integral_stein_le ξ fun A ↦ (le_abs_self _).trans ?_
  exact abs_integral_stein_le_of_neighbourhoods ξ N hN
    (abs_poissonSteinSolution_sub_le (intensity ξ) A)
    fun n ↦ abs_poissonSteinSolution_le (intensity ξ) A (n + 1)

/-- **The theorem of Arratia, Goldstein and Gordon** with the term `b₃`. This is
`TauCeti.Probability.tvDist_le_of_neighbourhoods_sum_compl` with `b₃′` replaced by the larger
`b₃ = ∑ᵢ E|E[xᵢ | 𝓕ᵢ] - pᵢ|`, where `𝓕ᵢ` is the σ-algebra generated by all the indicators outside
`N i`: the law of the number of occurrences is within
`2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, λ^(-1/2)) · b₃)` of `Po(λ)`. -/
theorem tvDist_le_of_neighbourhoods [DecidableEq ι] (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] (N : ι → Finset ι) (hN : ∀ i, i ∈ N i) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ *
          (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
            ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) +
        min 1 ((intensity ξ : ℝ) ^ (-(1 / 2 : ℝ))) *
          ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
            MeasurableSpace.comap (fun (x : ι → Bool) (j : {j // j ∉ N i}) ↦ x j) inferInstance] x -
              ξ.real {x | x i = true}| ∂ξ) := by
  refine (tvDist_le_of_neighbourhoods_sum_compl ξ N hN).trans ?_
  gcongr _ * (_ + _ * ∑ i, ?_) with i
  exact integral_abs_condExp_sum_compl_sub_le ξ (N i) _ _

/-- **The local dependence theorem of Arratia, Goldstein and Gordon**, for dependency
neighbourhoods. Let `ξ` be the law of a family of indicators and let each `i` lie in its
neighbourhood `N i`, with the `i`-th indicator independent of the indicators outside `N i`. With
`λ` the intensity, `b₁ = ∑ᵢ ∑_{j ∈ N i} pᵢ pⱼ` and `b₂ = ∑ᵢ ∑_{j ∈ N i, j ≠ i} P(xᵢ = xⱼ = true)`,
the law of the number of occurrences is within `2 (1 - e^(-λ)) / λ · (b₁ + b₂)` of `Po(λ)`. This is
`TauCeti.Probability.tvDist_le_of_neighbourhoods` with `b₃ = 0`. -/
theorem tvDist_le_of_dependencyNeighbourhoods [DecidableEq ι] (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] (N : ι → Finset ι) (hN : ∀ i, i ∈ N i)
    (hind : ∀ i, IndepFun (fun x : ι → Bool ↦ x i)
      (fun (x : ι → Bool) (j : {j // j ∉ N i}) ↦ x j) ξ) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) *
        (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
          ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) := by
  have hb₃ : ∀ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) |
      MeasurableSpace.comap (fun (x : ι → Bool) (j : {j // j ∉ N i}) ↦ x j) inferInstance] x -
        ξ.real {x | x i = true}| ∂ξ = 0 := fun i ↦ by
    have hcond := condExp_indep_eq (μ := ξ) (measurable_pi_apply i).comap_le
      (Measurable.of_eval fun j : {j // j ∉ N i} ↦ measurable_pi_apply j.val).comap_le
      ((measurable_of_finite fun b : Bool ↦ (b.toNat : ℝ)).comp
        (comap_measurable fun x : ι → Bool ↦ x i)).stronglyMeasurable
      ((IndepFun_iff_Indep _ _ _).1 (hind i))
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcond] with x hx
    have hi : AEMeasurable (fun x : ι → Bool ↦ x i) ξ := (measurable_pi_apply i).aemeasurable
    simp only [Function.comp_def, hi.integral_toNat] at hx
    simp [hx]
  simpa only [hb₃, Finset.sum_const_zero, mul_zero, add_zero, mul_assoc] using
    tvDist_le_of_neighbourhoods ξ N hN

/-- **The bound of Barbour and Hall** for independent indicators: the Poisson-binomial law with
success probabilities `p i` and the Poisson law with the same mean `λ = ∑ p i` are within
`2 (1 - e^(-λ)) / λ · ∑ (p i)²`. This is the local dependence theorem with `N i = {i}`. -/
theorem tvDist_poissonBinomialMeasure_le (p : ι → unitInterval) :
    tvDist (poissonBinomialMeasure p) (poissonMeasure (∑ i, unitInterval.toNNReal (p i))) ≤
      2 * ((1 - Real.exp (-((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ))) /
          ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ)) * ∑ i, ((p i : ℝ)) ^ 2 := by
  classical
  set ξ : Measure (ι → Bool) := Measure.pi fun i ↦ bernoulliMeasure true false (p i)
  have hp : ∀ i, ξ.real {x | x i = true} = p i := fun i ↦ by
    rw [show {x : ι → Bool | x i = true} = Function.eval i ⁻¹' ({true} : Set Bool) by
      ext; simp,
      (measurePreserving_eval _ i).measureReal_preimage
        (measurableSet_singleton _).nullMeasurableSet,
      bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp
  have hlaw : ξ.map occurrences = poissonBinomialMeasure p := by
    have h := hasLaw_card_filter_mem_pi (fun i ↦ bernoulliMeasure true false (p i))
      (s := fun _ ↦ {true}) fun _ ↦ (measurableSet_singleton _).nullMeasurableSet
    have hocc : (occurrences : (ι → Bool) → ℕ) =
        fun x ↦ (Finset.univ.filter fun i ↦ x i ∈ ({true} : Set Bool)).card := by
      funext x
      simp [occurrences_def]
    rw [hocc, h.map_eq]
    congr 1
    funext i
    apply Subtype.ext
    simp
  have hint : intensity ξ = ∑ i, unitInterval.toNNReal (p i) := by
    rw [intensity_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp]
    ext
    simp [unitInterval.nonneg]
  have hind : ∀ i, IndepFun (fun x : ι → Bool ↦ x i)
      (fun (x : ι → Bool) (j : {j // j ∉ ({i} : Finset ι)}) ↦ x j) ξ := fun i ↦ by
    have h := (iIndepFun_pi (μ := fun i ↦ bernoulliMeasure true false (p i))
      (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun_finset {i} {i}ᶜ
      disjoint_compl_right fun _ ↦ measurable_of_finite _
    simpa only [Function.comp_def, id_eq, Subtype.coe_mk] using
      h.comp (φ := fun y : ({i} : Finset ι) → Bool ↦ y ⟨i, Finset.mem_singleton_self i⟩)
        (ψ := fun (y : ({i}ᶜ : Finset ι) → Bool) (j : {j // j ∉ ({i} : Finset ι)}) ↦
          y ⟨j.val, Finset.mem_compl.2 j.property⟩)
        (measurable_of_finite _) (measurable_of_finite _)
  have key := tvDist_le_of_dependencyNeighbourhoods ξ (fun i ↦ {i})
    (fun i ↦ Finset.mem_singleton_self i) hind
  rw [hlaw, hint] at key
  simpa [hp, sq] using key

/-- **The bound of Barbour and Hall is smaller than the bound of Le Cam**
(`TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`), unless every success
probability is `0`. -/
theorem two_mul_one_sub_exp_neg_div_mul_sum_sq_lt {p : ι → unitInterval} {i : ι} (hi : p i ≠ 0) :
    2 * ((1 - Real.exp (-((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ))) /
        ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ)) * ∑ i, (p i : ℝ) ^ 2 <
      2 * ∑ i, (p i : ℝ) ^ 2 := by
  have hpos : 0 < (p i : ℝ) := unitInterval.pos_iff_ne_zero.2 hi
  have hsq : 0 < ∑ i, (p i : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
  have hlam : 0 < ((∑ i, unitInterval.toNNReal (p i) : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_sum, unitInterval.coe_toNNReal]
    exact Finset.sum_pos' (fun j _ ↦ unitInterval.nonneg (p j)) ⟨i, Finset.mem_univ i, hpos⟩
  have hfac := (div_lt_one hlam).2 <| sub_lt_comm.1 <| Real.one_sub_lt_exp_neg hlam.ne'
  nlinarith

/-- **The bound of Barbour and Hall for binomial laws.** The total variation distance between
`Bin(n, p)` and the Poisson law with the same mean `n p` is at most `2 p (1 - e^(-n p))`. -/
theorem tvDist_binomial_poissonMeasure_mul_le (n : ℕ) (p : unitInterval) :
    tvDist (binomial n p) (poissonMeasure (n * unitInterval.toNNReal p)) ≤
      2 * (p * (1 - Real.exp (-(n * (p : ℝ))))) := by
  have h := tvDist_poissonBinomialMeasure_le fun _ : Fin n ↦ p
  simp only [poissonBinomialMeasure_const, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, unitInterval.coe_toNNReal] at h
  refine h.trans_eq ?_
  rcases eq_or_ne (n * (p : ℝ)) 0 with h0 | h0
  · simp [h0]
  · have hn := left_ne_zero_of_mul h0
    have hp := right_ne_zero_of_mul h0
    field_simp

end TauCeti.Probability
