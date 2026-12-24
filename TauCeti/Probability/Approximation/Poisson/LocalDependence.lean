/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Poisson.Stein.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Poisson approximation under local dependence

A family of indicators indexed by a finite type `ι` is described by its joint law, a probability
measure `ξ` on `ι → Bool`. This file bounds the total variation distance between the law of the
number of indicators that are `true` and the Poisson law with the same mean, by the Chen-Stein
method for dependency neighbourhoods. The reduction of such a bound to the mean of the Poisson
Stein operator, and the expression of the count-weighted mean through the conditional laws given
each success, serve the coupling bounds as well.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`. At intensity `0` the factor `(1 - exp (-λ)) / λ` is Lean's `0`, and the bound holds as
written there.

## Main definitions

* `TauCeti.Probability.occurrences x`: the number of `i` with `x i = true`.
* `TauCeti.Probability.intensity ξ`: the sum over `i` of the probability that `x i = true`.

## Main statements

* `TauCeti.Probability.integral_occurrences`: the mean of `occurrences` under `ξ` is the
  intensity of `ξ`.
* `TauCeti.Probability.integral_occurrences_smul_eq_sum_integral_cond`: weighting `ξ` by the
  count is summing the conditional laws given each success, weighted by its probability.
* `TauCeti.Probability.map_occurrences_eq_dirac_zero`: at intensity `0`, the count is `0`
  almost surely.
* `TauCeti.Probability.tvDist_le_of_integral_stein_le`: a bound on the mean of the Poisson Stein
  operator `λ f(W + 1) - W f(W)` for every Stein solution `f` bounds the total variation distance
  of the count from the Poisson law.
* `TauCeti.Probability.tvDist_le_of_dependencyNeighbourhoods`: the local dependence theorem of
  Arratia, Goldstein and Gordon, with `b₃ = 0`.
* `TauCeti.Probability.tvDist_poissonBinomialMeasure_le`: the bound of Barbour and Hall for
  independent indicators, `2 (1 - e^(-λ)) / λ · ∑ pᵢ²`.

## Implementation notes

For `A ⊆ ℕ` and the Stein solution `f = TauCeti.Probability.poissonSteinSolution λ A`, the
difference `ξ(W ∈ A) - Po(λ)(A)` is `E[λ f(W + 1) - W f(W)]`. With `Wᵢ` the count without the
`i`-th indicator and `Vᵢ` the count outside `N i`, each summand of this expectation splits as
`pᵢ (f(W + 1) - f(Wᵢ + 1)) + (pᵢ - xᵢ) (f(Wᵢ + 1) - f(Vᵢ + 1)) + (pᵢ - xᵢ) f(Vᵢ + 1)`. The last
term has mean `0` by the independence, and the Lipschitz bound
`TauCeti.Probability.abs_poissonSteinSolution_sub_le` bounds the other two.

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

/-- The number of indicators of `x : ι → Bool` that are `true`. -/
def occurrences (x : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- The intensity of a law `ξ` of a family of indicators: the sum over `i` of the probability
that the `i`-th indicator is `true`. It is the mean of `occurrences` under `ξ`
(`TauCeti.Probability.integral_occurrences`). -/
noncomputable def intensity (ξ : Measure (ι → Bool)) : ℝ≥0 :=
  ∑ i, (ξ.real {x | x i = true}).toNNReal

/-- The defining formula of `occurrences`. -/
theorem occurrences_def (x : ι → Bool) :
    occurrences x = (Finset.univ.filter fun i ↦ x i = true).card :=
  (rfl)

/-- The defining formula of `intensity`. -/
theorem intensity_def (ξ : Measure (ι → Bool)) :
    intensity ξ = ∑ i, (ξ.real {x | x i = true}).toNNReal :=
  (rfl)

/-- The number of occurrences is the sum of the indicators. -/
theorem occurrences_eq_sum_toNat (x : ι → Bool) : occurrences x = ∑ i, (x i).toNat := by
  rw [occurrences_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by cases x i <;> rfl

/-- Setting the indicators in `s` to `false` lowers the count by the number of indicators in `s`
that are `true`. -/
theorem occurrences_ite_add_sum_toNat [DecidableEq ι] (s : Finset ι) (x : ι → Bool) :
    occurrences (fun j ↦ if j ∈ s then false else x j) + ∑ j ∈ s, (x j).toNat =
      occurrences x := by
  rw [occurrences_eq_sum_toNat, occurrences_eq_sum_toNat, ← Fintype.sum_ite_mem s,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s <;> simp [hj]

/-- The intensity as a real number is the sum of the probabilities of the indicators. -/
theorem coe_intensity (ξ : Measure (ι → Bool)) :
    (intensity ξ : ℝ) = ∑ i, ξ.real {x | x i = true} := by
  simp [intensity_def, Real.coe_toNNReal _ measureReal_nonneg]

omit [Fintype ι] in
/-- The mean of an indicator is its probability. -/
theorem integral_toNat_apply (ξ : Measure (ι → Bool)) (i : ι) :
    ∫ x, ((x i).toNat : ℝ) ∂ξ = ξ.real {x | x i = true} := by
  rw [← integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
  congr 1
  funext x
  cases h : x i <;> simp [h]

omit [Fintype ι] in
/-- The mean of the product of two indicators is the probability that both are `true`. -/
theorem integral_toNat_mul_toNat_apply (ξ : Measure (ι → Bool)) (i j : ι) :
    ∫ x, ((x i).toNat : ℝ) * (x j).toNat ∂ξ = ξ.real {x | x i = true ∧ x j = true} := by
  rw [Set.ofPred_and, ← integral_indicator_one
    ((measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const))]
  congr 1
  funext x
  cases h : x i <;> cases h' : x j <;> simp [h, h']

/-- The mean of the number of occurrences is the intensity. -/
theorem integral_occurrences (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] :
    ∫ x, (occurrences x : ℝ) ∂ξ = intensity ξ := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite, coe_intensity]
  exact Finset.sum_congr rfl fun i _ ↦ integral_toNat_apply ξ i

/-- Weighting a finite measure by the number of occurrences amounts to summing over the
conditional laws given each success, weighted by the mass of that success:
`E[W g] = ∑ᵢ pᵢ E[g | xᵢ = true]`. -/
theorem integral_occurrences_smul_eq_sum_integral_cond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Measure (ι → Bool)) [IsFiniteMeasure ξ] (g : (ι → Bool) → E) :
    ∫ x, (occurrences x : ℝ) • g x ∂ξ =
      ∑ i, ξ.real {x | x i = true} • ∫ x, g x ∂ξ[|{x | x i = true}] := by
  simp_rw [occurrences_eq_sum_toNat, Nat.cast_sum, Finset.sum_smul]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ξ.toNNReal_smul_integral_cond_eq_setIntegral {x | x i = true} g (measure_ne_top _ _)
  rw [NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h
  rw [h, ← integral_indicator (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  cases hx : x i <;> simp [hx]

/-- At intensity `0`, no indicator is `true` almost surely, so the law of the number of
occurrences is the Dirac mass at `0`. -/
theorem map_occurrences_eq_dirac_zero {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    (h : intensity ξ = 0) : ξ.map occurrences = Measure.dirac 0 := by
  have hp : ∀ i, ξ {x | x i = true} = 0 := fun i ↦ by
    have hi := Finset.sum_eq_zero_iff.1 ((intensity_def ξ).symm.trans h) i (Finset.mem_univ i)
    rw [Real.toNNReal_eq_zero] at hi
    exact (measureReal_eq_zero_iff).1 (le_antisymm hi measureReal_nonneg)
  have hae : ∀ᵐ x ∂ξ, occurrences x = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦ measure_eq_zero_iff_ae_notMem.1 (hp i)] with x hx
    rw [occurrences_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ hx i
  rw [Measure.map_congr (g := fun _ ↦ 0) hae, Measure.map_const, measure_univ, one_smul]

/-- **The Chen-Stein reduction** for counts of indicators. If at positive intensity `λ` the
mean of the Poisson Stein operator `λ f(W + 1) - W f(W)` is at most
`(1 - e^(-λ)) / λ · b` for the Stein solution `f` of every event, then the law of the count is
within `2 (1 - e^(-λ)) / λ · b` of `Po(λ)`. At intensity `0` both sides are `0`. -/
theorem tvDist_le_of_integral_stein_le (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
    {b : ℝ} (hstein : 0 < intensity ξ → ∀ A : Set ℕ,
      ∫ x, ((intensity ξ : ℝ) * poissonSteinSolution (intensity ξ) A (occurrences x + 1) -
        occurrences x * poissonSteinSolution (intensity ξ) A (occurrences x)) ∂ξ ≤
          (1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ * b) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) * b := by
  rcases eq_zero_or_pos (intensity ξ) with h0 | hr
  · simp [map_occurrences_eq_dirac_zero h0, h0, poissonMeasure_zero]
  rw [mul_assoc]
  refine (tvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
  have h := hstein hr A
  simp_rw [poissonSteinSolution_stein hr, ← Set.indicator_comp_right, Pi.one_comp] at h
  rw [integral_sub .of_finite .of_finite, integral_indicator_one (hA.preimage
    (measurable_of_finite _)), integral_const, probReal_univ, one_smul] at h
  rw [map_measureReal_apply (measurable_of_finite _) hA, add_comm]
  exact sub_le_iff_le_add.mp h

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

/-- Under the independence of the `i`-th indicator from the indicators outside `N`, the mean of
the `i`-th indicator times a function of the count outside `N` is the product of the two means. -/
private theorem integral_toNat_mul_eq_mul_integral [DecidableEq ι] {ξ : Measure (ι → Bool)}
    {N : Finset ι} {i : ι}
    (hind : IndepFun (fun x : ι → Bool ↦ x i) (fun (x : ι → Bool) (j : {j // j ∉ N}) ↦ x j) ξ)
    (g : ℕ → ℝ) :
    ∫ x, ((x i).toNat : ℝ) * g (occurrences fun j ↦ if j ∈ N then false else x j) ∂ξ =
      ξ.real {x | x i = true} * ∫ x, g (occurrences fun j ↦ if j ∈ N then false else x j) ∂ξ := by
  have h := (hind.comp (φ := fun b : Bool ↦ (b.toNat : ℝ))
    (ψ := fun y : {j // j ∉ N} → Bool ↦
      g (occurrences fun j ↦ if hj : j ∈ N then false else y ⟨j, hj⟩))
    (measurable_of_finite _) (measurable_of_finite _)).integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
  simpa only [Function.comp_def, Subtype.coe_mk, dite_eq_ite, integral_toNat_apply] using h

/-- The Chen-Stein bound for one index `i`, for a function `f` with Lipschitz constant `D`, when
the `i`-th indicator is independent of the indicators outside `insert i N`. -/
private theorem abs_integral_stein_summand_le [DecidableEq ι] {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ] {N : Finset ι} {i : ι}
    (hind : IndepFun (fun x : ι → Bool ↦ x i)
      (fun (x : ι → Bool) (j : {j // j ∉ insert i N}) ↦ x j) ξ)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) -
        (x i).toNat * f (occurrences x)) ∂ξ| ≤
      D * (ξ.real {x | x i = true} ^ 2 + ∑ j ∈ N.erase i,
        (ξ.real {x | x i = true} * ξ.real {x | x j = true} +
          ξ.real {x | x i = true ∧ x j = true})) := by
  choose G hG hGb using fun x ↦
    exists_stein_decomposition (Finset.mem_insert_self i N) hf measureReal_nonneg x
  rw [Finset.erase_insert_eq_erase] at hGb
  have h1 := integral_toNat_mul_eq_mul_integral hind fun n ↦ f (n + 1)
  beta_reduce at h1
  have h0 : ∫ x, (ξ.real {x | x i = true} - (x i).toNat) *
      f (occurrences (fun j ↦ if j ∈ insert i N then false else x j) + 1) ∂ξ = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub .of_finite .of_finite, integral_const_mul, h1, sub_self]
  rw [integral_congr_ae (.of_forall hG), integral_add .of_finite .of_finite, h0, add_zero]
  refine abs_integral_le_integral_abs.trans ((integral_mono .of_finite .of_finite hGb).trans_eq ?_)
  have hsum : ∀ j, ∫ x, (ξ.real {x | x i = true} * ((x j).toNat : ℝ) +
      (x i).toNat * (x j).toNat) ∂ξ = ξ.real {x | x i = true} * ξ.real {x | x j = true} +
        ξ.real {x | x i = true ∧ x j = true} := fun j ↦ by
    rw [integral_add .of_finite .of_finite, integral_const_mul, integral_toNat_apply,
      integral_toNat_mul_toNat_apply]
  rw [integral_const_mul, integral_add .of_finite .of_finite, integral_const_mul,
    integral_toNat_apply, integral_finsetSum _ fun _ _ ↦ .of_finite]
  simp only [hsum, sq]

/-- The Chen-Stein bound for dependency neighbourhoods, for a function `f` with Lipschitz
constant `D`: `|E[λ f(W + 1) - W f(W)]| ≤ D (b₁ + b₂)`. -/
private theorem abs_integral_stein_le [DecidableEq ι] {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ] {N : ι → Finset ι} (hN : ∀ i, i ∈ N i)
    (hind : ∀ i, IndepFun (fun x : ι → Bool ↦ x i)
      (fun (x : ι → Bool) (j : {j // j ∉ N i}) ↦ x j) ξ)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ| ≤
      D * (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
        ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) := by
  have hpt : ∀ x : ι → Bool, (intensity ξ : ℝ) * f (occurrences x + 1) -
      occurrences x * f (occurrences x) = ∑ i, (ξ.real {x | x i = true} *
        f (occurrences x + 1) - (x i).toNat * f (occurrences x)) := fun x ↦ by
    have hc : (occurrences x : ℝ) = ∑ i, ((x i).toNat : ℝ) := by
      rw [occurrences_eq_sum_toNat, Nat.cast_sum]
    rw [coe_intensity, hc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [integral_congr_ae (.of_forall hpt), integral_finsetSum _ fun _ _ ↦ .of_finite]
  have hsum := fun i ↦ abs_integral_stein_summand_le (N := N i)
    (by rw [Finset.insert_eq_of_mem (hN i)]; exact hind i) hf
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hsum i).trans_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (hN i), Finset.sum_add_distrib, sq]
  ring

/-- **The local dependence theorem of Arratia, Goldstein and Gordon**, for dependency
neighbourhoods. Let `ξ` be the law of a family of indicators and let each `i` lie in its
neighbourhood `N i`, with the `i`-th indicator independent of the indicators outside `N i`. With
`λ` the intensity, `b₁ = ∑ᵢ ∑_{j ∈ N i} pᵢ pⱼ` and `b₂ = ∑ᵢ ∑_{j ∈ N i, j ≠ i} P(xᵢ = xⱼ = true)`,
the law of the number of occurrences is within `2 (1 - e^(-λ)) / λ · (b₁ + b₂)` of `Po(λ)`. -/
theorem tvDist_le_of_dependencyNeighbourhoods [DecidableEq ι] (ξ : Measure (ι → Bool))
    [IsProbabilityMeasure ξ] (N : ι → Finset ι) (hN : ∀ i, i ∈ N i)
    (hind : ∀ i, IndepFun (fun x : ι → Bool ↦ x i)
      (fun (x : ι → Bool) (j : {j // j ∉ N i}) ↦ x j) ξ) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) *
        (∑ i, ∑ j ∈ N i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
          ∑ i, ∑ j ∈ (N i).erase i, ξ.real {x | x i = true ∧ x j = true}) :=
  tvDist_le_of_integral_stein_le ξ fun _ A ↦ (le_abs_self _).trans
    (abs_integral_stein_le hN hind (abs_poissonSteinSolution_sub_le (intensity ξ) A))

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

end TauCeti.Probability
