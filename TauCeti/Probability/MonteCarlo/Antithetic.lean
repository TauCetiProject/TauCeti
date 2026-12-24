/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.ProductMeasure.Covariance

/-!
# Antithetic variates

Let `S` be a map that preserves the law `μ` of `X`, for instance the reflection of a symmetric law
in its centre. Antithetic sampling estimates `∫ f ∂μ` by averages of `(f X + f (S X)) / 2`, which
has the mean of `f X`. This file computes the variance of such a pair and shows that it is at most
`Var(f) / 2`, the variance of the mean of two independent evaluations of `f`, when `f` is monotone,
`S` is antitone and `X` has independent coordinates.

## Main results

* `ProbabilityTheory.variance_add_comp_div_two`: the variance of the pair is
  `(Var(f) + Cov(f, f ∘ S)) / 2`.
* `ProbabilityTheory.variance_add_comp_div_two_le_of_antitone`: under a product measure, for
  monotone `f` and antitone `S`, the variance of the pair is at most `Var(f) / 2`.
* `ProbabilityTheory.variance_finiteMean_antithetic_le`: the mean of `m` independent antithetic
  pairs has variance at most `Var(f) / (2 m)`, that of the mean of `2 m` independent evaluations
  of `f`.
* `ProbabilityTheory.variance_antithetic_le`: the bound for one pair, with `Cov(f, f ∘ S) ≤ 0`,
  when `S` acts on each coordinate by an antitone map that preserves the law of that coordinate.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8 (Variance reduction),
  §8.2 (Antithetics), (8.2) and (8.3), pp. 5–7; file `Ch-var-basic.pdf` at artowen.su.domains/mc.
* J. M. Hammersley and K. W. Morton, *A new Monte Carlo technique: antithetic variates*,
  Proc. Cambridge Philos. Soc. 52 (1956), 449–475.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **The variance of an antithetic pair** (Owen, (8.3)): if `S` preserves `μ`, then the variance of
`(f + f ∘ S) / 2` is `(Var(f) + Cov(f, f ∘ S)) / 2`. -/
theorem variance_add_comp_div_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → Ω} {f : Ω → ℝ} (hS : MeasurePreserving S μ μ)
    (hf : MemLp f 2 μ) :
    Var[fun x ↦ (f x + f (S x)) / 2; μ] = (Var[f; μ] + cov[f, fun x ↦ f (S x); μ]) / 2 := by
  have hfS : MemLp (fun x ↦ f (S x)) 2 μ := hf.comp_measurePreserving hS
  have hvar : Var[fun x ↦ f (S x); μ] = Var[f; μ] := by
    have h := variance_map (X := f) (Y := S) (μ := μ)
      (by rw [hS.map_eq]; exact hf.aemeasurable) hS.aemeasurable
    rw [hS.map_eq] at h
    exact h.symm
  simp only [div_eq_inv_mul]
  rw [variance_const_mul, variance_fun_add hf hfS, hvar]
  ring

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, Preorder (α i)] [∀ i, Std.Total (α := α i) (· ≤ ·)] (ν : ∀ i, Measure (α i))
  [∀ i, IsProbabilityMeasure (ν i)] {f : (∀ i, α i) → ℝ}

section Map

variable {S : (∀ i, α i) → ∀ i, α i}

/-- **Antithetic pairs reduce the variance**: for a square-integrable monotone function of
independent coordinates and an antitone map `S` that preserves the law, the variance of
`(f + f ∘ S) / 2` is at most `Var(f) / 2`, the variance of the mean of two independent copies. -/
theorem variance_add_comp_div_two_le_of_antitone (hS : Antitone S)
    (hSν : MeasurePreserving S (Measure.pi ν) (Measure.pi ν)) (hf : Monotone f)
    (hf2 : MemLp f 2 (Measure.pi ν)) :
    Var[fun x ↦ (f x + f (S x)) / 2; Measure.pi ν] ≤ Var[f; Measure.pi ν] / 2 := by
  have h : cov[f, fun x ↦ f (S x); Measure.pi ν] ≤ 0 :=
    covariance_nonpos_of_monotone_of_antitone ν hf (hf.comp_antitone hS)
      hf2.aestronglyMeasurable ((hf2.comp_measurePreserving hSν).integrable one_le_two)
  rw [variance_add_comp_div_two hSν hf2]
  linarith

/-- **The antithetic estimate** (Owen, (8.2) and (8.3)): the mean of `m` independent antithetic
pairs has variance at most `Var(f) / (2 m)`, the variance of the mean of `2 m` independent
evaluations of `f`. Here `m` is the number of elements of `κ`. -/
theorem variance_finiteMean_antithetic_le {κ : Type*} [Fintype κ] (hS : Antitone S)
    (hSν : MeasurePreserving S (Measure.pi ν) (Measure.pi ν)) (hf : Monotone f)
    (hf2 : MemLp f 2 (Measure.pi ν)) :
    Var[fun z : κ → ∀ i, α i ↦ TauCeti.finiteMean ℝ fun k ↦ (f (z k) + f (S (z k))) / 2;
      Measure.pi fun _ ↦ Measure.pi ν] ≤ Var[f; Measure.pi ν] / (2 * Fintype.card κ) := by
  have hmem : MemLp (fun x ↦ (f x + f (S x)) / 2) 2 (Measure.pi ν) := by
    simpa only [div_eq_inv_mul, Pi.add_apply, Function.comp_apply] using
      (hf2.add (hf2.comp_measurePreserving hSν)).const_mul 2⁻¹
  rw [TauCeti.variance_finiteMean_pi (f := fun x ↦ (f x + f (S x)) / 2) hmem, inv_mul_eq_div,
    ← div_div]
  gcongr
  exact variance_add_comp_div_two_le_of_antitone ν hS hSν hf hf2

end Map

/-- **Antithetic variates for monotone integrands** (Owen, §8.2): if each `T i` is antitone and
preserves `ν i`, a monotone square-integrable function `f` of independent coordinates is
nonpositively correlated with `x ↦ f (T i (x i))ᵢ`, and the variance of the average of the two is at
most `Var(f) / 2`. -/
theorem variance_antithetic_le {T : ∀ i, α i → α i} (hT : ∀ i, Antitone (T i))
    (hTν : ∀ i, MeasurePreserving (T i) (ν i) (ν i)) (hf : Monotone f)
    (hf2 : MemLp f 2 (Measure.pi ν)) :
    cov[f, fun x ↦ f fun i ↦ T i (x i); Measure.pi ν] ≤ 0 ∧
      Var[fun x ↦ (f x + f fun i ↦ T i (x i)) / 2; Measure.pi ν] ≤ Var[f; Measure.pi ν] / 2 := by
  have hS : Antitone fun (x : ∀ i, α i) i ↦ T i (x i) := fun _ _ h i ↦ hT i (h i)
  have hSν := measurePreserving_pi ν ν hTν
  exact ⟨covariance_nonpos_of_monotone_of_antitone ν hf (hf.comp_antitone hS)
      hf2.aestronglyMeasurable ((hf2.comp_measurePreserving hSν).integrable one_le_two),
    variance_add_comp_div_two_le_of_antitone ν hS hSν hf hf2⟩

end ProbabilityTheory
