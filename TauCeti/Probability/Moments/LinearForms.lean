/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Second moments of linear forms in independent entries

The second moment of a linear form in independent centred square-integrable variables is the sum of
their second moments weighted by the squared absolute values of the coefficients. This file states
the consequences for random matrices and arrays; the entries need no further moments.

* For a real random matrix `A` with independent entries, the linear form `Aᵢ ⬝ᵥ x` of a row with
  centred square-integrable entries has second moment `∑ⱼ xⱼ² E[Aᵢⱼ²]`.
* Let the entries of a real or complex array be independent within each column, and let the entries
  of each row `i` have a common centred square-integrable law `νᵢ`. Then the form with coefficients
  `aᵢ` in the conjugated entries of a column has the same law for every column, with second moment
  `∑ᵢ ‖aᵢ‖² ∫ ‖z‖² dνᵢ(z)`.

## Main results

* `ProbabilityTheory.iIndepFun.integral_matrix_dotProduct_sq`: the second moment of a linear form
  of a row of a random matrix with independent entries.
* `TauCeti.exists_hasLaw_sum_star_mul`: the common law, in all columns, of a linear combination of
  finitely many conjugated rows, and its second moment.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- If the entries of a random matrix are independent and those of row `i` are centered and
square-integrable, then the second moment of a linear form `A_i ⬝ᵥ x` of row `i` is
`∑ j, x j ^ 2 * E[A_ij²]`. -/
theorem ProbabilityTheory.iIndepFun.integral_matrix_dotProduct_sq {Ω m n : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype n] {A : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun ij : m × n ↦ fun ω ↦ A ω ij.1 ij.2) P) (i : m)
    (hL2 : ∀ j, MemLp (fun ω ↦ A ω i j) 2 P) (hmean : ∀ j, ∫ ω, A ω i j ∂P = 0)
    (x : n → ℝ) :
    ∫ ω, (A ω i ⬝ᵥ x) ^ 2 ∂P = ∑ j, x j ^ 2 * ∫ ω, A ω i j ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  simp only [dotProduct, mul_comm (A _ _ _) (x _)]
  exact TauCeti.integral_sq_sum_mul_of_pairwise_indepFun (fun j _ ↦ hL2 j) (fun j _ ↦ hmean j)
    (fun _ _ _ _ hjk ↦ (hindep.precomp (g := fun j : n ↦ (i, j))
      fun _ _ h ↦ congrArg Prod.snd h).indepFun hjk) x

/-- Let `s` be a finite set of rows of an array `X`. Let the entries in these rows be independent
within each column, and let those of the row `i ∈ s` have a common centred square-integrable law
`ν i`. Then the linear combination `∑ i ∈ s, star (X (i, j)) * a i` of the conjugated rows has the
same law in every column `j`, with second moment `∑ i ∈ s, ‖a i‖ ^ 2 * ∫ z, ‖z‖ ^ 2 ∂ν i`. -/
theorem TauCeti.exists_hasLaw_sum_star_mul {Ω m n 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Nonempty n] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {X : m × n → Ω → 𝕜}
    {ν : m → Measure 𝕜} {s : Finset m}
    (hindep : ∀ j, iIndepFun (s.restrict fun i ↦ X (i, j)) P)
    (hX : ∀ i ∈ s, ∀ j, HasLaw (X (i, j)) (ν i) P) (hmean : ∀ i ∈ s, ∫ z, z ∂ν i = 0)
    (hL2 : ∀ i ∈ s, MemLp id 2 (ν i)) (a : m → 𝕜) :
    ∃ ν₀ : Measure 𝕜, (∀ j, HasLaw (fun ω ↦ ∑ i ∈ s, star (X (i, j) ω) * a i) ν₀ P) ∧
      ∫ z, ‖z‖ ^ 2 ∂ν₀ = ∑ i ∈ s, ‖a i‖ ^ 2 * ∫ z, ‖z‖ ^ 2 ∂ν i := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have : IsProbabilityMeasure P := (hindep j₀).isProbabilityMeasure
  have hstar : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  have hlaw (j : n) := iIndepFun.hasLaw_sum_mul (X := fun i ω ↦ star (X (i, j) ω)) (s := s)
    ((hindep j).comp (fun _ ↦ star) fun _ ↦ hstar)
    (fun i hi ↦ (hasLaw_map hstar.aemeasurable).fun_comp (hX i hi j)) a
  simp only [mul_comm (a _)] at hlaw
  refine ⟨_, hlaw, ?_⟩
  refine ((hlaw j₀).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).symm.trans <|
    (integral_norm_sum_star_mul_sq_of_pairwise_indepFun (Z := fun i ↦ X (i, j₀))
      (fun i hi ↦ (hX i hi j₀).memLp (hL2 i hi))
      (fun i hi ↦ (hX i hi j₀).integral_eq.trans (hmean i hi))
      (fun i hi k hk hik ↦ (hindep j₀).indepFun (i := ⟨i, hi⟩) (j := ⟨k, hk⟩)
        (Subtype.coe_ne_coe.1 hik)) a).trans ?_
  exact Finset.sum_congr rfl fun i hi ↦
    congrArg _ ((hX i hi j₀).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop))
