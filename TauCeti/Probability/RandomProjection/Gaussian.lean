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
import TauCeti.Data.Matrix.DotProduct
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.RandomProjection.SubGaussian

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
* The distributional Johnson–Lindenstrauss lemma (`TauCeti.Probability.gaussian_jl_tail`): with
  `g(ε) = ε² / 2 - ε³ / 3`, for every `ε ≥ 0`,
  `P(|‖Rx‖² / k - ‖x‖²| > ε ‖x‖²) ≤ 2 exp (-k g(ε) / 2)`. This is the case of the standard
  Gaussian law in the lemma for sub-Gaussian entries, `TauCeti.Probability.subgaussian_jl_tail`.

Squared Euclidean norms are written `v ⬝ᵥ v`, matrices act on vectors by `Matrix.mulVec`, and rows
and columns may be indexed by arbitrary finite types, `k` being the number of rows. The
deviation event is strict, so it is empty for `x = 0`. For `k = 0` the sketch is `0` and the
bound is `2`. For `ε ≥ 3 / 2`, `g(ε) ≤ 0` and the bound is at least `2`.

## References

* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures and Algorithms 22 (2003), 60–65. Lemma 2.2 bounds the tails of the squared
  length of a random projection by optimised Chernoff bounds, and the proof of
  Theorem 2.1 on p. 62 uses the estimates `ε - log (1 + ε) ≥ g(ε)` and
  `-ε - log (1 - ε) ≥ ε² / 2`. Dasgupta and Gupta project
  onto a uniformly random subspace; here the projection is a Gaussian matrix, whose sketch has an
  exactly chi-squared squared length.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Matrix

namespace TauCeti.Probability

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
  have hx0 : 0 ≤ x ⬝ᵥ x := Matrix.dotProduct_self_nonneg x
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
  have hx0 : 0 ≤ x ⬝ᵥ x := Matrix.dotProduct_self_nonneg x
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

omit [IsProbabilityMeasure μ] in
/-- **The distributional Johnson–Lindenstrauss lemma for Gaussian matrices.** If the entries of a
random `k × d` matrix `R` are independent standard Gaussian variables, then for every vector `x`
and every `ε ≥ 0`, the squared length `‖Rx‖² / k` of the sketch `Rx / √k` differs from `‖x‖²` by
more than `ε ‖x‖²` with probability at most `2 exp (-k (ε² / 2 - ε³ / 3) / 2)`. -/
theorem gaussian_jl_tail (x : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hind : iIndepFun (fun (p : m × n) ω ↦ R ω p.1 p.2) μ)
    (hlaw : ∀ p : m × n, HasLaw (fun ω ↦ R ω p.1 p.2) (gaussianReal 0 1) μ) :
    μ.real {ω | ε * (x ⬝ᵥ x) <
        |(Fintype.card m : ℝ)⁻¹ * ((R ω *ᵥ x) ⬝ᵥ (R ω *ᵥ x)) - x ⬝ᵥ x|} ≤
      2 * exp (-(Fintype.card m : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) :=
  subgaussian_jl_tail_of_hasLaw x hε hind hlaw isJLEntryLaw_gaussianReal.hasSubgaussianMGF_id
    isJLEntryLaw_gaussianReal.integral_sq

end TauCeti.Probability
