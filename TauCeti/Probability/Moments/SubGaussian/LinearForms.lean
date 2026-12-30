/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Linear forms of independent sub-Gaussian coordinates

For independent random variables `Xᵢ` with variance proxies `Kᵢ` and a deterministic vector `w`,
the dot product `X ⬝ᵥ w` has variance proxy `∑ᵢ ‖wᵢ‖₊² Kᵢ`. Consequently a random vector of
`EuclideanSpace ℝ ι` with independent coordinates of proxy `c` is a sub-Gaussian vector with
proxy `c`, and the dot products of independent real coordinates, or of the split real and
imaginary parts of independent directionally sub-Gaussian complex coordinates, satisfy the
exponential moment bound `exp (K r² ‖w‖² / 2)`. For independent real or complex `Zᵢ` and
coefficients `aᵢ`, the form `∑ᵢ star Zᵢ * aᵢ` has proxy `∑ᵢ ‖aᵢ‖₊² Kᵢ`.

If the entries of an array are independent within each column, and the entries of each row `i` have
a common centred square-integrable law `νᵢ`, then the form with coefficients `aᵢ` in the conjugated
entries of a column has the same law for every column. Its second moment is
`∑ᵢ ‖aᵢ‖² ∫ ‖z‖² dνᵢ(z)`.

## Main results

* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_dotProduct`: the variance proxy of a dot product
  of independent sub-Gaussian coordinates.
* `ProbabilityTheory.iIndepFun.isSubgaussianVector`: independent coordinates of proxy `c` form a
  sub-Gaussian vector (`TauCeti.IsSubgaussianVector`) with proxy `c`.
* `ProbabilityTheory.iIndepFun.integral_exp_mul_dotProduct_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_sum_elim_re_im_dotProduct_le`: exponential moment
  bounds for the real and the split complex dot products.
* `ProbabilityTheory.iIndepFun.isSubgaussianVector_sum_star_mul`: the variance proxy of a linear
  form in the conjugates of independent real or complex variables.
* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_matrix_dotProduct`,
  `ProbabilityTheory.iIndepFun.integral_matrix_dotProduct_sq`: for a random matrix with
  independent entries, the variance proxy of a unit linear form of a row and the second moment
  of a linear form of a row.
* `TauCeti.exists_hasLaw_sum_star_mul`: for an array with independent entries in each column and a
  common centred square-integrable law in each row, the common law of a linear combination of the
  conjugated rows in all columns, and its second moment.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §2.6 and §3.4.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Matrix

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

omit [Fintype ι] in
/-- For independent real or complex variables `Z i` that are sub-Gaussian with proxies `K i` for
`i ∈ s`, the form `∑ i ∈ s, star (Z i) * a i` has proxy `∑ i ∈ s, ‖a i‖₊ ^ 2 * K i`. -/
theorem isSubgaussianVector_sum_star_mul {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [OpensMeasurableSpace 𝕜] {Z : ι → Ω → 𝕜} (hindep : iIndepFun Z P) {K : ι → ℝ≥0}
    {s : Finset ι} (hZ : ∀ i ∈ s, TauCeti.IsSubgaussianVector (Z i) (K i) P) (a : ι → 𝕜) :
    TauCeti.IsSubgaussianVector (fun ω ↦ ∑ i ∈ s, star (Z i ω) * a i)
      (∑ i ∈ s, ‖a i‖₊ ^ 2 * K i) P := by
  refine TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 fun u ↦ ?_
  have h := HasSubgaussianMGF.sum_of_iIndepFun
    (hindep.comp (fun i z ↦ RCLike.re (star (star u * a i) * z)) fun i ↦
      Continuous.measurable (by fun_prop)) fun i hi ↦
        TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1 (hZ i hi) (star u * a i)
  convert h using 1
  · funext ω
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.conj_re]
    congr 1
    simp only [map_mul, star_mul, RCLike.star_def, RCLike.conj_conj]
    ring
  · simp only [Finset.mul_sum, nnNorm_mul, nnNorm_star, mul_pow, mul_assoc]

/-- The dot product of independent sub-Gaussian random variables with a deterministic vector `w`
is sub-Gaussian with variance proxy `∑ i, ‖w i‖₊ ^ 2 * K i`. -/
theorem hasSubgaussianMGF_dotProduct {X : ι → Ω → ℝ} (hindep : iIndepFun X P) {K : ι → ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) (K i) P) (w : ι → ℝ) :
    HasSubgaussianMGF (fun ω ↦ (fun i ↦ X i ω) ⬝ᵥ w) (∑ i, ‖w i‖₊ ^ 2 * K i) P := by
  simpa only [dotProduct, star_trivial] using TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF.1
    (hindep.isSubgaussianVector_sum_star_mul (s := Finset.univ)
      (fun i _ ↦ TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF.2 (hX i)) w)

/-- A random vector of `EuclideanSpace ℝ ι` with independent coordinates, each with variance
proxy `c`, is a sub-Gaussian vector (`TauCeti.IsSubgaussianVector`) with proxy `c`: the form
`⟪u, x⟫` has proxy `∑ i, ‖u i‖₊ ^ 2 * c = c * ‖u‖₊ ^ 2`. In particular every unit direction has
the same proxy `c` as the coordinates, so the coordinate bound passes to all linear forms. -/
theorem isSubgaussianVector {x : Ω → EuclideanSpace ℝ ι} {c : ℝ≥0}
    (hindep : iIndepFun (fun i ω ↦ x ω i) P) (hx : ∀ i, HasSubgaussianMGF (fun ω ↦ x ω i) c P) :
    TauCeti.IsSubgaussianVector x c P := by
  refine TauCeti.isSubgaussianVector_def.2 fun u ↦ ?_
  have hproxy : ∑ i, ‖u i‖₊ ^ 2 * c = c * ‖u‖₊ ^ 2 := by
    rw [← Finset.sum_mul, EuclideanSpace.nnNorm_eq]
    simp [mul_comm]
  rw [← hproxy]
  refine (hindep.hasSubgaussianMGF_dotProduct hx u).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Exponential moment bound for the dot product of independent `K`-sub-Gaussian random variables
with a deterministic vector `w`. -/
theorem integral_exp_mul_dotProduct_le {X : ι → Ω → ℝ} (hindep : iIndepFun X P) {K : ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) K P) (w : ι → ℝ) (r : ℝ) :
    Integrable (fun ω ↦ exp (r * ((fun i ↦ X i ω) ⬝ᵥ w))) P ∧
      ∫ ω, exp (r * ((fun i ↦ X i ω) ⬝ᵥ w)) ∂P ≤ exp ((K : ℝ) * r ^ 2 / 2 * ∑ i, w i ^ 2) := by
  have hsub := hindep.hasSubgaussianMGF_dotProduct hX w
  refine ⟨hsub.integrable_exp_mul r, ?_⟩; rw [← mgf]; refine (hsub.mgf_le r).trans_eq ?_
  congr 1
  simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_nnNorm_sq, ← Finset.sum_mul]; ring

/-- Exponential moment bound for the split-coordinate dot product of independent directionally
`K`-sub-Gaussian complex random variables with `w : ι ⊕ ι → ℝ`. -/
theorem integral_exp_mul_sum_elim_re_im_dotProduct_le {Z : ι → Ω → ℂ} (hindep : iIndepFun Z P)
    {K : ℝ≥0}
    (hZ : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * Z i ω).re) (‖u‖₊ ^ 2 * K) P)
    (w : ι ⊕ ι → ℝ) (r : ℝ) :
    Integrable (fun ω ↦ exp (r * (Sum.elim (fun i ↦ (Z i ω).re) (fun i ↦ (Z i ω).im) ⬝ᵥ w))) P ∧
      ∫ ω, exp (r * (Sum.elim (fun i ↦ (Z i ω).re) (fun i ↦ (Z i ω).im) ⬝ᵥ w)) ∂P ≤
        exp ((K : ℝ) * r ^ 2 / 2 * ∑ q, w q ^ 2) := by
  let u : ι → ℂ := fun i ↦ ⟨w (.inl i), w (.inr i)⟩
  have hdot (ω : Ω) : Sum.elim (fun i ↦ (Z i ω).re) (fun i ↦ (Z i ω).im) ⬝ᵥ w =
      RCLike.re (star (1 : ℂ) * ∑ i, star (Z i ω) * u i) := by
    simp [dotProduct, u, Finset.sum_add_distrib]
  have hsub := TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1
    (hindep.isSubgaussianVector_sum_star_mul (s := Finset.univ)
      (fun i _ ↦ TauCeti.isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 (hZ i)) u) 1
  simp only [← hdot, nnNorm_one, one_pow, one_mul] at hsub
  refine ⟨hsub.integrable_exp_mul r, ?_⟩; rw [← mgf]; refine (hsub.mgf_le r).trans_eq ?_
  congr 1; push_cast
  simp only [Complex.sq_norm, Complex.normSq_apply, u, Fintype.sum_sum_type, ← sq,
    Finset.sum_add_distrib, ← Finset.sum_mul]; ring

/-- If the entries of a random matrix are independent and those of row `i` have variance proxy
`c`, then every unit linear form of row `i` has variance proxy `c`. -/
theorem hasSubgaussianMGF_matrix_dotProduct
    {m n : Type*} [Fintype n] {A : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun ij : m × n ↦ fun ω ↦ A ω ij.1 ij.2) P) (i : m)
    {c : ℝ≥0} (hsub : ∀ j, HasSubgaussianMGF (fun ω ↦ A ω i j) c P)
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ x) c P := by
  have hproxy : ∑ j, ‖x j‖₊ ^ 2 * c = c := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs,
      sq_abs, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow, one_mul]
  simpa only [hproxy] using
    (hindep.precomp (g := fun j : n ↦ (i, j)) fun _ _ h ↦ congrArg Prod.snd h)
      |>.hasSubgaussianMGF_dotProduct hsub x

/-- If the entries of a random matrix are independent and those of row `i` are centered and
square-integrable, then the second moment of a linear form `A_i ⬝ᵥ x` of row `i` is
`∑ j, x j ^ 2 * E[A_ij²]`. -/
theorem integral_matrix_dotProduct_sq
    {m n : Type*} [Fintype n] {A : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun ij : m × n ↦ fun ω ↦ A ω ij.1 ij.2) P) (i : m)
    (hL2 : ∀ j, MemLp (fun ω ↦ A ω i j) 2 P) (hmean : ∀ j, ∫ ω, A ω i j ∂P = 0)
    (x : n → ℝ) :
    ∫ ω, (A ω i ⬝ᵥ x) ^ 2 ∂P = ∑ j, x j ^ 2 * ∫ ω, A ω i j ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  simp only [dotProduct, mul_comm (A _ _ _) (x _)]
  exact TauCeti.integral_sq_sum_mul_of_pairwise_indepFun (fun j _ ↦ hL2 j) (fun j _ ↦ hmean j)
    (fun _ _ _ _ hjk ↦ (hindep.precomp (g := fun j : n ↦ (i, j))
      fun _ _ h ↦ congrArg Prod.snd h).indepFun hjk) x

end ProbabilityTheory.iIndepFun

/-- Let the entries of an array `X` be independent within each column, and let the entries of the
row `i`, for `i ∈ s`, have a common centred square-integrable law `ν i`. Then the linear combination
`∑ i ∈ s, star (X (i, j)) * a i` of the conjugated rows has the same law in every column `j`, with
second moment `∑ i ∈ s, ‖a i‖ ^ 2 * ∫ z, ‖z‖ ^ 2 ∂ν i`. -/
theorem TauCeti.exists_hasLaw_sum_star_mul {Ω m n 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Nonempty n] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {X : m × n → Ω → 𝕜}
    {ν : m → Measure 𝕜} {s : Finset m} (hindep : ∀ j, iIndepFun (fun i ↦ X (i, j)) P)
    (hX : ∀ i ∈ s, ∀ j, HasLaw (X (i, j)) (ν i) P) (hmean : ∀ i ∈ s, ∫ z, z ∂ν i = 0)
    (hL2 : ∀ i ∈ s, MemLp id 2 (ν i)) (a : m → 𝕜) :
    ∃ ν₀ : Measure 𝕜, (∀ j, HasLaw (fun ω ↦ ∑ i ∈ s, star (X (i, j) ω) * a i) ν₀ P) ∧
      ∫ z, ‖z‖ ^ 2 ∂ν₀ = ∑ i ∈ s, ‖a i‖ ^ 2 * ∫ z, ‖z‖ ^ 2 ∂ν i := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have : IsProbabilityMeasure P := (hindep j₀).isProbabilityMeasure
  have hstar : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  have hlaw (j : n) := iIndepFun.hasLaw_sum_mul (X := fun i ω ↦ star (X (i, j) ω)) (s := s)
    (((hindep j).precomp Subtype.val_injective).comp (fun _ ↦ star) fun _ ↦ hstar)
    (fun i hi ↦ (hasLaw_map hstar.aemeasurable).fun_comp (hX i hi j)) a
  simp only [mul_comm (a _)] at hlaw
  refine ⟨_, hlaw, ?_⟩
  refine ((hlaw j₀).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).symm.trans <|
    (integral_norm_sum_star_mul_sq_of_pairwise_indepFun (Z := fun i ↦ X (i, j₀))
      (fun i hi ↦ (hX i hi j₀).memLp (hL2 i hi))
      (fun i hi ↦ (hX i hi j₀).integral_eq.trans (hmean i hi))
      (fun _ _ _ _ ↦ (hindep j₀).indepFun) a).trans ?_
  exact Finset.sum_congr rfl fun i hi ↦
    congrArg _ ((hX i hi j₀).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop))
