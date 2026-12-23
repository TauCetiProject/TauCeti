/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Bochner.Gaussian.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import TauCeti.Analysis.Bochner.Gaussian.Measure
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Gaussian, Laplace and inverse multiquadric kernels

On `ℝᵈ`, written `EuclideanSpace ℝ (Fin d)`, this file defines three translation-invariant
kernels of kernel methods in statistics and machine learning:

* the Gaussian kernel `gaussianKernel σ x y = exp (-‖x - y‖² / (2σ²))`;
* the Laplace kernel `laplaceKernel σ x y = exp (-‖x - y‖ / σ)`;
* the inverse multiquadric kernel `imqKernel c β x y = (c² + ‖x - y‖²) ^ (-β)`.

In the parameter ranges of the literature, `σ ≠ 0` for the Gaussian kernel, `σ > 0` for the
Laplace kernel, and `c ≠ 0` and `β > 0` for the inverse multiquadric kernel, all three are scale
mixtures `∫ exp (-t ‖x - y‖²) dρ(t)` of Gaussians, which is how one proves that they are positive
semidefinite and characteristic (Wendland, Theorems 7.13–7.15). This file does not prove these
facts for the Laplace and inverse multiquadric kernels. It proves the positive semidefiniteness of
the Gaussian kernel, for every `σ`, as the real part of the complex Gaussian kernel of
`TauCeti.posSemidef_cexp_neg_mul_sq_norm`, its strict positive definiteness for `σ ≠ 0`, from
`TauCeti.posDef_exp_neg_mul_sq_norm`, and records the elementary properties of all three kernels.
It also proves that the Gaussian kernels `exp (-c ‖x - y‖²)` with `c > 0` are characteristic, on
every second-countable real inner product space and not only on `ℝᵈ`: their mean embeddings are
injective on finite Borel measures (`TauCeti.kernelMeanEmbedding_exp_neg_mul_sq_norm_inj`).
Finally, for `σ ≠ 0` the Gaussian kernel is universal on every compact set `K ⊆ ℝᵈ`
(`TauCeti.isUniversalKernel_gaussianKernel`): with `a = σ⁻²` and `g(x) = exp (-‖x‖² / (2σ²))`,
expanding `exp (a ⟪x, y⟫)` into its power series and `⟪x, y⟫ᵏ` into monomials writes the kernel
as `⟪Φ x, Φ y⟫` for a continuous feature map `Φ` into `ℓ²`, whose coordinates are the multiples
`g(x) √(aᵏ / k!) ∏ⱼ x_(w j)` of `g` times the monomials. By the Stone–Weierstrass theorem the
monomials span a dense subspace of `C(K, ℝ)`, and so do `g` times the monomials, since `g` does not
vanish; so the functions `y ↦ ⟪u, Φ y⟫` are dense, and
`TauCeti.isUniversalKernel_inner_of_dense` applies.

The definitions accept every parameter value, and outside these ranges they are other kernels.
For `σ = 0`, `x / 0 = 0` makes the Gaussian and Laplace kernels the constant kernel `1`. For
`β = 0` the inverse multiquadric kernel is the constant kernel `1`. For `d ≥ 1` the following are
not positive semidefinite: the Laplace kernel `exp (‖x - y‖ / |σ|)` for `σ < 0`; the multiquadric
kernel `(c² + ‖x - y‖²) ^ |β|`, which is `imqKernel c β` for `β < 0`; and `imqKernel 0 β` for
`β > 0`, which vanishes on the diagonal.

## Main definitions

* `TauCeti.gaussianKernel`, `TauCeti.laplaceKernel`, `TauCeti.imqKernel`: the three kernels.

## Main results

* `TauCeti.posSemidef_gaussianKernel`: the Gaussian kernel is positive semidefinite.
* `TauCeti.posDef_gaussianKernel`: for `σ ≠ 0` the Gaussian kernel is strictly positive definite.
* `TauCeti.isUniversalKernel_gaussianKernel`: for `σ ≠ 0` the Gaussian kernel is universal on
  every compact subset of `ℝᵈ`.
* `TauCeti.integrable_kolmogorovFeature_exp_neg_mul_sq_norm` and
  `TauCeti.kernelMeanEmbedding_exp_neg_mul_sq_norm_inj` give integrability and injectivity of
  Gaussian mean embeddings for finite measures on second-countable real inner product spaces.
* `TauCeti.gaussianKernel_self`, `TauCeti.laplaceKernel_self`, `TauCeti.imqKernel_self`: the
  values on the diagonal.
* `TauCeti.gaussianKernel_comm`, `TauCeti.laplaceKernel_comm`, `TauCeti.imqKernel_comm`: the
  kernels are symmetric.
* `TauCeti.gaussianKernel_pos`, `TauCeti.gaussianKernel_le_one`, `TauCeti.laplaceKernel_pos`,
  `TauCeti.laplaceKernel_le_one`, `TauCeti.imqKernel_pos`: bounds on the values.
* `TauCeti.continuous_gaussianKernel`, `TauCeti.continuous_laplaceKernel`,
  `TauCeti.continuous_imqKernel`: the kernels are jointly continuous.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press (2005), Theorem 6.10,
  p. 74, and Theorems 7.13–7.15, pp. 93–95.
* I. Steinwart, *On the influence of the kernel on the consistency of support vector machines*,
  J. Mach. Learn. Res. 2 (2001), 67–93, Example 1, p. 76, for the universality of the Gaussian
  kernel.
* I. Steinwart, D. Hush and C. Scovel, *An explicit description of the reproducing kernel Hilbert
  spaces of Gaussian RBF kernels*, IEEE Trans. Inform. Theory 52 (2006), 4635–4643, for the power
  series feature expansion of the Gaussian kernel.
-/

public section

namespace TauCeti

variable {d : ℕ}

/-! ### The Gaussian kernel -/

/-- The Gaussian kernel `exp (-‖x - y‖² / (2σ²))` on `ℝᵈ` with bandwidth `σ`. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- The defining formula of `gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- The Gaussian kernel is `exp (-t ‖x - y‖²)` at the scale `t = (2σ²)⁻¹`. -/
theorem gaussianKernel_eq_exp_neg_mul (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-((2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ 2)) := by
  rw [gaussianKernel_def, neg_div, div_eq_inv_mul]

/-- The Gaussian kernel is `1` on the diagonal. -/
@[simp]
theorem gaussianKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : gaussianKernel σ x x = 1 := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel is symmetric. -/
theorem gaussianKernel_comm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]

/-- The Gaussian kernel is positive. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- The Gaussian kernel is at most `1`. -/
theorem gaussianKernel_le_one (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y ≤ 1 := by
  rw [gaussianKernel_eq_exp_neg_mul, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The Gaussian kernel is jointly continuous. -/
theorem continuous_gaussianKernel (σ : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ p.1 p.2 := by
  simp only [gaussianKernel_def]
  fun_prop

/-- **The Gaussian kernel is positive semidefinite** (Wendland, Theorem 6.10). For `σ = 0` it is
the constant kernel `1`. -/
theorem posSemidef_gaussianKernel (σ : ℝ) : Matrix.PosSemidef (gaussianKernel (d := d) σ) := by
  have h := posSemidef_exp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2))
  refine (congrArg Matrix.PosSemidef ?_).mp h
  ext x y
  exact (gaussianKernel_eq_exp_neg_mul σ x y).symm

/-- **The Gaussian kernel is strictly positive definite** for `σ ≠ 0` (Wendland, Theorem 6.10).
For `σ = 0` it is the constant kernel `1`, which is not strictly positive definite for `d ≥ 1`. -/
theorem posDef_gaussianKernel {σ : ℝ} (hσ : σ ≠ 0) : Matrix.PosDef (gaussianKernel (d := d) σ) := by
  simpa only [← gaussianKernel_eq_exp_neg_mul] using posDef_exp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (inv_pos.2 (by positivity : (0 : ℝ) < 2 * σ ^ 2))

section MeanEmbedding

open MeasureTheory

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [SecondCountableTopology E] {c : ℝ}

/-- For `c ≥ 0`, the canonical feature map of `exp (-c ‖x - y‖²)` is integrable for every
finite measure. -/
theorem integrable_kolmogorovFeature_exp_neg_mul_sq_norm [OpensMeasurableSpace E]
    (hc : 0 ≤ c) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (posSemidef_exp_neg_mul_sq_norm (V := E) hc).kolmogorovFeature μ :=
  Matrix.PosSemidef.integrable_kolmogorovFeature_of_le _ (by fun_prop) (C := 1) (by simp) μ

/-- For `c > 0`, the Gaussian kernel `exp (-c ‖x - y‖²)` has an injective mean embedding on
finite Borel measures. -/
theorem kernelMeanEmbedding_exp_neg_mul_sq_norm_inj [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hc : 0 < c) :
    (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).kernelMeanEmbedding μ =
      (posSemidef_exp_neg_mul_sq_norm (V := E) hc.le).kernelMeanEmbedding ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  refine Measure.ext_of_integral_exp_neg_mul_norm_sub_sq_eq hc (.of_forall fun x ↦ ?_)
  rw [← Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _
      (integrable_kolmogorovFeature_exp_neg_mul_sq_norm hc.le μ), h,
    Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _
      (integrable_kolmogorovFeature_exp_neg_mul_sq_norm hc.le ν)]

end MeanEmbedding

section Universal

/-! ### Universality of the Gaussian kernel

With `a = σ⁻²` and `g(x) = exp (-‖x‖² / (2σ²))`, the Gaussian kernel is
`g(x) g(y) exp (a ⟪x, y⟫) = ∑ₖ g(x) g(y) aᵏ ⟪x, y⟫ᵏ / k!`, and expanding `⟪x, y⟫ᵏ` into monomials
writes it as `⟪Φ x, Φ y⟫` for the feature map `Φ` into `ℓ²` indexed by the pairs `(k, w)` with
`w : Fin k → Fin d`, of coordinates `g(x) √(aᵏ / k!) ∏ⱼ x_(w j)`. -/

open scoped Nat

/-- The monomial features `g(x) √(aᵏ / k!) ∏ⱼ x_(w j)` of the Gaussian kernel, with `a = σ⁻²` and
`g(x) = exp (-‖x‖² / (2σ²))`. -/
private noncomputable def gaussianFeature (σ : ℝ) (i : Σ k : ℕ, Fin k → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) * √((σ ^ 2)⁻¹ ^ i.1 / i.1 !) * ∏ j, x (i.2 j)

/-- The products of the features of degree `k` sum to `g(x) g(y) (a ⟪x, y⟫)ᵏ / k!`. -/
private theorem sum_gaussianFeature_mul (σ : ℝ) (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ w : Fin k → Fin d, gaussianFeature σ ⟨k, w⟩ x * gaussianFeature σ ⟨k, w⟩ y =
      Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) *
        (((σ ^ 2)⁻¹ * inner ℝ x y) ^ k / k !) := by
  have hc : 0 ≤ (σ ^ 2)⁻¹ ^ k / k ! := by positivity
  have hxy : ∑ w : Fin k → Fin d, ∏ j, x (w j) * y (w j) = inner ℝ x y ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) i ↦ x i * y i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, PiLp.inner_apply]
    simp [mul_comm]
  have hw : ∀ w : Fin k → Fin d, gaussianFeature σ ⟨k, w⟩ x * gaussianFeature σ ⟨k, w⟩ y =
      Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)) *
        (√((σ ^ 2)⁻¹ ^ k / k !) * √((σ ^ 2)⁻¹ ^ k / k !)) * ∏ j, x (w j) * y (w j) := by
    intro w
    simp only [gaussianFeature, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun w _ ↦ hw w, ← Finset.mul_sum, hxy, Real.mul_self_sqrt hc]
  ring

/-- The products of the features sum, degree by degree, to the Gaussian kernel. -/
private theorem hasSum_sum_gaussianFeature_mul (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun k ↦ ∑ w : Fin k → Fin d, gaussianFeature σ ⟨k, w⟩ x * gaussianFeature σ ⟨k, w⟩ y)
      (gaussianKernel σ x y) := by
  simp_rw [sum_gaussianFeature_mul]
  convert (NormedSpace.expSeries_div_hasSum_exp ((σ ^ 2)⁻¹ * inner ℝ x y)).mul_left
    (Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) using 1
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, ← Real.exp_add, gaussianKernel_def, norm_sub_sq_real]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · congr 1
    field_simp
    ring

/-- The features of a point are square-summable. -/
private theorem memℓp_gaussianFeature (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Memℓp (fun i ↦ gaussianFeature σ i x) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [sq]
  refine (summable_sigma_of_nonneg fun i ↦ mul_self_nonneg _).2
    ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype] using (hasSum_sum_gaussianFeature_mul σ x x).summable

/-- The feature map of the Gaussian kernel, into `ℓ²` of the pairs `(k, w)` with
`w : Fin k → Fin d`. -/
private noncomputable def gaussianFeatureMap (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lp (fun _ : Σ k : ℕ, Fin k → Fin d ↦ ℝ) 2 :=
  ⟨fun i ↦ gaussianFeature σ i x, memℓp_gaussianFeature σ x⟩

/-- The coordinates of the feature map are the features. -/
private theorem gaussianFeatureMap_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Σ k : ℕ, Fin k → Fin d) : gaussianFeatureMap σ x i = gaussianFeature σ i x :=
  (rfl)

/-- The Gaussian kernel is the inner product of the features. -/
private theorem inner_gaussianFeatureMap (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gaussianFeatureMap σ x) (gaussianFeatureMap σ y) = gaussianKernel σ x y := by
  refine ((lp.hasSum_inner _ _).sigma fun k ↦ hasSum_fintype _).unique ?_
  convert hasSum_sum_gaussianFeature_mul σ x y using 3 with k w
  simp [gaussianFeatureMap_apply, mul_comm]

/-- The feature map of the Gaussian kernel is continuous: `‖Φ x - Φ y‖² = 2 - 2 k(x, y)`. -/
private theorem continuous_gaussianFeatureMap (σ : ℝ) :
    Continuous (gaussianFeatureMap (d := d) σ) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : ∀ x, ‖gaussianFeatureMap σ x - gaussianFeatureMap σ y‖ =
      √(2 - 2 * gaussianKernel σ x y) := by
    intro x
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_gaussianFeatureMap, inner_gaussianFeatureMap,
      inner_gaussianFeatureMap, gaussianKernel_self, gaussianKernel_self]
    ring_nf
  simp_rw [h]
  have hc : Continuous fun x ↦ √(2 - 2 * gaussianKernel σ x y) := by
    simp only [gaussianKernel_def]
    fun_prop
  simpa using hc.tendsto y

/-- On a compact set, `g` times every monomial in the coordinates is of the form
`y ↦ ⟪u, Φ y⟫`, since it is a multiple of a feature. -/
private theorem exists_inner_gaussianFeatureMap_eq_mul_prod {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (k : ℕ) (w : Fin k → Fin d) :
    ∃ u, ∀ y : K, inner ℝ u (gaussianFeatureMap σ (y : EuclideanSpace ℝ (Fin d))) =
      Real.exp (-‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * σ ^ 2)) *
        ∏ j, (y : EuclideanSpace ℝ (Fin d)) (w j) := by
  classical
  refine ⟨(√((σ ^ 2)⁻¹ ^ k / k !))⁻¹ • lp.single 2 ⟨k, w⟩ 1, fun y ↦ ?_⟩
  rw [real_inner_smul_left, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one,
    gaussianFeatureMap_apply, gaussianFeature]
  field_simp

/-- The coordinate functions `y ↦ y i` on a subset of `ℝᵈ`. -/
private noncomputable def coordOn (K : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) : C(K, ℝ) :=
  ⟨fun y ↦ (y : EuclideanSpace ℝ (Fin d)) i, by fun_prop⟩

/-- On a compact subset of `ℝᵈ`, the subalgebra generated by the coordinates is dense, by the
Stone–Weierstrass theorem. -/
private theorem dense_adjoin_coordOn {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K] :
    Dense (Algebra.adjoin ℝ (Set.range (coordOn K)) : Set C(K, ℝ)) := by
  refine Subalgebra.dense_iff_topologicalClosure_eq_top.2
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_)
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, (x : EuclideanSpace ℝ (Fin d)) i ≠ (y : EuclideanSpace ℝ (Fin d)) i := by
    by_contra! h
    exact hxy (Subtype.ext (PiLp.ext h))
  exact ⟨coordOn K i, ⟨coordOn K i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩

/-- The submonoid generated by the coordinates consists of the monomials `∏ⱼ y_(w j)`. -/
private theorem exists_eq_prod_coordOn {K : Set (EuclideanSpace ℝ (Fin d))} {m : C(K, ℝ)}
    (hm : m ∈ Submonoid.closure (Set.range (coordOn K))) :
    ∃ (k : ℕ) (w : Fin k → Fin d), m = ∏ j, coordOn K (w j) := by
  induction hm using Submonoid.closure_induction_left with
  | one => exact ⟨0, Fin.elim0, by simp⟩
  | mul_left x hx m _ ih =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨k, w, rfl⟩ := ih
    exact ⟨k + 1, Fin.cons i w, by simp [Fin.prod_univ_succ]⟩

/-- On a compact set, the functions `y ↦ ⟪u, Φ y⟫` are dense in the continuous functions. -/
private theorem dense_inner_gaussianFeatureMap {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K] :
    Dense {f : C(K, ℝ) | ∃ u, ⇑f = fun y : K ↦
      inner ℝ u (gaussianFeatureMap σ (y : EuclideanSpace ℝ (Fin d)))} := by
  -- These functions form a subspace `D`.
  let D : Submodule ℝ C(K, ℝ) :=
    { carrier := {f | ∃ u, ⇑f = fun y : K ↦
        inner ℝ u (gaussianFeatureMap σ (y : EuclideanSpace ℝ (Fin d)))}
      add_mem' := by
        rintro _ _ ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨u + v, by ext y; simp [hu, hv, inner_add_left]⟩
      zero_mem' := ⟨0, by ext y; simp⟩
      smul_mem' := by
        rintro c _ ⟨u, hu⟩
        exact ⟨c • u, by ext y; simp [hu, real_inner_smul_left]⟩ }
  let g : C(K, ℝ) := ⟨fun y ↦ Real.exp (-‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * σ ^ 2)),
    by fun_prop⟩
  -- Multiplication by `g` sends the subalgebra generated by the coordinates into `D`, as this
  -- subalgebra is spanned by the monomials.
  have hAD : ∀ f ∈ Algebra.adjoin ℝ (Set.range (coordOn K)), g * f ∈ D := by
    intro f hf
    have hf' : f ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range (coordOn K))) := hf
    rw [Algebra.adjoin_eq_span] at hf'
    clear hf
    induction hf' using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨k, w, rfl⟩ := exists_eq_prod_coordOn hm
      obtain ⟨u, hu⟩ := exists_inner_gaussianFeatureMap_eq_mul_prod hσ (K := K) k w
      exact ⟨u, by ext y; simp [g, coordOn, hu]⟩
    | zero => simp
    | add f f' _ _ hf hf' => simpa [mul_add] using D.add_mem hf hf'
    | smul c f _ hf => simpa [mul_smul_comm] using D.smul_mem c hf
  -- Multiplication by `g` is a continuous surjection, so the image of that subalgebra is dense.
  have hsurj : Function.Surjective (g * ·) := by
    intro f
    refine ⟨⟨fun y ↦ Real.exp (‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * σ ^ 2)),
      by fun_prop⟩ * f, ?_⟩
    ext y
    simp [g, ← mul_assoc, ← Real.exp_add, neg_div]
  refine (hsurj.denseRange.dense_image (continuous_const.mul continuous_id)
    dense_adjoin_coordOn).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hAD f hf

/-- **The Gaussian kernel is universal** on every compact subset of `ℝᵈ`, for `σ ≠ 0`: the
functions `y ↦ ∑ᵢ cᵢ exp (-‖xᵢ - y‖² / (2σ²))` with `xᵢ ∈ K` are dense in `C(K, ℝ)`. For `σ = 0`
it is the constant kernel `1`, which is not universal on two points. -/
theorem isUniversalKernel_gaussianKernel {σ : ℝ} (hσ : σ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IsUniversalKernel fun x y : K ↦ gaussianKernel σ (x : EuclideanSpace ℝ (Fin d)) y := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  simpa only [Function.comp_apply, inner_gaussianFeatureMap] using
    isUniversalKernel_inner_of_dense ((continuous_gaussianFeatureMap σ).comp continuous_subtypeVal)
      (dense_inner_gaussianFeatureMap (K := K) hσ)

end Universal

/-! ### The Laplace kernel -/

/-- The Laplace kernel `exp (-‖x - y‖ / σ)` on `ℝᵈ` with bandwidth `σ`. It is the Laplace kernel of
the literature for `σ > 0`; for `σ = 0` it is the constant `1`. -/
noncomputable def laplaceKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ / σ)

/-- The defining formula of `laplaceKernel`. -/
theorem laplaceKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ) := (rfl)

/-- The Laplace kernel is `1` on the diagonal. -/
@[simp]
theorem laplaceKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : laplaceKernel σ x x = 1 := by
  simp [laplaceKernel_def]

/-- The Laplace kernel is symmetric. -/
theorem laplaceKernel_comm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y = laplaceKernel σ y x := by
  rw [laplaceKernel_def, laplaceKernel_def, norm_sub_rev]

/-- The Laplace kernel is positive. -/
theorem laplaceKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 < laplaceKernel σ x y :=
  Real.exp_pos _

/-- For a nonnegative bandwidth, the Laplace kernel is at most `1`. -/
theorem laplaceKernel_le_one {σ : ℝ} (hσ : 0 ≤ σ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y ≤ 1 := by
  rw [laplaceKernel_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  positivity

/-- The Laplace kernel is jointly continuous. -/
theorem continuous_laplaceKernel (σ : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      laplaceKernel σ p.1 p.2 := by
  simp only [laplaceKernel_def]
  fun_prop

/-! ### The inverse multiquadric kernel -/

/-- The inverse multiquadric kernel `(c² + ‖x - y‖²) ^ (-β)` on `ℝᵈ`. It is the inverse
multiquadric kernel of the literature for `c ≠ 0` and `β > 0`; for `β < 0` it is the multiquadric
kernel, and for `β = 0` the constant `1`. -/
noncomputable def imqKernel (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c ^ 2 + ‖x - y‖ ^ 2) ^ (-β)

/-- The defining formula of `imqKernel`. -/
theorem imqKernel_def (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = (c ^ 2 + ‖x - y‖ ^ 2) ^ (-β) := (rfl)

/-- The inverse multiquadric kernel is `(c²) ^ (-β)` on the diagonal. -/
@[simp]
theorem imqKernel_self (c β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x x = (c ^ 2) ^ (-β) := by
  simp [imqKernel_def]

/-- The inverse multiquadric kernel is symmetric. -/
theorem imqKernel_comm (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = imqKernel c β y x := by
  rw [imqKernel_def, imqKernel_def, norm_sub_rev]

/-- For `c ≠ 0`, the inverse multiquadric kernel is positive. -/
theorem imqKernel_pos {c : ℝ} (hc : c ≠ 0) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < imqKernel c β x y :=
  Real.rpow_pos_of_pos (by positivity) _

/-- For `c ≠ 0`, the inverse multiquadric kernel is jointly continuous. -/
theorem continuous_imqKernel {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      imqKernel c β p.1 p.2 := by
  simp only [imqKernel_def]
  exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)

end TauCeti
