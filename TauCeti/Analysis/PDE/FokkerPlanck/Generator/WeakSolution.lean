/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Calculus.BumpFunction.Exhaustion
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.MemLpLoc.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Weak solutions of the resolvent equation of overdamped Langevin dynamics

Let `V` be a `C¹` potential on a finite-dimensional real inner product space `E` and `ν` the measure
with density `exp (-V)` with respect to a Haar measure. The generator of overdamped Langevin
dynamics, also called the Gibbs generator or the drift Laplacian, is `L v = Δ v - ⟪∇ V, ∇ v⟫`; it is
symmetric on `L²(ν)`. We show that a function `g ∈ L²(ν)` with `∫ (v - t L v) g dν = 0` for all
smooth compactly supported `v`, where `t ≥ 0`, vanishes almost everywhere. By duality this says that
`L`, defined on smooth compactly supported functions, is essentially self-adjoint; see
`TauCeti.Analysis.PDE.FokkerPlanck.Generator.DenseRange`.

## Main results

* `TauCeti.integral_sq_mul_sq_le_mul_integral_sq_norm_gradient_mul_sq`: **Caccioppoli's inequality**
  `∫ χ² g² dν ≤ 2 t ∫ ‖∇ χ‖² g² dν` for weak solutions `g` that are locally in `L²(ν)`.
* `TauCeti.ae_eq_zero_of_forall_integral_sub_laplacian_sub_inner_gradient_eq_zero`: weak solutions
  in `L²(ν)` vanish.

## Proof

The usual argument first shows that `g` has locally square-integrable weak derivatives, and then
tests the equation with `χ² g`. We avoid the regularity theorem. The function `w = exp (-V) g`
solves `w = t (Δ w + div (w ∇ V))` weakly. Its mollifications `W` are smooth and solve
`W = t (Δ W + div F)`, where `F` is the mollification of `w ∇ V`, and this equation can be tested
with `χ² exp (V) W`. The resulting energy estimate has a remainder with the factor `F - W ∇ V`,
which tends to zero in `L²` on compact sets because `∇ V` is continuous. In the limit this is
Caccioppoli's inequality, and cutoffs `χ` with small gradients that exhaust `E` give `g = 0`.

## References

* V. I. Bogachev, N. V. Krylov and M. Röckner, *Elliptic regularity and essential self-adjointness
  of Dirichlet operators on `ℝⁿ`*, Annali della Scuola Normale Superiore di Pisa, Classe di Scienze
  (4) 24 (1997), 451–461, for essential self-adjointness under weaker assumptions on `∇ V`.
* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods of Functional Analysis and Topology 22 (2016), 152–168.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Convolution ENNReal Gradient Laplacian RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V w η : E → ℝ} {t : ℝ} {ι : Type*} [Fintype ι]

/-- **The mollified equation.** If `w` solves `w = t (Δ w + div (w ∇ V))` weakly, then its
convolution `W = η ⋆ w` with a test function `η` solves `W = t (Δ W + ∑ᵢ ∂ᵢ Fᵢ)` pointwise, where
`Fᵢ = η ⋆ (∂ᵢ V w)`. -/
private theorem convolution_apply_eq_of_forall_integral_eq_zero (hV : ContDiff ℝ 1 V)
    (hw : LocallyIntegrable w μ)
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * w x ∂μ = 0)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (b : OrthonormalBasis ι ℝ E) (x : E) :
    (η ⋆[lsmul ℝ ℝ, μ] w) x = t * (Δ (η ⋆[lsmul ℝ ℝ, μ] w) x +
      ∑ i, fderiv ℝ (η ⋆[lsmul ℝ ℝ, μ] fun y ↦ fderiv ℝ V y (b i) * w y) x (b i)) := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by simp)
  have hF (i : ι) : LocallyIntegrable (fun y ↦ fderiv ℝ V y (b i) * w y) μ :=
    hw.continuous_smul ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hsub : Continuous fun y ↦ x - y := continuous_const.sub continuous_id
  -- The three convolutions, as integrals against the reflected translate of `η` about `x`.
  have h0 : (η ⋆[lsmul ℝ ℝ, μ] w) x = ∫ y, η (x - y) * w y ∂μ := convolution_lsmul_swap
  have h1 : Δ (η ⋆[lsmul ℝ ℝ, μ] w) x = ∫ y, Δ η (x - y) * w y ∂μ := by
    rw [← convolution_flip, hηc.laplacian_convolution_right _ hw hη2, convolution_flip]
    exact convolution_lsmul_swap
  have h2 (i : ι) : fderiv ℝ (η ⋆[lsmul ℝ ℝ, μ] fun y ↦ fderiv ℝ V y (b i) * w y) x (b i) =
      ∫ y, fderiv ℝ η (x - y) (b i) * (fderiv ℝ V y (b i) * w y) ∂μ := by
    rw [hηc.fderiv_convolution_left_apply _ hη1 (hF i)]
    exact convolution_lsmul_swap
  have hcomp {ζ : E → ℝ} (hζ : HasCompactSupport ζ) : HasCompactSupport fun y ↦ ζ (x - y) :=
    hζ.comp_homeomorph (Homeomorph.subLeft x)
  have i0 : Integrable (fun y ↦ η (x - y) * w y) μ :=
    hw.integrable_smul_left_of_hasCompactSupport (hη.continuous.comp hsub) (hcomp hηc)
  have i1 : Integrable (fun y ↦ Δ η (x - y) * w y) μ :=
    hw.integrable_smul_left_of_hasCompactSupport (hη2.continuous_laplacian.comp hsub)
      (hcomp hηc.laplacian)
  have i2 (i : ι) : Integrable
      (fun y ↦ fderiv ℝ η (x - y) (b i) * (fderiv ℝ V y (b i) * w y)) μ :=
    (hF i).integrable_smul_left_of_hasCompactSupport
      (((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hsub)
      (hcomp (hηc.fderiv_apply (𝕜 := ℝ) (b i)))
  have hgrad (y : E) : ⟪∇ V y, ∇ (fun z ↦ η (x - z)) y⟫ =
      -∑ i, fderiv ℝ η (x - y) (b i) * fderiv ℝ V y (b i) := by
    rw [real_inner_comm, ← b.sum_fderiv_mul_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_comp_const_sub, inner_gradient_right]
    simp
  have key := h (fun y ↦ η (x - y)) (hη.comp (contDiff_const.sub contDiff_id)) (hcomp hηc)
  have hint (y : E) : (η (x - y) - t * (Δ (fun z ↦ η (x - z)) y -
      ⟪∇ V y, ∇ (fun z ↦ η (x - z)) y⟫)) * w y = η (x - y) * w y - t * (Δ η (x - y) * w y +
        ∑ i, fderiv ℝ η (x - y) (b i) * (fderiv ℝ V y (b i) * w y)) := by
    rw [hgrad, laplacian_comp_sub_left]
    simp only [← mul_assoc, ← Finset.sum_mul]
    ring
  simp_rw [hint] at key
  have i3 : Integrable (fun y ↦ ∑ i, fderiv ℝ η (x - y) (b i) * (fderiv ℝ V y (b i) * w y)) μ :=
    integrable_finsetSum _ fun i _ ↦ i2 i
  have i4 : Integrable (fun y ↦ t * (Δ η (x - y) * w y +
      ∑ i, fderiv ℝ η (x - y) (b i) * (fderiv ℝ V y (b i) * w y))) μ := (i1.add i3).const_mul t
  rw [integral_sub i0 i4, integral_const_mul, integral_add i1 i3,
    integral_finsetSum _ fun i _ ↦ i2 i, sub_eq_zero] at key
  rw [h0, h1, key]
  simp_rw [h2]

/-- Integration by parts for a solution `W` of `W = t (Δ W + ∑ᵢ ∂ᵢ Fᵢ)`, tested with a compactly
supported function `ψ`. -/
private theorem integral_mul_eq_of_eq_laplacian_add_sum_fderiv {W ψ : E → ℝ} {F : ι → E → ℝ}
    (b : OrthonormalBasis ι ℝ E) (hW : ContDiff ℝ 2 W) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (h : ∀ x, W x = t * (Δ W x + ∑ i, fderiv ℝ (F i) x (b i))) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x * W x ∂μ =
      t * ∫ x, -∑ i, (fderiv ℝ W x (b i) + F i x) * fderiv ℝ ψ x (b i) ∂μ := by
  have hdψ (i : ι) : Continuous fun x ↦ fderiv ℝ ψ x (b i) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψc (i : ι) : HasCompactSupport fun x ↦ fderiv ℝ ψ x (b i) :=
    hψc.fderiv_apply (𝕜 := ℝ) (b i)
  have hdF (i : ι) : Continuous fun x ↦ fderiv ℝ (F i) x (b i) :=
    ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdW (i : ι) : Continuous fun x ↦ fderiv ℝ W x (b i) :=
    (hW.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun x ↦ Δ W x * ψ x) μ :=
    (hW.continuous_laplacian.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have i2 (i : ι) : Integrable (fun x ↦ fderiv ℝ (F i) x (b i) * ψ x) μ :=
    ((hdF i).mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have i3 (i : ι) : Integrable (fun x ↦ fderiv ℝ W x (b i) * fderiv ℝ ψ x (b i)) μ :=
    ((hdW i).mul (hdψ i)).integrable_of_hasCompactSupport (hdψc i).mul_left
  have i4 (i : ι) : Integrable (fun x ↦ F i x * fderiv ℝ ψ x (b i)) μ :=
    ((hF i).continuous.mul (hdψ i)).integrable_of_hasCompactSupport (hdψc i).mul_left
  have p1 := integral_bilinear_laplacian_eq_neg_integral_sum_fderiv (μ := μ) b
    (ContinuousLinearMap.mul ℝ ℝ) (fun x _ ↦ hW.contDiffAt) hψ hψc
  have p2 (i : ι) := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
    (ContinuousLinearMap.mul ℝ ℝ) (fun x _ ↦ (hF i).contDiffAt) hψ hψc (b i)
  simp only [ContinuousLinearMap.mul_apply'] at p1 p2
  have hL : (fun x ↦ ψ x * W x) =
      fun x ↦ t * (Δ W x * ψ x + ∑ i, fderiv ℝ (F i) x (b i) * ψ x) := by
    funext x
    conv_lhs => rw [h x]
    rw [← Finset.sum_mul]
    ring
  rw [hL, integral_const_mul, integral_add i1 (integrable_finsetSum _ fun i _ ↦ i2 i), p1,
    integral_finsetSum _ fun i _ ↦ i2 i, integral_neg, integral_finsetSum _ fun i _ ↦ i3 i]
  have i5 (i : ι) : Integrable
      (fun x ↦ (fderiv ℝ W x (b i) + F i x) * fderiv ℝ ψ x (b i)) μ := by
    simp only [add_mul]
    exact (i3 i).add (i4 i)
  rw [integral_finsetSum _ fun i _ ↦ i5 i]
  simp_rw [add_mul, integral_add (i3 _) (i4 _), p2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The energy estimate for a solution `W` of `W = t (Δ W + ∑ᵢ ∂ᵢ Fᵢ)`, with a remainder that
vanishes when `F = W ∇ V`. -/
private theorem integral_sq_mul_le_of_eq_laplacian_add_sum_fderiv {W χ : E → ℝ} {F : ι → E → ℝ}
    (b : OrthonormalBasis ι ℝ E) (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) (hW : ContDiff ℝ 2 W)
    (hF : ∀ i, ContDiff ℝ 1 (F i))
    (h : ∀ x, W x = t * (Δ W x + ∑ i, fderiv ℝ (F i) x (b i))) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) :
    ∫ x, χ x ^ 2 * Real.exp (V x) * W x ^ 2 ∂μ ≤
      t * ∫ x, (2 * (Real.exp (V x) * ‖∇ χ x‖ ^ 2) * W x ^ 2 +
        ∑ i, χ x ^ 2 * Real.exp (V x) * (F i x - fderiv ℝ V x (b i) * W x) ^ 2) ∂μ := by
  have hexp : ContDiff ℝ 1 fun x ↦ Real.exp (V x) := hV.exp
  have hW1 : ContDiff ℝ 1 W := hW.of_le one_le_two
  have hχ2 : HasCompactSupport fun x ↦ χ x ^ 2 := hχc.comp_left (g := (· ^ 2)) (by simp)
  have hψ : ContDiff ℝ 1 fun x ↦ χ x ^ 2 * (Real.exp (V x) * W x) :=
    (hχ.pow 2).mul (hexp.mul hW1)
  have hψc : HasCompactSupport fun x ↦ χ x ^ 2 * (Real.exp (V x) * W x) := hχ2.mul_right
  have hdψ (x : E) (i : ι) : fderiv ℝ (fun x ↦ χ x ^ 2 * (Real.exp (V x) * W x)) x (b i) =
      Real.exp (V x) * (2 * χ x * fderiv ℝ χ x (b i) * W x +
        χ x ^ 2 * (fderiv ℝ V x (b i) * W x + fderiv ℝ W x (b i))) := by
    have h1 := HasFDerivAt.fun_mul ((hχ.differentiable one_ne_zero x).hasFDerivAt.pow 2)
      ((hV.differentiable one_ne_zero x).hasFDerivAt.exp.fun_mul
        (hW1.differentiable one_ne_zero x).hasFDerivAt)
    rw [h1.fderiv]
    simp
    ring
  have hcont (i : ι) : Continuous fun x ↦ fderiv ℝ V x (b i) :=
    (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hlhs : (fun x ↦ χ x ^ 2 * Real.exp (V x) * W x ^ 2) =
      fun x ↦ χ x ^ 2 * (Real.exp (V x) * W x) * W x := by
    funext x; ring
  rw [hlhs, integral_mul_eq_of_eq_laplacian_add_sum_fderiv b hW hF h hψ hψc]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun x ↦ ?_) ht
  · refine (integrable_finsetSum _ fun i _ ↦ ?_).neg
    exact ((((hW.continuous_fderiv two_ne_zero).clm_apply continuous_const).add
      (hF i).continuous).mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
          (hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left
  · refine Integrable.add ?_ (integrable_finsetSum _ fun i _ ↦ ?_)
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_const.mul (hexp.continuous.mul
          ((hχ.continuous_gradient one_ne_zero).norm.pow 2))).mul (hW.continuous.pow 2)
      · exact ((hχc.gradient.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp)).mul_left.mul_left
          ).mul_right
    · exact ((((hχ.continuous.pow 2).mul hexp.continuous).mul
        (((hF i).continuous.sub ((hcont i).mul hW.continuous)).pow 2))
          ).integrable_of_hasCompactSupport hχ2.mul_right.mul_right
  · have hsum : ‖∇ χ x‖ ^ 2 = ∑ i, fderiv ℝ χ x (b i) ^ 2 := by
      rw [← b.sum_sq_inner_left (∇ χ x)]
      simp only [inner_gradient_left]
    simp only [hdψ, hsum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : 0 ≤ (χ x * (fderiv ℝ V x (b i) * W x + fderiv ℝ W x (b i)) +
        W x * fderiv ℝ χ x (b i) + χ x * (F i x - fderiv ℝ V x (b i) * W x) / 2) ^ 2 +
        (W x * fderiv ℝ χ x (b i) + χ x * (F i x - fderiv ℝ V x (b i) * W x) / 2) ^ 2 +
        (χ x * (F i x - fderiv ℝ V x (b i) * W x)) ^ 2 / 2 := by positivity
    linear_combination Real.exp (V x) * hsq

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Convergence in `L²` on a compact set `K` passes to the integrals of the squares against a
continuous weight that vanishes off `K`. -/
private theorem tendsto_integral_mul_sq {K : Set E} (hK : IsCompact K) {a : E → ℝ}
    (ha : Continuous a) (haK : ∀ x ∉ K, a x = 0) {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ n, MemLp (u n) 2 (μ.restrict K)) (hv : MemLp v 2 (μ.restrict K))
    (h : Tendsto (fun n ↦ eLpNorm (u n - v) 2 (μ.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, a x * u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, a x * v x ^ 2 ∂μ)) := by
  have hset (f : E → ℝ) : ∫ x, a x * f x ^ 2 ∂μ = ∫ x in K, a x * f x ^ 2 ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [haK x hx]).symm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  simp only [hset]
  refine tendsto_integral_mul_of_tendsto_eLpNorm (.of_forall fun n ↦ (hu n).integrable_sq)
    hv.integrable_sq ha.aestronglyMeasurable (B := B)
    ((ae_restrict_mem hK.measurableSet).mono hB) ?_
  have h2 := (ContinuousLinearMap.mul ℝ ℝ).tendsto_eLpNorm_bilin_sub (r := 1) hv hv h h
  simp only [ContinuousLinearMap.mul_apply', ← sq] at h2
  exact h2

/-- **Mollifying a weak solution.** On a compact set `K`, a weak solution `w` of the adjoint
equation `w = t (Δ w + div (w ∇ V))` and the components of the field `w ∇ V` are limits in `L²(K)`
of smooth functions `W` and `Fᵢ` that solve `W = t (Δ W + ∑ᵢ ∂ᵢ Fᵢ)`. -/
private theorem exists_seq_tendsto_eLpNorm_sub_of_forall_integral_eq_zero (hV : ContDiff ℝ 1 V)
    (hw : MemLpLoc 2 univ w μ)
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * w x ∂μ = 0)
    (b : OrthonormalBasis ι ℝ E) {K : Set E} (hK : IsCompact K) :
    ∃ (W : ℕ → E → ℝ) (F : ℕ → ι → E → ℝ), (∀ n, ContDiff ℝ 2 (W n)) ∧
      (∀ n i, ContDiff ℝ 1 (F n i)) ∧
      (∀ n x, W n x = t * (Δ (W n) x + ∑ i, fderiv ℝ (F n i) x (b i))) ∧
      Tendsto (fun n ↦ eLpNorm (W n - w) 2 (μ.restrict K)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n ↦ eLpNorm (F n i - fun x ↦ fderiv ℝ V x (b i) * w x) 2 (μ.restrict K))
        atTop (𝓝 0) := by
  let φ (n : ℕ) : ContDiffBump (0 : E) := ⟨1 / (n + 2), 1 / (n + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF (i) : MemLpLoc 2 univ (fun x ↦ fderiv ℝ V x (b i) * w x) μ := hw.continuousOn_smul
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hloc {f : E → ℝ} (hf : MemLpLoc 2 univ f μ) : LocallyIntegrable f μ :=
    locallyIntegrableOn_univ.1 (hf.locallyIntegrableOn one_le_two isOpen_univ.isLocallyClosed)
  let M (n : ℕ) (f : E → ℝ) : E → ℝ := (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hM (n : ℕ) {f : E → ℝ} (hf : MemLpLoc 2 univ f μ) : ContDiff ℝ ∞ (M n f) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed (hloc hf)
  have hlim {f : E → ℝ} (hf : MemLpLoc 2 univ f μ) :
      Tendsto (fun n ↦ eLpNorm (M n f - f) 2 (μ.restrict K)) atTop (𝓝 0) :=
    hf.tendsto_eLpNorm_normed_convolution_sub (locallyIntegrableOn_univ.2 (hloc hf))
      ENNReal.ofNat_ne_top isOpen_univ hφ (by rwa [hK.isClosed.closure_eq]) (subset_univ _)
  exact ⟨fun n ↦ M n w, fun n i ↦ M n fun x ↦ fderiv ℝ V x (b i) * w x,
    fun n ↦ (hM n hw).of_le (by simp), fun n i ↦ (hM n (hF i)).of_le (by simp),
    fun n ↦ convolution_apply_eq_of_forall_integral_eq_zero hV (hloc hw) h (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed b, hlim hw, fun i ↦ hlim (hF i)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- If `u n → w` and `f n → a w` in `L²(K)`, with `a` bounded on `K`, then `f n - a u n → 0` in
`L²(K)`. -/
private theorem tendsto_eLpNorm_sub_mul {K : Set E} {a : E → ℝ} (ha : MemLp a ∞ (μ.restrict K))
    (hw : MemLp w 2 (μ.restrict K)) {u f : ℕ → E → ℝ}
    (hu : Tendsto (fun n ↦ eLpNorm (u n - w) 2 (μ.restrict K)) atTop (𝓝 0))
    (hf : Tendsto (fun n ↦ eLpNorm (f n - fun x ↦ a x * w x) 2 (μ.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ f n x - a x * u n x) - 0) 2 (μ.restrict K))
      atTop (𝓝 0) := by
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).tendsto_eLpNorm_bilin_sub (p := ∞) (r := 2)
    (f := fun _ : ℕ ↦ a) ha hw (by simp) hu
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have h2 := hf.add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun n ↦ le_trans (le_of_eq ?_) (eLpNorm_sub_le one_le_two)
  congr 1
  funext x
  simp

/-- The energy estimate for a weak solution `w`, in the limit of the mollifications. -/
private theorem integral_sq_mul_exp_mul_sq_le (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t)
    (hw : MemLpLoc 2 univ w μ)
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * w x ∂μ = 0)
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x ^ 2 * Real.exp (V x) * w x ^ 2 ∂μ ≤
      t * ∫ x, 2 * (Real.exp (V x) * ‖∇ χ x‖ ^ 2) * w x ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hK : IsCompact (tsupport χ) := hχc.isCompact
  have hdV (i) : Continuous fun x ↦ fderiv ℝ V x (b i) :=
    (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmem {f : E → ℝ} (hf : MemLpLoc 2 univ f μ) : MemLp f 2 (μ.restrict (tsupport χ)) :=
    memLpLoc_iff.1 hf _ (subset_univ _) hK
  obtain ⟨W, F, hW, hF, hWF, hWlim, hFlim⟩ :=
    exists_seq_tendsto_eLpNorm_sub_of_forall_integral_eq_zero hV hw h b hK
  -- The two weights are continuous and vanish off the support of `χ`.
  have hexp : Continuous fun x ↦ Real.exp (V x) := Real.continuous_exp.comp hV.continuous
  have ha : Continuous fun x ↦ χ x ^ 2 * Real.exp (V x) := (hχ.continuous.pow 2).mul hexp
  have ha0 (x) (hx : x ∉ tsupport χ) : χ x ^ 2 * Real.exp (V x) = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have ha' : Continuous fun x ↦ 2 * (Real.exp (V x) * ‖∇ χ x‖ ^ 2) :=
    continuous_const.mul (hexp.mul ((hχ.continuous_gradient one_ne_zero).norm.pow 2))
  have ha0' (x) (hx : x ∉ tsupport χ) : 2 * (Real.exp (V x) * ‖∇ χ x‖ ^ 2) = 0 := by
    simp [(eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx).2]
  have hint {a f : E → ℝ} (ha : Continuous a) (ha0 : ∀ x ∉ tsupport χ, a x = 0)
      (hf : Continuous f) : Integrable (fun x ↦ a x * f x ^ 2) μ :=
    (ha.mul (hf.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx ↦ by simp [ha0 x hx])
  -- Pass to the limit in the energy estimate for the mollifications.
  refine le_of_tendsto_of_tendsto' (tendsto_integral_mul_sq hK ha ha0
    (fun n ↦ hmem (hW n).continuous.memLpLoc) (hmem hw) hWlim) (Tendsto.const_mul t ?_) fun n ↦
    integral_sq_mul_le_of_eq_laplacian_add_sum_fderiv b hV ht (hW n) (hF n) (hWF n) hχ hχc
  have hr (n : ℕ) (i) : Continuous fun x ↦ F n i x - fderiv ℝ V x (b i) * W n x :=
    (hF n i).continuous.sub ((hdV i).mul (hW n).continuous)
  have h2 := (tendsto_integral_mul_sq hK ha' ha0' (fun n ↦ hmem (hW n).continuous.memLpLoc)
    (hmem hw) hWlim).add (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_integral_mul_sq hK ha ha0
      (fun n ↦ hmem (hr n i).memLpLoc) (MemLp.zero (ε := ℝ)) (tendsto_eLpNorm_sub_mul
        (memLpLoc_iff.1 (hdV i).memLpLoc _ (subset_univ _) hK) (hmem hw) hWlim (hFlim i)))
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    integral_zero, Finset.sum_const_zero, add_zero] at h2
  refine h2.congr fun n ↦ ?_
  rw [integral_add (hint ha' ha0' (hW n).continuous)
    (integrable_finsetSum _ fun i _ ↦ hint ha ha0 (hr n i)),
    integral_finsetSum _ fun i _ ↦ hint ha ha0 (hr n i)]

/-- **Caccioppoli's inequality for the generator of a Fokker–Planck equation.** Let `V` be of
class `C¹` and `ν` the measure with density `exp (-V)`. If `g` is locally in `L²` and solves
`g - t (Δ g - ⟪∇ V, ∇ g⟫) = 0` weakly, for some `t ≥ 0`, then
`∫ χ² g² dν ≤ 2 t ∫ ‖∇ χ‖² g² dν` for every compactly supported `C¹` function `χ`. -/
theorem integral_sq_mul_sq_le_mul_integral_sq_norm_gradient_mul_sq (hV : ContDiff ℝ 1 V)
    (ht : 0 ≤ t) {g : E → ℝ}
    (hg : MemLpLoc 2 univ g (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * g x
        ∂μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) = 0)
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x ^ 2 * g x ^ 2 ∂μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) ≤
      2 * t * ∫ x, ‖∇ χ x‖ ^ 2 * g x ^ 2
        ∂μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
  have hexp : Continuous fun x ↦ Real.exp (-V x) := Real.continuous_exp.comp hV.continuous.neg
  have hint (f : E → ℝ) : ∫ x, f x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) =
      ∫ x, Real.exp (-V x) * f x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (by
      exact (ENNReal.continuous_ofReal.comp hexp).measurable) (by simp)]
    simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hw : MemLpLoc 2 univ (fun x ↦ Real.exp (-V x) * g x) μ :=
    ((memLpLoc_withDensity_iff hexp.continuousOn fun x _ ↦ Real.exp_pos _).1 hg
      ).continuousOn_smul hexp.continuousOn
  have hmain := integral_sq_mul_exp_mul_sq_le hV ht hw (fun v hv hvc ↦ by
    rw [← h v hv hvc, hint]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)) hχ hχc
  have hsq (x : E) : Real.exp (V x) * Real.exp (-V x) = 1 := by simp [← Real.exp_add]
  rw [hint, hint, mul_comm 2 t, mul_assoc, ← integral_const_mul]
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans_le (hmain.trans_eq
    (congrArg (t * ·) (integral_congr_ae (.of_forall fun x ↦ ?_))))
  · linear_combination -(χ x ^ 2 * Real.exp (-V x) * g x ^ 2) * hsq x
  · linear_combination (2 * ‖∇ χ x‖ ^ 2 * Real.exp (-V x) * g x ^ 2) * hsq x

/-- **Square-integrable weak solutions vanish.** Let `V` be of class `C¹` and `ν` the measure with
density `exp (-V)`, finite or not. If `g ∈ L²(ν)` solves `g - t (Δ g - ⟪∇ V, ∇ g⟫) = 0` weakly,
for some `t ≥ 0`, then `g = 0` almost everywhere. No growth condition on `V` is needed. -/
theorem ae_eq_zero_of_forall_integral_sub_laplacian_sub_inner_gradient_eq_zero
    (hV : ContDiff ℝ 1 V) (ht : 0 ≤ t) {g : E → ℝ}
    (hg : MemLp g 2 (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    (h : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ x, (v x - t * (Δ v x - ⟪∇ V x, ∇ v x⟫)) * g x
        ∂μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) = 0) :
    g =ᵐ[μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))] 0 := by
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))
  obtain ⟨c, ψ, hψ, hψc, hψ01, hψd, hψ1⟩ := exists_seq_contDiff_cutoff_eventually_eq_one (E := E)
  have hg2 : Integrable (fun x ↦ g x ^ 2) ν := hg.integrable_sq
  have hle (k : ℕ) : ∫ x, ψ k x ^ 2 * g x ^ 2 ∂ν ≤
      2 * t * ((c / (k + 1)) ^ 2 * ∫ x, g x ^ 2 ∂ν) := by
    refine (integral_sq_mul_sq_le_mul_integral_sq_norm_gradient_mul_sq hV ht
      (hg.restrict univ).memLpLoc h ((hψ k).of_le (by simp)) (hψc k)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) (hg2.const_mul _)
      (.of_forall fun x ↦ ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψd k x) 2) (sq_nonneg _)
  have hlhs : Tendsto (fun k ↦ ∫ x, ψ k x ^ 2 * g x ^ 2 ∂ν) atTop (𝓝 (∫ x, g x ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ g x ^ 2)
      (fun k ↦ ((hψ k).continuous.pow 2).aestronglyMeasurable.mul hg2.aestronglyMeasurable) hg2
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hψ01 k x).1 (hψ01 k x).2)
    · exact tendsto_const_nhds.congr' ((hψ1 x).mono fun k hk ↦ by simp [hk])
  have hrhs : Tendsto (fun k : ℕ ↦ 2 * t * ((c / (k + 1)) ^ 2 * ∫ x, g x ^ 2 ∂ν)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((h0.pow 2).mul_const (∫ x, g x ^ 2 ∂ν)).const_mul (2 * t)
  have h0 : ∫ x, g x ^ 2 ∂ν = 0 :=
    (le_of_tendsto_of_tendsto' hlhs hrhs hle).antisymm (integral_nonneg fun x ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg2).1 h0] with x hx
  simpa using hx

end TauCeti
