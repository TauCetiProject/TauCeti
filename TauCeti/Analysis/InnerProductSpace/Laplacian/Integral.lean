/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrability and integration of Laplacians

The Laplacian of a compactly supported twice continuously differentiable function has integral
zero. More generally, an integrable `C²` scalar function whose Laplacian is bounded below by an
integrable function has an integrable Laplacian. Dilated cutoffs turn the one-sided
bound into a global mass bound. The Laplacian of an integrable `C²` function, when integrable,
has integral zero.
These statements allow integrated Bochner estimates without
assuming derivative decay at infinity.

Green's first identity `∫ ⟪∇u, ∇v⟫ = -∫ v Δu` holds for a compactly supported `C¹` function `v`
and a function `u` that is `C²` near the support of `v`, with no condition on `u` at infinity. So
does its form for a continuous bilinear pairing `B` of vector-valued maps,
`∫ B (Δ u) v = -∫ ∑ᵢ B (∂ᵢ u) (∂ᵢ v)`.

For a `C²` function `0 < g ≤ 1` with `1 - g`, `log g` and `Δ log g` integrable, the identity
`Δ g = g Δ log g + ‖∇g‖² / g` and the vanishing of `∫ Δ g` and `∫ Δ log g` give Green's identity
for `log g`: the energy density `‖∇g‖² / g` is integrable
(`TauCeti.integrable_norm_gradient_sq_div`) and `∫ ‖∇g‖² / g = ∫ (1 - g) Δ log g`
(`TauCeti.integral_norm_gradient_sq_div_eq`).

The integration-by-parts identities below also give the weighted energy identity
`∫ ρ ‖∇u‖² = (∫ u² Δρ) / 2 - ∫ ρ u Δu` for a compactly supported `C²` function `u` and a weight
`ρ` that is `C²` near its support (`TauCeti.integral_mul_norm_gradient_sq_eq`).

For a compactly supported `C¹` function `f` and a function `u` that is `C²` near its support, the
ground-state identity `∫ ‖∇(u f)‖² = ∫ u² ‖∇f‖² - ∫ u f² Δu`
(`TauCeti.integral_norm_gradient_fun_mul_sq`) integrates the pointwise identity
`‖∇(u f)‖² = u² ‖∇f‖² + ⟪∇u, ∇(u f²)⟫` (`TauCeti.norm_gradient_fun_mul_sq`).

The file also provides compactly supported integration-by-parts identities for divergences and
Laplacians: `TauCeti.integral_mul_finrank_add_inner_gradient` for `∇·(x u)`,
`TauCeti.integral_mul_inner_gradient_eq_neg_integral_mul` for `p ⟪∇h, ∇f⟫`, and
`TauCeti.integral_mul_laplacian_sub_mul_laplacian` for `f (h Δp - p Δh)`.
-/

public section

namespace TauCeti

open MeasureTheory Filter Metric
open scoped ContDiff Laplacian Gradient InnerProductSpace Topology

/-- The pointwise **ground-state identity** `‖∇(u f)‖² = u² ‖∇f‖² + ⟪∇u, ∇(u f²)⟫`, at a point
where `u` and `f` are differentiable. -/
theorem norm_gradient_fun_mul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u f : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f x) :
    ‖∇ (fun y ↦ u y * f y) x‖ ^ 2 =
      u x ^ 2 * ‖∇ f x‖ ^ 2 + ⟪∇ u x, ∇ (fun y ↦ u y * f y ^ 2) x⟫_ℝ := by
  have hsq : (fun y ↦ u y * f y ^ 2) = fun y ↦ (u y * f y) * f y := by
    ext y; ring
  rw [hsq, gradient_fun_mul (f := fun y ↦ u y * f y) (g := f) (hu.mul hf) hf,
    gradient_fun_mul hu hf]
  simp only [conj_trivial, norm_add_sq_real, norm_smul, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs, smul_add, smul_smul,
    inner_smul_left]
  rw [real_inner_comm (∇ f x)]
  ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F}

/-- **Green's first identity for a bilinear pairing.** For a continuous bilinear map `B`, an
orthonormal basis `b`, a compactly supported `C¹` map `v` and a map `u` that is `C²` at every
point of the support of `v`, `∫ B (Δ u) v = -∫ ∑ᵢ B (∂_{bᵢ} u) (∂_{bᵢ} v)`. Nothing is assumed
about `u` away from the support of `v`. -/
theorem integral_bilinear_laplacian_eq_neg_integral_sum_fderiv {V W ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (B : F →L[ℝ] V →L[ℝ] W) {u : E → F} {v : E → V}
    (hu : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 u x) (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    ∫ x, B (Δ u x) (v x) ∂μ = -∫ x, ∑ i, B (fderiv ℝ u x (b i)) (fderiv ℝ v x (b i)) ∂μ := by
  -- Replace `u` by a globally `C²` map `u₁` agreeing with it near the support of `v`.
  obtain ⟨u₁, hu₁, -, hu₁u⟩ := hvc.isCompact.exists_contDiff_eventuallyEq 2 hu
  have hΔ (x : E) :
      B (Δ u x) (v x) = ∑ i, B (fderiv ℝ (fderiv ℝ u₁) x (b i) (b i)) (v x) := by
    by_cases hx : x ∈ tsupport v
    · rw [← (InnerProductSpace.laplacian_congr_nhds (hu₁u x hx)).self_of_nhds,
        congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u₁ b) x,
        map_sum]
      simp [iteratedFDeriv_two_apply]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hd (x : E) : ∑ i, B (fderiv ℝ u x (b i)) (fderiv ℝ v x (b i)) =
      ∑ i, B (fderiv ℝ u₁ x (b i)) (fderiv ℝ v x (b i)) := by
    by_cases hx : x ∈ tsupport v
    · rw [(hu₁u x hx).fderiv_eq]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have hv0 (x : E) (hx : x ∉ tsupport v) : v x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp_rw [hΔ, hd]
  rw [integral_finsetSum _ fun i _ ↦ integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hvc
      (hu₁.continuous_fderiv_fderiv_apply le_rfl (b i) (b i)) hv.continuous hv0,
    integral_finsetSum _ fun i _ ↦ integrable_bilinear_of_forall_notMem_tsupport_eq_zero B hvc
      ((hu₁.continuous_fderiv two_ne_zero).clm_apply continuous_const)
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx],
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply B
    (fun x _ ↦ hu₁.contDiffAt) hv hvc (b i) (b i), neg_neg]

/-- **Green's first identity against a compactly supported function.** For a compactly supported
`C¹` function `v` and a function `u` that is `C²` at every point of the support of `v`,
`∫ ⟪∇u, ∇v⟫ = -∫ v Δu`. No integrability or decay of `u` is needed, and nothing is assumed about
`u` away from the support of `v`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_laplacian {u v : E → ℝ}
    (hu : ∀ x ∈ tsupport v, ContDiffAt ℝ 2 u x) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ x, ⟪∇ u x, ∇ v x⟫_ℝ ∂μ = -∫ x, v x * Δ u x ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hinner (x) : ⟪∇ u x, ∇ v x⟫_ℝ = ∑ i, fderiv ℝ u x (b i) * fderiv ℝ v x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ u x) (∇ v x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm (∇ v x), inner_gradient_left]
  have h := integral_bilinear_laplacian_eq_neg_integral_sum_fderiv (μ := μ) b
    (ContinuousLinearMap.mul ℝ ℝ) hu hv hvc
  simp only [ContinuousLinearMap.mul_apply'] at h
  simp_rw [hinner, mul_comm (v _), h, neg_neg]

/-- The **ground-state identity**: for a compactly supported `C¹` function `f` and a function `u`
that is `C²` at every point of the support of `f`,
`∫ ‖∇(u f)‖² = ∫ u² ‖∇f‖² - ∫ u f² Δu`. Nothing is assumed about `u` away from the support
of `f`. -/
theorem integral_norm_gradient_fun_mul_sq {u f : E → ℝ}
    (hu : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 u x) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ x, ‖∇ (fun y ↦ u y * f y) x‖ ^ 2 ∂μ =
      ∫ x, u x ^ 2 * ‖∇ f x‖ ^ 2 ∂μ - ∫ x, u x * f x ^ 2 * Δ u x ∂μ := by
  -- Replace `u` by a globally `C²` function `u₁` agreeing with it near the support of `f`.
  obtain ⟨u₁, hu₁, -, hu₁u⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 2 hu
  have huf : (fun y ↦ u y * f y) = fun y ↦ u₁ y * f y := by
    ext y
    by_cases hy : y ∈ tsupport f
    · rw [(hu₁u y hy).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hgrad (x : E) : u x ^ 2 * ‖∇ f x‖ ^ 2 = u₁ x ^ 2 * ‖∇ f x‖ ^ 2 := by
    by_cases hx : x ∈ tsupport f
    · rw [(hu₁u x hx).eq_of_nhds]
    · simp [gradient_of_notMem_tsupport hx]
  have hΔ (x : E) : u x * f x ^ 2 * Δ u x = u₁ x * f x ^ 2 * Δ u₁ x := by
    by_cases hx : x ∈ tsupport f
    · rw [(hu₁u x hx).eq_of_nhds,
        (InnerProductSpace.laplacian_congr_nhds (hu₁u x hx)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hu₁' : ContDiff ℝ 1 u₁ := hu₁.of_le one_le_two
  have hv : ContDiff ℝ 1 (fun y ↦ u₁ y * f y ^ 2) := hu₁'.mul (hf.pow 2)
  have hvc : HasCompactSupport (fun y ↦ u₁ y * f y ^ 2) :=
    hfc.mono fun x hx h0 ↦ hx (by simp [h0])
  have hi₁ : Integrable (fun x ↦ u₁ x ^ 2 * ‖∇ f x‖ ^ 2) μ :=
    ((hu₁.continuous.pow 2).mul ((hf.continuous_gradient one_ne_zero).norm.pow 2))
      |>.integrable_of_hasCompactSupport (hfc.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hi₂ : Integrable (fun x ↦ ⟪∇ u₁ x, ∇ (fun y ↦ u₁ y * f y ^ 2) x⟫_ℝ) μ :=
    (hu₁'.continuous_gradient one_ne_zero).integrable_inner_of_hasCompactSupport_right
      (hv.continuous_gradient one_ne_zero) hvc.gradient
  simp_rw [huf, hgrad, hΔ, norm_gradient_fun_mul_sq (hu₁'.differentiable one_ne_zero _)
    (hf.differentiable one_ne_zero _)]
  rw [integral_add hi₁ hi₂, integral_inner_gradient_eq_neg_integral_mul_laplacian
    (fun x _ ↦ hu₁.contDiffAt) hv hvc, sub_eq_add_neg]

/-- Closing step of the coordinatewise integration-by-parts arguments below: if two integrands
are finite sums of integrable terms whose integrals are pairwise negatives, then so are their
integrals. -/
private theorem integral_eq_neg_integral_of_eq_sum {α ι : Type*} [MeasurableSpace α]
    {ν : Measure α} [Fintype ι] {F G : α → ℝ} {L R : ι → α → ℝ}
    (hF : F = fun x ↦ ∑ i, L i x) (hG : G = fun x ↦ ∑ i, R i x)
    (hL : ∀ i, Integrable (L i) ν) (hR : ∀ i, Integrable (R i) ν)
    (h : ∀ i, ∫ x, L i x ∂ν = -∫ x, R i x ∂ν) :
    ∫ x, F x ∂ν = -∫ x, G x ∂ν := by
  subst hF hG
  rw [integral_finsetSum _ fun i _ ↦ hL i, integral_finsetSum _ fun i _ ↦ hR i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- **Integration by parts for the radial divergence `d u + ⟪x, ∇ u⟫`.** For a compactly supported
`C¹` function `f` and a function `u` that is `C¹` at every point of `tsupport f`,
`∫ f (d u + ⟪x, ∇ u⟫) = -∫ ⟪x, ∇ f⟫ u`. -/
theorem integral_mul_finrank_add_inner_gradient {f u : E → ℝ}
    (hu : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 u x) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ∫ x, f x * (Module.finrank ℝ E * u x + ⟪x, ∇ u x⟫_ℝ) ∂μ =
      -∫ x, ⟪x, ∇ f x⟫_ℝ * u x ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨u₁, hu₁, -, hu₁u⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 1 hu
  have hibp (i : Fin (Module.finrank ℝ E)) :
      ∫ x, (⟪b i, x⟫_ℝ * u₁ x) * fderiv ℝ f x (b i) ∂μ =
        -∫ x, (u₁ x + ⟪b i, x⟫_ℝ * fderiv ℝ u₁ x (b i)) * f x ∂μ := by
    have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
      (ContinuousLinearMap.mul ℝ ℝ) (f := fun x ↦ ⟪b i, x⟫_ℝ * u₁ x) (g := f)
      (fun x _ ↦ ((innerSL ℝ (b i)).contDiff.contDiffAt).mul hu₁.contDiffAt) hf hfc (b i)
    refine h.trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun x ↦ ?_)))
    have hder : HasFDerivAt (fun y ↦ ⟪b i, y⟫_ℝ * u₁ y)
        (u₁ x • innerSL ℝ (b i) + ⟪b i, x⟫_ℝ • fderiv ℝ u₁ x) x := by
      simpa [add_comm] using
        (innerSL ℝ (b i)).hasFDerivAt.fun_mul (hu₁.differentiable one_ne_zero x).hasFDerivAt
    simp [hder.fderiv, add_mul]
  have hintL (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ (u₁ x + ⟪b i, x⟫_ℝ * fderiv ℝ u₁ x (b i)) * f x) μ :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.mul ℝ ℝ) hfc
      (hu₁.continuous.add ((innerSL ℝ (b i)).continuous.mul
        ((hu₁.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
      hf.continuous fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hintR (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ (⟪b i, x⟫_ℝ * u₁ x) * fderiv ℝ f x (b i)) μ :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.mul ℝ ℝ) hfc
      ((innerSL ℝ (b i)).continuous.mul hu₁.continuous)
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx]
  have hinner (g : E → ℝ) (x : E) :
      ∑ i, ⟪b i, x⟫_ℝ * fderiv ℝ g x (b i) = ⟪x, ∇ g x⟫_ℝ := by
    simpa only [real_inner_comm x (∇ g x), mul_comm] using b.sum_fderiv_mul_inner g x x
  have hsumL : (fun x ↦ f x * (Module.finrank ℝ E * u x + ⟪x, ∇ u x⟫_ℝ)) =
      fun x ↦ ∑ i, (u₁ x + ⟪b i, x⟫_ℝ * fderiv ℝ u₁ x (b i)) * f x := by
    funext x
    by_cases hx : x ∈ tsupport f
    · simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, hinner u₁ x, (hu₁u x hx).eq_of_nhds,
        (hu₁u x hx).gradient_eq, mul_comm (f x)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hsumR : (fun x ↦ ⟪x, ∇ f x⟫_ℝ * u x) =
      fun x ↦ ∑ i, (⟪b i, x⟫_ℝ * u₁ x) * fderiv ℝ f x (b i) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · rw [← hinner f x, Finset.sum_mul, (hu₁u x hx).eq_of_nhds]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  exact integral_eq_neg_integral_of_eq_sum hsumL hsumR hintL hintR fun i ↦ by linarith [hibp i]

private theorem integral_mul_fderiv_add_eq_neg_coord {f p₁ h : E → ℝ}
    (hp₁ : ContDiff ℝ 1 p₁) (hh : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 h x)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (v : E) :
    ∫ x, h x * (fderiv ℝ p₁ x v * fderiv ℝ f x v +
        p₁ x * fderiv ℝ (fderiv ℝ f) x v v) ∂μ =
      -∫ x, fderiv ℝ h x v * (p₁ x * fderiv ℝ f x v) ∂μ := by
  let g : E → ℝ := fun x ↦ p₁ x * fderiv ℝ f x v
  have hg : ContDiff ℝ 1 g := hp₁.mul ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
  have hgc : HasCompactSupport g := (hfc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have hh' : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 h x :=
    fun x hx ↦ hh x (tsupport_fderiv_apply_subset ℝ v (tsupport_mul_subset_right hx))
  have h1 := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
    (ContinuousLinearMap.mul ℝ ℝ) hh' hg hgc v
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).symm.trans h1
  have hf' : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
    (((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable one_ne_zero x)
  have hd : HasFDerivAt g (fderiv ℝ f x v • fderiv ℝ p₁ x +
      p₁ x • fderiv ℝ (fun y ↦ fderiv ℝ f y v) x) x := by
    simpa [add_comm] using (hp₁.differentiable one_ne_zero x).hasFDerivAt.fun_mul hf'.hasFDerivAt
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
    simp [(hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl v).fderiv]
  simp [hd.fderiv, h2, mul_comm]

/-- **Integration by parts for `p ⟪∇ h, ∇ f⟫` against a compactly supported `C²` test
function.** For `p` and `h` that are `C¹` near `tsupport f`,
`∫ p ⟪∇ h, ∇ f⟫ = -∫ h (⟪∇ p, ∇ f⟫ + p Δ f)`. -/
theorem integral_mul_inner_gradient_eq_neg_integral_mul {f p h : E → ℝ}
    (hp : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 p x) (hh : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 h x)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ x, p x * ⟪∇ h x, ∇ f x⟫_ℝ ∂μ =
      -∫ x, h x * (⟪∇ p x, ∇ f x⟫_ℝ + p x * Δ f x) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨p₁, hp₁, -, hp₁p⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 1 hp
  have hintL (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ h x * (fderiv ℝ p₁ x (b i) * fderiv ℝ f x (b i) +
        p₁ x * fderiv ℝ (fderiv ℝ f) x (b i) (b i))) μ := by
    have hqsub : Function.support (fun x ↦ fderiv ℝ p₁ x (b i) * fderiv ℝ f x (b i) +
        p₁ x * fderiv ℝ (fderiv ℝ f) x (b i) (b i)) ⊆ tsupport f :=
      Function.support_subset_iff'.2 fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ (fun h' ↦ hx (tsupport_fderiv_subset ℝ h'))]
    simpa only [smul_eq_mul, Pi.add_apply, Pi.mul_apply] using
      ((((hp₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_const)).add
        (hp₁.continuous.mul (hf.continuous_fderiv_fderiv_apply le_rfl (b i) (b i)))
        |>.integrable_smul_of_continuousOn (hfc.mono' hqsub)
          (closure_minimal hqsub (isClosed_tsupport f))
          fun x hx ↦ (hh x hx).continuousAt.continuousWithinAt)
  have hintR (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ fderiv ℝ h x (b i) * (p₁ x * fderiv ℝ f x (b i))) μ := by
    simpa only [smul_eq_mul, Pi.mul_apply] using
      ((hp₁.continuous.mul ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_const)
        ).integrable_smul_of_continuousOn ((hfc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left)
          (tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (b i)))
          fun x hx ↦ (((hh x hx).continuousAt_fderiv one_ne_zero).clm_apply
            continuousAt_const).continuousWithinAt)
  have hinner (u : E → ℝ) (x : E) :
      ∑ i, fderiv ℝ u x (b i) * fderiv ℝ f x (b i) = ⟪∇ u x, ∇ f x⟫_ℝ := by
    simpa only [inner_gradient_right, conj_trivial] using b.sum_fderiv_mul_inner u x (∇ f x)
  have hsumL : (fun x ↦ h x * (⟪∇ p x, ∇ f x⟫_ℝ + p x * Δ f x)) =
      fun x ↦ ∑ i, h x * (fderiv ℝ p₁ x (b i) * fderiv ℝ f x (b i) +
        p₁ x * fderiv ℝ (fderiv ℝ f) x (b i) (b i)) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · rw [← hinner p x, laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b, Finset.mul_sum,
        ← Finset.sum_add_distrib, (hp₁p x hx).eq_of_nhds, Finset.mul_sum]
      simp only [mul_add, ← mul_assoc, (hp₁p x hx).fderiv_eq]
    · simp [gradient, fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ (fun h' ↦ hx (tsupport_fderiv_subset ℝ h')),
        laplacian_of_notMem_tsupport hx]
  have hsumR : (fun x ↦ p x * ⟪∇ h x, ∇ f x⟫_ℝ) =
      fun x ↦ ∑ i, fderiv ℝ h x (b i) * (p₁ x * fderiv ℝ f x (b i)) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · rw [← hinner h x, (hp₁p x hx).eq_of_nhds, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    · simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
  exact integral_eq_neg_integral_of_eq_sum hsumR hsumL hintR hintL fun i ↦ by
    linarith [integral_mul_fderiv_add_eq_neg_coord (μ := μ) hp₁ hh hf hfc (b i)]

private theorem integral_mul_inner_sub_mul_inner {f p₁ h₁ p h : E → ℝ}
    (hp₁ : ContDiff ℝ 2 p₁) (hh₁ : ContDiff ℝ 2 h₁) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hp₁p : ∀ x ∈ tsupport f, p₁ =ᶠ[nhds x] p)
    (hh₁h : ∀ x ∈ tsupport f, h₁ =ᶠ[nhds x] h)
    (hintA : Integrable (fun x ↦ h x * ⟪∇ p x, ∇ f x⟫_ℝ) μ)
    (hintB : Integrable (fun x ↦ p x * ⟪∇ h x, ∇ f x⟫_ℝ) μ) :
    ∫ x, h x * ⟪∇ p x, ∇ f x⟫_ℝ ∂μ - ∫ x, p x * ⟪∇ h x, ∇ f x⟫_ℝ ∂μ =
      -∫ x, f x * (Δ p x * h x - p x * Δ h x) ∂μ := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hp₁' : ContDiff ℝ 1 p₁ := hp₁.of_le one_le_two
  have hh₁' : ContDiff ℝ 1 h₁ := hh₁.of_le one_le_two
  have hG₁ := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) (u := p₁)
    (v := fun x ↦ f x * h₁ x) (fun x _ ↦ hp₁.contDiffAt) (hf₁.mul hh₁') hfc.mul_right
  have hG₂ := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) (u := h₁)
    (v := fun x ↦ f x * p₁ x) (fun x _ ↦ hh₁.contDiffAt) (hf₁.mul hp₁') hfc.mul_right
  have hsub (x : E) : ⟪∇ p₁ x, ∇ (fun y ↦ f y * h₁ y) x⟫_ℝ -
      ⟪∇ h₁ x, ∇ (fun y ↦ f y * p₁ y) x⟫_ℝ =
      h x * ⟪∇ p x, ∇ f x⟫_ℝ - p x * ⟪∇ h x, ∇ f x⟫_ℝ := by
    rw [gradient_fun_mul (hf₁.differentiable one_ne_zero x) (hh₁'.differentiable one_ne_zero x),
      gradient_fun_mul (hf₁.differentiable one_ne_zero x) (hp₁'.differentiable one_ne_zero x)]
    simp only [conj_trivial, inner_add_right, real_inner_smul_right]
    by_cases hx : x ∈ tsupport f
    · rw [(hp₁p x hx).eq_of_nhds, (hh₁h x hx).eq_of_nhds, (hp₁p x hx).gradient_eq,
        (hh₁h x hx).gradient_eq, real_inner_comm (∇ h x) (∇ p x)]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx, gradient, fderiv_of_notMem_tsupport ℝ hx]
  have hrhs (x : E) : f x * h₁ x * Δ p₁ x - f x * p₁ x * Δ h₁ x =
      f x * (Δ p x * h x - p x * Δ h x) := by
    by_cases hx : x ∈ tsupport f
    · rw [(hp₁p x hx).eq_of_nhds, (hh₁h x hx).eq_of_nhds,
        (InnerProductSpace.laplacian_congr_nhds (hp₁p x hx)).self_of_nhds,
        (InnerProductSpace.laplacian_congr_nhds (hh₁h x hx)).self_of_nhds]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint₁ : Integrable (fun x ↦ ⟪∇ p₁ x, ∇ (fun y ↦ f y * h₁ y) x⟫_ℝ) μ :=
    (hp₁'.continuous_gradient one_ne_zero).integrable_inner_of_hasCompactSupport_right
      ((hf₁.mul hh₁').continuous_gradient one_ne_zero) hfc.mul_right.gradient
  have hint₂ : Integrable (fun x ↦ ⟪∇ h₁ x, ∇ (fun y ↦ f y * p₁ y) x⟫_ℝ) μ :=
    (hh₁'.continuous_gradient one_ne_zero).integrable_inner_of_hasCompactSupport_right
      ((hf₁.mul hp₁').continuous_gradient one_ne_zero) hfc.mul_right.gradient
  have hint₃ : Integrable (fun x ↦ f x * h₁ x * Δ p₁ x) μ :=
    ((hf.continuous.mul hh₁.continuous).mul hp₁.continuous_laplacian)
      |>.integrable_of_hasCompactSupport hfc.mul_right.mul_right
  have hint₄ : Integrable (fun x ↦ f x * p₁ x * Δ h₁ x) μ :=
    ((hf.continuous.mul hp₁.continuous).mul hh₁.continuous_laplacian)
      |>.integrable_of_hasCompactSupport hfc.mul_right.mul_right
  rw [← integral_sub hintA hintB]
  simp_rw [← hsub]
  rw [integral_sub hint₁ hint₂, hG₁, hG₂, sub_neg_eq_add, neg_add_eq_sub,
    ← neg_sub (∫ x, f x * h₁ x * Δ p₁ x ∂μ), ← integral_sub hint₃ hint₄]
  simp_rw [hrhs]

/-- **Integration by parts for the antisymmetric commutator `f (Δ p * h - p * Δ h)`.**
For `p` and `h` that are `C²` near `tsupport f` and a compactly supported `C²` test function `f`,
`∫ f (Δ p * h - p * Δ h) = -2 * ∫ h ⟪∇ p, ∇ f⟫ - ∫ h p Δ f`. -/
theorem integral_mul_laplacian_sub_mul_laplacian {f p h : E → ℝ}
    (hp : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 p x) (hh : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 h x)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ x, f x * (Δ p x * h x - p x * Δ h x) ∂μ =
      -2 * ∫ x, h x * ⟪∇ p x, ∇ f x⟫_ℝ ∂μ - ∫ x, h x * p x * Δ f x ∂μ := by
  obtain ⟨p₁, hp₁, -, hp₁p⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 2 hp
  obtain ⟨h₁, hh₁, -, hh₁h⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 2 hh
  have hf₁ : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hgrad_sub : tsupport (∇ f) ⊆ tsupport f :=
    closure_minimal (Function.support_subset_iff'.2 fun _ hx ↦ gradient_of_notMem_tsupport hx)
      (isClosed_tsupport f)
  have hint {a b : E → ℝ} (ha : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 a x)
      (hb : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 b x) :
      Integrable (fun x ↦ b x * ⟪∇ a x, ∇ f x⟫_ℝ) μ := by
    have hba : ContinuousOn (fun x ↦ b x • ∇ a x) (tsupport f) :=
      ContinuousOn.smul (fun x hx ↦ (hb x hx).continuousAt.continuousWithinAt)
        fun x hx ↦
          ((ha x hx).gradient_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    simpa only [Function.comp_apply, innerSL_apply_apply, real_inner_smul_left] using
      (hf₁.continuous_gradient one_ne_zero).integrable_clm_apply_of_continuousOn (μ := μ)
        hfc.gradient hgrad_sub ((innerSL ℝ).continuous.comp_continuousOn hba)
  have hintA := hint hp hh
  have hintB := hint hh hp
  have hLHS := integral_mul_inner_sub_mul_inner (μ := μ) hp₁ hh₁ hf hfc hp₁p hh₁h hintA hintB
  have hintC : Integrable (fun x ↦ h x * p x * Δ f x) μ := by
    have hhp : ContinuousOn (fun x ↦ h x * p x) (tsupport f) :=
      ContinuousOn.mul (fun x hx ↦ (hh x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hp x hx).continuousAt.continuousWithinAt)
    simpa only [smul_eq_mul] using
      hf.continuous_laplacian.integrable_smul_of_continuousOn (μ := μ) hfc.laplacian
        (tsupport_laplacian_subset f) hhp
  have hibp := integral_mul_inner_gradient_eq_neg_integral_mul (μ := μ)
    (fun x hx ↦ (hp x hx).of_le one_le_two) (fun x hx ↦ (hh x hx).of_le one_le_two) hf hfc
  have hadd : ∫ x, h x * (⟪∇ p x, ∇ f x⟫_ℝ + p x * Δ f x) ∂μ =
      ∫ x, h x * ⟪∇ p x, ∇ f x⟫_ℝ ∂μ + ∫ x, h x * p x * Δ f x ∂μ := by
    simpa only [mul_add, mul_assoc] using integral_add hintA hintC
  linarith

/-- **The weighted energy identity.** For a compactly supported `C²` function `u` and a weight `ρ`
that is `C²` at every point of the support of `u`,
`∫ ρ ‖∇u‖² = (∫ u² Δρ) / 2 - ∫ ρ u Δu`. The weight may have any sign, and nothing is assumed about
it away from the support of `u`. -/
theorem integral_mul_norm_gradient_sq_eq {u ρ : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) (hρ : ∀ x ∈ tsupport u, ContDiffAt ℝ 2 ρ x) :
    ∫ x, ρ x * ‖∇ u x‖ ^ 2 ∂μ =
      (∫ x, u x ^ 2 * Δ ρ x ∂μ) / 2 - ∫ x, ρ x * u x * Δ u x ∂μ := by
  have hA := integral_mul_inner_gradient_eq_neg_integral_mul (μ := μ) (p := ρ) (h := u)
    (fun x hx ↦ (hρ x hx).of_le one_le_two) (fun x _ ↦ hu.contDiffAt.of_le one_le_two) hu hc
  have hB := integral_mul_laplacian_sub_mul_laplacian (μ := μ) (p := ρ) (h := u) hρ
    (fun x _ ↦ hu.contDiffAt) hu hc
  -- Every integrand is `u` times a function that is continuous on the support of `u`.
  have hint {g : E → ℝ} (hg : ContinuousOn g (tsupport u)) : Integrable (fun x ↦ u x * g x) μ :=
    hu.continuous.integrable_mul_of_continuousOn hc subset_rfl hg
  have hρc : ContinuousOn ρ (tsupport u) := fun x hx ↦ (hρ x hx).continuousAt.continuousWithinAt
  have hi₁ : Integrable (fun x ↦ u x * ⟪∇ ρ x, ∇ u x⟫_ℝ) μ :=
    hint <| ContinuousOn.inner (fun x hx ↦
      ((hρ x hx).gradient_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
      ((hu.of_le one_le_two).continuous_gradient one_ne_zero).continuousOn
  have hi₂ : Integrable (fun x ↦ u x * (ρ x * Δ u x)) μ :=
    hint (hρc.mul hu.continuous_laplacian.continuousOn)
  have hi₃ : Integrable (fun x ↦ u x * (Δ ρ x * u x)) μ :=
    hint <| ContinuousOn.mul (fun x hx ↦ (hρ x hx).continuousAt_laplacian.continuousWithinAt)
      hu.continuous.continuousOn
  simp only [mul_add, real_inner_self_eq_norm_sq] at hA
  simp only [mul_sub, mul_assoc] at hB
  rw [integral_add hi₁ hi₂] at hA
  rw [integral_sub hi₃ hi₂] at hB
  have h₁ (x : E) : u x ^ 2 * Δ ρ x = u x * (Δ ρ x * u x) := by ring
  have h₂ (x : E) : ρ x * u x * Δ u x = u x * (ρ x * Δ u x) := by ring
  simp_rw [h₁, h₂]
  linarith

/-- On a ball, the Laplacian of a `C²` function plus an integrable function is integrable. -/
private theorem integrableOn_laplacian_add_ball {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hgi : Integrable g μ) (r : ℝ) : IntegrableOn (fun x ↦ Δ f x + g x) (ball 0 r) μ :=
  ((hf.continuous_laplacian.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall).add hgi.integrableOn

/-- The mass of `Δ f + g` on a ball is bounded using a cutoff `χ` that is `1` on the ball and
whose Laplacian is at most `C / R ^ 2`, when `Δ f + g` is nonnegative: both derivatives move to
the cutoff by Green's identity, so no first-derivative integrability is needed. -/
private theorem integral_ball_laplacian_add_le {f g χ : E → ℝ} {C R : ℝ}
    (hf : ContDiff ℝ 2 f) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hle : ∀ x, -g x ≤ Δ f x) (hC0 : 0 ≤ C) (hR : 1 ≤ R) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ1 : ∀ x, ‖x‖ < R → χ =ᶠ[nhds x] fun _ ↦ 1)
    (hΔ : ∀ x, ‖Δ χ x‖ ≤ C / R ^ 2) (hχrange : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in ball 0 R, (Δ f x + g x) ∂μ ≤ C * (∫ x, ‖f x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ := by
  let k := fun x ↦ Δ f x + g x
  have hk0 : ∀ x, 0 ≤ k x := fun x ↦ by dsimp [k]; linarith [hle x]
  have hχg : Integrable (fun x ↦ χ x * g x) μ :=
    hgi.bdd_mul hχ.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχrange x).1]
      exact (hχrange x).2)
  have hχΔ : Integrable (fun x ↦ χ x * Δ f x) μ :=
    (hχ.continuous.mul hf.continuous_laplacian).integrable_of_hasCompactSupport hχc.mul_right
  have hχk : Integrable (fun x ↦ χ x * k x) μ := by
    simpa only [k, mul_add, Pi.add_def] using hχΔ.add hχg
  have hΔf : Integrable (fun x ↦ Δ χ x * f x) μ :=
    ((hχ.of_le (by simp)).continuous_laplacian.mul hf.continuous)
      |>.integrable_of_hasCompactSupport hχc.laplacian.mul_right
  have hgreen : ∫ x, χ x * Δ f x ∂μ = ∫ x, Δ χ x * f x ∂μ := by
    let φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
      ⟨χ, hχ.of_le (by simp), hχc, Set.subset_univ _⟩
    exact (hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ).symm
  have hbound (x : E) : Δ χ x * f x ≤ C * ‖f x‖ := by
    calc
      Δ χ x * f x ≤ ‖Δ χ x‖ * ‖f x‖ := by
        simpa only [Real.norm_eq_abs, abs_mul] using le_abs_self (Δ χ x * f x)
      _ ≤ C * ‖f x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (hΔ x).trans (div_le_self hC0 (one_le_pow₀ hR))
  calc
    ∫ x in ball 0 R, k x ∂μ ≤ ∫ x, χ x * k x ∂μ := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_mono
        ((integrableOn_laplacian_add_ball hf hgi R).integrable_indicator measurableSet_ball) hχk
      intro x
      by_cases hx : x ∈ ball (0 : E) R
      · simp only [Set.indicator_of_mem hx, (hχ1 x (mem_ball_zero_iff.mp hx)).self_of_nhds,
          one_mul]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hx]
        exact mul_nonneg (hχrange x).1 (hk0 x)
    _ = (∫ x, Δ χ x * f x ∂μ) + ∫ x, χ x * g x ∂μ := by
      simp_rw [k, mul_add]
      rw [integral_add hχΔ hχg, hgreen]
    _ ≤ (∫ x, C * ‖f x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ := by
      apply add_le_add (integral_mono hΔf (hfi.norm.const_mul C) hbound)
      apply integral_mono hχg hgi.norm
      intro x
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hχrange x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχrange x).2)
    _ = _ := by rw [integral_const_mul]

/-- An integrable `C²` function with an integrable lower bound on its Laplacian has
an integrable Laplacian. No bounds on its first derivatives at infinity are required. -/
theorem integrable_laplacian_of_integrable_of_le {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hle : ∀ x, -g x ≤ Δ f x) : Integrable (Δ f) μ := by
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  have hC0 : 0 ≤ C := by
    obtain ⟨χ, -, -, -, -, -, hΔ, -⟩ := hC 1 zero_lt_one
    simpa using (norm_nonneg (Δ χ 0)).trans (hΔ 0)
  have hR : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  -- Bound the mass on expanding balls by the same constant, using nonnegative cutoffs.
  have hki : Integrable (fun x ↦ Δ f x + g x) μ := by
    apply (aecover_ball (μ := μ) (x := (0 : E)) hR).integrable_of_integral_bounded_of_nonneg_ae
        (C * (∫ x, ‖f x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ)
        (fun n ↦ integrableOn_laplacian_add_ball hf hgi (n + 1))
        (ae_of_all μ fun x ↦ by linarith [hle x])
    apply Filter.Eventually.of_forall
    intro n
    obtain ⟨χ, hχ, hχc, hχ1, -, -, hΔ, hχrange⟩ := hC (n + 1) (by positivity)
    exact integral_ball_laplacian_add_le hf hfi hgi hle hC0
      (by simp) hχ hχc hχ1 hΔ hχrange
  simpa only [Pi.sub_def, add_sub_cancel_right] using hki.sub hgi

/-- If `f` is an integrable `C²` function and `Δ f` is integrable, then `∫ Δ f = 0`; no decay
of the first derivatives of `f` at infinity is assumed. The statement omits the integrability of
`Δ f` because the Bochner integral of a non-integrable function is `0` anyway. -/
theorem integral_laplacian_eq_zero_of_integrable (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f μ) : ∫ x, Δ f x ∂μ = 0 := by
  by_cases hΔ : Integrable (Δ f) μ
  swap
  · exact integral_undef hΔ
  -- Against the dilated cutoffs `χ_R`, both derivatives move to the cutoff, whose Laplacian is
  -- `O(R⁻²)`.
  obtain ⟨C, hC⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  choose χ hχ hχc hχ1 _ _ hΔχ hχr using fun n : ℕ ↦ hC (n + 1) (by positivity)
  -- `∫ χₙ Δf → ∫ Δf` by dominated convergence, since `χₙ = 1` on the ball of radius `n + 1`.
  have h₁ : Tendsto (fun n ↦ ∫ x, χ n x • Δ f x ∂μ) atTop (𝓝 (∫ x, Δ f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Δ f x‖)
      (fun n ↦ (hχ n).continuous.aestronglyMeasurable.smul hΔ.aestronglyMeasurable) hΔ.norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχr n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχr n x).2
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [(hχ1 n x (by linarith)).self_of_nhds, one_smul]
  -- By Green's identity `∫ χₙ Δf = ∫ Δχₙ f`, which is at most `C / (n + 1)² ∫ ‖f‖`.
  have h₂ : Tendsto (fun n ↦ ∫ x, χ n x • Δ f x ∂μ) atTop (𝓝 0) := by
    have hgreen (n : ℕ) : ∫ x, χ n x • Δ f x ∂μ = ∫ x, Δ (χ n) x • f x ∂μ := by
      let φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤ :=
        ⟨χ n, (hχ n).of_le (by simp), hχc n, Set.subset_univ _⟩
      exact (hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ).symm
    have hle (n : ℕ) : ‖∫ x, χ n x • Δ f x ∂μ‖ ≤ C * (∫ x, ‖f x‖ ∂μ) / ((n : ℝ) + 1) ^ 2 := by
      rw [hgreen, mul_div_right_comm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hΔχ n x) (norm_nonneg _)
    refine squeeze_zero_norm hle (tendsto_const_nhds.div_atTop ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique h₁ h₂

/-- The integral of the Laplacian of a compactly supported `C²` function vanishes. -/
theorem integral_laplacian_eq_zero_of_hasCompactSupport (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : ∫ x, Δ f x ∂μ = 0 :=
  integral_laplacian_eq_zero_of_integrable hf (hf.continuous.integrable_of_hasCompactSupport hc)

/-- The common computation behind `TauCeti.integrable_norm_gradient_sq_div` and
`TauCeti.integral_norm_gradient_sq_div_eq`. -/
private theorem integrable_and_integral_norm_gradient_sq_div_eq {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hg₀ : ∀ x, 0 < g x) (hg₁ : ∀ x, g x ≤ 1)
    (hgi : Integrable (fun x ↦ 1 - g x) μ) (hwi : Integrable (fun x ↦ Real.log (g x)) μ)
    (hΔwi : Integrable (Δ fun x ↦ Real.log (g x)) μ) :
    Integrable (fun x ↦ ‖∇ g x‖ ^ 2 / g x) μ ∧
      ∫ x, ‖∇ g x‖ ^ 2 / g x ∂μ = ∫ x, (1 - g x) * Δ (fun y ↦ Real.log (g y)) x ∂μ := by
  have hw : ContDiff ℝ 2 fun x ↦ Real.log (g x) := hg.log fun x ↦ (hg₀ x).ne'
  have hgΔwi : Integrable (fun x ↦ Δ (fun y ↦ Real.log (g y)) x * g x) μ :=
    hΔwi.mul_bdd hg.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg₀ x).le]; exact hg₁ x)
  -- `Δ g = g Δ log g + ‖∇g‖² / g`, and `Δ (g - 1) = Δ g`.
  have hΔg (x : E) : Δ g x = g x * Δ (fun y ↦ Real.log (g y)) x + ‖∇ g x‖ ^ 2 / g x := by
    have := (hg₀ x).ne'
    rw [hg.contDiffAt.laplacian_log this]
    field_simp
    ring
  have hg1 : ContDiff ℝ 2 fun x ↦ g x - 1 := hg.sub contDiff_const
  have hΔg1 (x : E) : Δ (fun x ↦ g x - 1) x = Δ g x := by
    rw [← Pi.sub_def g fun _ ↦ (1 : ℝ), hg.contDiffAt.laplacian_sub contDiffAt_const,
      InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero]
  have hg1i : Integrable (fun x ↦ g x - 1) μ :=
    hgi.neg.congr (.of_forall fun x ↦ by simp only [Pi.neg_apply, neg_sub])
  -- `Δ g ≥ g Δ log g ≥ -|Δ log g|`, so `Δ g` is integrable.
  have hΔgi : Integrable (Δ g) μ := by
    refine (integrable_laplacian_of_integrable_of_le hg1 hg1i hΔwi.norm fun x ↦ ?_).congr
      (.of_forall hΔg1)
    rw [hΔg1, hΔg, Real.norm_eq_abs]
    have hE := div_nonneg (sq_nonneg ‖∇ g x‖) (hg₀ x).le
    have hgΔ : -|Δ (fun y ↦ Real.log (g y)) x| ≤ g x * Δ (fun y ↦ Real.log (g y)) x := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (Δ (fun y ↦ Real.log (g y)) x))
        (hg₀ x).le, mul_le_mul_of_nonneg_right (hg₁ x) (abs_nonneg (Δ (fun y ↦ Real.log (g y)) x))]
    linarith
  have hE (x : E) : ‖∇ g x‖ ^ 2 / g x = Δ g x - Δ (fun y ↦ Real.log (g y)) x * g x := by
    rw [hΔg]; ring
  have h₀ : ∫ x, Δ g x ∂μ = 0 := by
    rw [← integral_congr_ae (.of_forall hΔg1)]
    exact integral_laplacian_eq_zero_of_integrable hg1 hg1i
  have h₁ : ∫ x, Δ (fun y ↦ Real.log (g y)) x ∂μ = 0 :=
    integral_laplacian_eq_zero_of_integrable hw hwi
  refine ⟨(hΔgi.sub hgΔwi).congr (.of_forall fun x ↦ (hE x).symm), ?_⟩
  rw [integral_congr_ae (.of_forall hE), integral_sub hΔgi hgΔwi, h₀,
    integral_congr_ae (.of_forall fun x ↦ (by ring : (1 - g x) * Δ (fun y ↦ Real.log (g y)) x =
      Δ (fun y ↦ Real.log (g y)) x - Δ (fun y ↦ Real.log (g y)) x * g x)),
    integral_sub hΔwi hgΔwi, h₁]

/-- **The energy density of `log g` is integrable.** For a `C²` function `0 < g ≤ 1` such that
`1 - g`, `log g` and `Δ log g` are integrable, `‖∇g‖² / g = g ‖∇ log g‖²` is integrable. Since
`Δ g = g Δ log g + ‖∇g‖² / g ≥ -|Δ log g|`, this follows from
`TauCeti.integrable_laplacian_of_integrable_of_le`, with no decay of the derivatives at
infinity. -/
theorem integrable_norm_gradient_sq_div {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hg₀ : ∀ x, 0 < g x) (hg₁ : ∀ x, g x ≤ 1)
    (hgi : Integrable (fun x ↦ 1 - g x) μ) (hwi : Integrable (fun x ↦ Real.log (g x)) μ)
    (hΔwi : Integrable (Δ fun x ↦ Real.log (g x)) μ) :
    Integrable (fun x ↦ ‖∇ g x‖ ^ 2 / g x) μ :=
  (integrable_and_integral_norm_gradient_sq_div_eq hg hg₀ hg₁ hgi hwi hΔwi).1

/-- **Green's identity for `log g`.** For a `C²` function `0 < g ≤ 1` such that `1 - g`, `log g`
and `Δ log g` are integrable, `∫ ‖∇g‖² / g = ∫ (1 - g) Δ log g`. Since
`Δ g = g Δ log g + ‖∇g‖² / g`, this follows from `∫ Δ g = 0` and `∫ Δ log g = 0`
(`TauCeti.integral_laplacian_eq_zero_of_integrable`), with no decay of the derivatives at
infinity. -/
theorem integral_norm_gradient_sq_div_eq {g : E → ℝ}
    (hg : ContDiff ℝ 2 g) (hg₀ : ∀ x, 0 < g x) (hg₁ : ∀ x, g x ≤ 1)
    (hgi : Integrable (fun x ↦ 1 - g x) μ) (hwi : Integrable (fun x ↦ Real.log (g x)) μ)
    (hΔwi : Integrable (Δ fun x ↦ Real.log (g x)) μ) :
    ∫ x, ‖∇ g x‖ ^ 2 / g x ∂μ = ∫ x, (1 - g x) * Δ (fun y ↦ Real.log (g y)) x ∂μ :=
  (integrable_and_integral_norm_gradient_sq_div_eq hg hg₀ hg₁ hgi hwi hΔwi).2

end TauCeti
