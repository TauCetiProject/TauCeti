/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.PDE.Incompressible.OseenKernel.LerayProjection
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix

/-!
# The adjoint of convolution with the Oseen kernel

On a finite-dimensional real inner product space `E`, convolution with the Oseen kernel `O_t`
(`TauCeti.oseenConvolutionL`) is the operator `e^{tΔ} ℙ div` on matrix fields in `L²`. This file
identifies its adjoint on the solenoidal fields: for `t > 0`, a matrix field `G ∈ L²` and a
solenoidal field `φ ∈ L²_σ`,

`⟪O_t ⋆ G, φ⟫ = -∫ ⟪G, ∇(e^{tΔ} φ)⟫_HS`,

with matrices paired by the Hilbert–Schmidt inner product
(`TauCeti.inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner`). Formally this is
`⟪e^{tΔ} ℙ div G, φ⟫ = ⟪div G, e^{tΔ} φ⟫ = -⟪G, ∇ e^{tΔ} φ⟫`, but `div G` need not be a function.

The identity bounds `⟪O_t ⋆ G, φ⟫` by `‖G‖₂ ‖∇ e^{tΔ} φ‖₂`. Since `∫₀^∞ ‖∇ e^{tΔ} φ‖₂² dt` is
finite, this controls the Duhamel integral `∫₀ᵗ O_{t-s} ⋆ F(s) ds` of a matrix field
`F ∈ L²(0, T; L²)` in the weak sense, although the operator norms `‖O_t ⋆ ·‖ ∼ t^{-1/2}` are not
square integrable at `t = 0`. This is how the forcing `div F` enters Duhamel's formula for the
Stokes system.

## Main declarations

* `TauCeti.oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff`: `O_t ⋆ G = ℙ e^{tΔ} g`
  for a `C¹` matrix field `G` whose divergence `g = ∑ᵢ ∂ᵢG eᵢ` lies in `L²`.
* `TauCeti.inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner`: the adjoint identity.

## The argument

Both sides of the adjoint identity are continuous and linear in `G ∈ L²`, so it suffices to treat
a smooth compactly supported `G`, by density. Such a `G` has the divergence
`div G = ∑ᵢ ∂ᵢG eᵢ ∈ L²`, so `O_t ⋆ G = ℙ e^{tΔ} div G`. Since `ℙ` and `e^{tΔ}` are self-adjoint
and `ℙ φ = φ`, the pairing with `φ` is `⟪div G, e^{tΔ} φ⟫`, and integration by parts
(`TauCeti.HasWeakFDerivOn.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv`) turns it
into `-∫ ⟪G, ∇ e^{tΔ} φ⟫_HS`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`O_t ⋆ G = ℙ e^{tΔ} div G` for a `C¹` matrix field.** Let `G : E → E →L[ℝ] E` be `C¹`, and
let `G` and its divergence `∑ᵢ ∂ᵢG eᵢ` in the second index, for an orthonormal basis `eᵢ`, lie in
`L²`, as the classes `Gₗ` and `g`. Then for every `t > 0`, convolution of `G` with the Oseen kernel
is the Leray projection of `e^{tΔ} g`. -/
theorem oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff {t : ℝ≥0} (ht : t ≠ 0)
    {G : E → E →L[ℝ] E} (hG : ContDiff ℝ 1 G) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Gₗ : Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hGₗ : Gₗ =ᵐ[volume] G)
    {g : Lp E 2 (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ ∑ i, fderiv ℝ G x (b i) (b i)) :
    oseenConvolutionL le_rfl (t : ℝ) Gₗ =
      lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t g) := by
  have hdiv (a : E) : HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (Gₗ x) a)
      fun x ↦ ⟪a, g x⟫_ℝ :=
    (hG.contDiffOn.hasWeakDivergenceOn_adjoint_apply b a).congr_ae
      (ae_restrict_of_ae (hGₗ.mono fun x hx ↦ by simp only [hx]))
      (ae_restrict_of_ae (hg.mono fun x hx ↦ by simp only [hx]))
  exact Lp.ext ((coeFn_oseenConvolutionL le_rfl (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)) Gₗ).trans
    (coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution ht (Lp.memLp Gₗ) g hdiv).symm)

/-- The adjoint identity for a `C¹` compactly supported matrix field `G`, in the form
`⟪O_t ⋆ G, φ⟫ = -∫ ⟪G, D⟫_HS` with `D` a weak derivative of `e^{tΔ} φ`. -/
private theorem inner_oseenConvolutionL_toLp_eq {t : ℝ≥0} (ht : t ≠ 0) {G : E → E →L[ℝ] E}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) {φ : Lp E 2 (volume : Measure E)}
    (hφ : φ ∈ solenoidalLp E 2 volume) {D : E → E →L[ℝ] E}
    (hφD : HasWeakFDerivOn volume ⊤ (heatSemigroup ENNReal.ofNat_ne_top t φ) D) :
    ⟪oseenConvolutionL le_rfl (t : ℝ)
        ((hG.continuous.memLp_of_hasCompactSupport hGc (p := 2) (μ := volume)).toLp G), φ⟫_ℝ =
      -∫ x, (G x).hilbertSchmidtInner (D x) := by
  set b := stdOrthonormalBasis ℝ E
  set d : E → E := fun x ↦ ∑ i, fderiv ℝ G x (b i) (b i)
  have hdc : Continuous d := continuous_finsetSum _ fun i _ ↦
    ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hdcs : HasCompactSupport d := by
    refine (hGc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E →L[ℝ] E ↦ ∑ i, A (b i) (b i)) ?_
    simp
  have hdm := hdc.memLp_of_hasCompactSupport hdcs (p := 2) (μ := volume)
  have hsym := (isSelfAdjoint_heatSemigroup (H := E) t).isSymmetric (hdm.toLp d) φ
  simp only [coe_coe] at hsym
  rw [oseenConvolutionL_eq_lerayProjection_heatSemigroup_of_contDiff ht hG b (MemLp.coeFn_toLp _)
      hdm.coeFn_toLp, inner_lerayProjection_left_eq_right, lerayProjection_eq_self_iff.2 hφ, hsym,
    L2.inner_def,
    hφD.integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv hG hGc (by simp) b, neg_neg]
  exact integral_congr_ae (hdm.coeFn_toLp.mono fun x hx ↦ by simp only [hx, d])

/-- **The adjoint of `e^{tΔ} ℙ div`.** For `t > 0`, a matrix field `G ∈ L²` and a solenoidal
field `φ ∈ L²_σ`, let `D ∈ L²` be a weak derivative of `e^{tΔ} φ`. Then

`⟪O_t ⋆ G, φ⟫ = -∫ ⟪G, D⟫_HS`,

where `O_t ⋆ G` is convolution with the Oseen kernel and matrices are paired by the
Hilbert–Schmidt inner product. -/
theorem inner_oseenConvolutionL_eq_neg_integral_hilbertSchmidtInner {t : ℝ≥0} (ht : t ≠ 0)
    (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) {φ : Lp E 2 (volume : Measure E)}
    (hφ : φ ∈ solenoidalLp E 2 volume) {D : E → E →L[ℝ] E} (hD : MemLp D 2 volume)
    (hφD : HasWeakFDerivOn volume ⊤ (heatSemigroup ENNReal.ofNat_ne_top t φ) D) :
    ⟪oseenConvolutionL le_rfl (t : ℝ) G, φ⟫_ℝ = -∫ x, (G x).hilbertSchmidtInner (D x) := by
  set P := (hilbertSchmidtInnerSL (W := E) (V := E)).lpPairing (volume : Measure E) 2 2
  have hP (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
      ∫ x, (G x).hilbertSchmidtInner (D x) = P G (hD.toLp D) := by
    rw [lpPairing_eq_integral]
    refine integral_congr_ae (hD.coeFn_toLp.mono fun x hx ↦ ?_)
    simp only [hx, hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply]
  -- Both sides are continuous in `G`; it suffices to check smooth compactly supported fields.
  set S : Set (Lp (E →L[ℝ] E) 2 (volume : Measure E)) :=
    {G | ∃ (g : E → E →L[ℝ] E) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g),
      G = (hg.continuous.memLp_of_hasCompactSupport hgc (p := 2)
        (μ := (volume : Measure E))).toLp g}
  have hS : S ⊆ {G | ⟪oseenConvolutionL le_rfl (t : ℝ) G, φ⟫_ℝ = -P G (hD.toLp D)} := by
    rintro _ ⟨g, hg, hgc, rfl⟩
    rw [Set.mem_ofPred_eq, ← hP, inner_oseenConvolutionL_toLp_eq ht hg hgc hφ hφD]
    congr 1
    exact integral_congr_ae ((MemLp.coeFn_toLp (hg.continuous.memLp_of_hasCompactSupport hgc)).mono
      fun x hx ↦ (congrArg (fun A ↦ A.hilbertSchmidtInner (D x)) hx).symm)
  have hclosed : IsClosed {G | ⟪oseenConvolutionL le_rfl (t : ℝ) G, φ⟫_ℝ = -P G (hD.toLp D)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hdense : G ∈ closure S := by
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨g, hgc, hg, hgε⟩ := (Lp.memLp G).exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two
      (half_pos hε)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    refine ⟨_, ⟨g, hg1, hgc, rfl⟩, ?_⟩
    rw [Lp.dist_def, eLpNorm_congr_ae ((MemLp.coeFn_toLp
      (hg1.continuous.memLp_of_hasCompactSupport hgc)).mono fun x hx ↦ by
        exact congrArg (G x - ·) hx)]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hgε).trans_lt (half_lt_self hε)
  rw [hP]
  exact closure_minimal hS hclosed hdense

end TauCeti
