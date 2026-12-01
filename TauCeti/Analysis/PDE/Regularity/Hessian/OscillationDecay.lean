/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Ball
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Mean oscillation of the Hessian for constant coefficients

Let `A` be a constant coefficient matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ`, `0 < λ`, and let
`u ∈ W^{2,p}(Ω)`, `1 ≤ p ≤ ∞`, be a strong solution of the homogeneous equation

`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on an open set `Ω ⊆ ℝⁿ`.

This file shows that `u` agrees almost everywhere with a smooth function `g` solving the equation
classically on `Ω` (`TauCeti.PDE.exists_contDiffOn_ae_eq_and_sum_smul_fderiv_fderiv_eq_zero`), and
that the `L¹` mean oscillation of its weak Hessian `D²u` decays on concentric balls
`B_ρ ⊆ B_R ⊆ Ω` one order faster than the volume:

`∫_{B_ρ} ‖D²u - (D²u)_ρ‖ ≤ C (Λ / λ)^((n + 1) / 2) (ρ / R)^(n + 1) ∫_{B_R} ‖D²u - c‖`

for every constant `c`, with `C = 2^(3n + 4) (n + 1)` and `ξᵀ A ξ ≤ Λ ‖ξ‖²`
(`TauCeti.PDE.setIntegral_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero`).
In averaged form, `⨍_{B_ρ} ‖D²u - (D²u)_ρ‖ ≤ C (Λ / λ)^((n + 1) / 2) (ρ / R) ⨍_{B_R} ‖D²u - c‖`
(`TauCeti.PDE.setAverage_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero`).

No integrability of `D²u` beyond `L^p` with `p ≥ 1` is assumed, and the right-hand side involves
only the `L¹` norm. Both are the case `γ = 1` of the `L^γ` decay below.

The `L^γ` mean oscillation decays in the same way for every `γ ≥ 1`, in averaged form:

`⨍_{B_ρ} ‖D²u - (D²u)_ρ‖^γ ≤ (C (Λ / λ)^((n + 1) / 2) ρ / R)^γ ⨍_{B_R} ‖D²u - c‖^γ`

with `C = 2^(3n + 4) (n + 1)`, whenever `‖D²u - c‖^γ` is integrable on `B_R` (in the
`TauCeti.PDE` namespace,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`).
This is the decay of the frozen problem in Krylov's mean oscillation estimates in `L^γ`, which give
the `W^{2,q}` theory with coefficients of vanishing mean oscillation for every `q > γ`; with
`1 < γ < q ≤ 2` it reaches the range where the solutions need not have square integrable second
derivatives and the `L²` decay
(`TauCeti.PDE.setIntegral_ball_norm_iteratedGradient_sub_setAverage_sq_le_add_of_sum_mul_inner_eq`)
does not apply.

With a right-hand side, for `1 < γ` and no equation assumed on `u ∈ W^{2,s}(Ω)`, `Ω ⊆ ℝ^{n+1}`,
`γ ≤ s`, the file also proves the one-ball estimate

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖^γ ≤ K κ^(-γ) ⨍_{B_{κρ}} ‖D²u‖^γ`
`  + K κ^(n + 1) ⨍_{B_{κρ}} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`

for `B_{κρ} ⊆ Ω`, `κ ≥ 1` and `A` uniformly elliptic with constants `λ, Λ`, with `K` depending
only on `n`, `γ`, `λ` and `Λ`
(`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le`).
On `B_{κρ}` it splits `u` into a solution of the homogeneous equation, to which the decay applies,
and the solution of the `W^{2,γ}` Dirichlet problem on the ball with datum `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`
(`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`). Freezing
variable coefficients at `A` turns it into the one-ball estimate of Krylov's sharp function method
in `L^γ`.

## The argument

Only the symmetric part of `A` enters, and a linear change of variables `e` with
`Δ (φ ∘ e) = (∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼφ) ∘ e` for smooth `φ`
(`TauCeti.PDE.exists_continuousLinearEquiv_laplacian_comp_eq`) turns the operator into the
Laplacian.

* **Weyl's lemma.** For a test function `φ` on `e⁻¹(Ω)`, the test function `ψ = φ ∘ e⁻¹` on `Ω`
  has `Δφ ∘ e⁻¹ = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼψ`, and integrating by parts twice
  (`TauCeti.Wkp.integral_sum_smul_fderiv_fderiv_smul_value_eq_sum_mul_inner_iteratedGradient`)
  gives
  `∫ Δφ (u ∘ e) d(μ.map e⁻¹) = ∫ ψ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu dμ = 0`; the Haar measure `μ.map e⁻¹`, which `e`
  carries to `μ`, avoids the Jacobian of `e`. So `u ∘ e` is weakly harmonic, hence harmonic up to
  a null set (`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`).
* **Decay.** The weak Hessian of `u` is then the classical Hessian `D²g` almost everywhere
  (`TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn`). Its composite with `e` is the derivative
  of the harmonic field `∇g ∘ e` followed by `e⁻¹`, so it is harmonic
  (`InnerProductSpace.HarmonicOnNhd.fderiv`), and the `L^γ` decay of harmonic functions after a
  linear change of variables
  (`TauCeti.setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp`) applies, with
  `‖e⁻¹‖ ≤ λ^(-1/2)` and `‖e‖ ≤ Λ^(1/2)`.

## References

* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. 199 (2011), 889–941 (mean oscillation estimates of
  the frozen problem in `L^q`, `q > 1`).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008, Chapter 6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.1 (reduction of a constant-coefficient operator to the Laplacian).
-/

public section

open InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped ContDiff Distributions Gradient Laplacian Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p : ENNReal} [Fact (1 ≤ p)] {lam Lam : ℝ}

/-- The weak half of Weyl's lemma for `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ`: if the linear automorphism `e` turns the
operator into the Laplacian, then for a strong solution `u ∈ W^{2,p}(Ω)` of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0`
the composite `u ∘ e` is weakly harmonic on `e⁻¹(Ω)` for the Haar measure `μ.map e⁻¹`, which `e`
carries to `μ`. -/
private theorem weaklyHarmonicOn_value_comp {e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι}
    (he : ∀ (v : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι), ContDiffAt ℝ 2 v (e y) →
      Δ (v ∘ e) y = ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ v) (e y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (u : Wkp mu Omega p 2)
    (heq : ∀ᵐ x ∂mu.restrict Omega, ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) :
    WeaklyHarmonicOn (mu.map e.symm) ⟨e ⁻¹' Omega, Omega.isOpen.preimage e.continuous⟩
      ((Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) ∘ e) := by
  set f : EuclideanSpace ℝ ι → ℝ := (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ)
  set Omega' : Opens (EuclideanSpace ℝ ι) := ⟨e ⁻¹' Omega, Omega.isOpen.preimage e.continuous⟩
  have hmaps : Set.MapsTo e Omega' Omega := fun _ hy => hy
  have hmp : MeasurePreserving e (mu.map e.symm) mu := e.measurePreserving_map_symm mu
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hf : LocallyIntegrableOn f Omega mu := Wkp.locallyIntegrableOn_value 2 u
  refine weaklyHarmonicOn_iff.2 ⟨?_, fun φ => ?_⟩
  · refine (locallyIntegrableOn_iff Omega'.isOpen.isLocallyClosed).2 fun K hKΩ hK => ?_
    have hK' : IntegrableOn f (e '' K) mu :=
      hf.integrableOn_compact_subset (Set.image_subset_iff.2 hKΩ) (hK.image e.continuous)
    simpa [Set.preimage_image_eq K e.injective] using
      (hmp.integrableOn_comp_preimage hemb (f := f) (s := e '' K)).2 hK'
  set ψ : 𝓓(Omega, ℝ) := ContinuousLinearEquiv.transportTestFunction ℝ e hmaps φ
  have hψe : (ψ : EuclideanSpace ℝ ι → ℝ) ∘ e = φ := funext fun y => by simp [ψ]
  -- `Δφ ∘ e⁻¹` is the operator applied to the test function `ψ = φ ∘ e⁻¹` on `Ω`.
  have hΔ : ∀ x, Δ (φ : EuclideanSpace ℝ ι → ℝ) (e.symm x) =
      ∑ i, ∑ j, A i j • fderiv ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ ι → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun x => by
    have h := he ψ (e.symm x) (ψ.contDiff.contDiffAt.of_le (by simp))
    rwa [hψe, ContinuousLinearEquiv.apply_symm_apply] at h
  calc ∫ y, Δ (φ : EuclideanSpace ℝ ι → ℝ) y • (f ∘ e) y ∂(mu.map e.symm)
      = ∫ x, Δ (φ : EuclideanSpace ℝ ι → ℝ) (e.symm x) • f x ∂mu := by
        simpa using
          hmp.integral_comp hemb fun x => Δ (φ : EuclideanSpace ℝ ι → ℝ) (e.symm x) • f x
    _ = ∫ x, (ψ : EuclideanSpace ℝ ι → ℝ) x • ∑ i, ∑ j, A i j *
          ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ∂mu := by
        simp_rw [hΔ]
        exact Wkp.integral_sum_smul_fderiv_fderiv_smul_value_eq_sum_mul_inner_iteratedGradient A
          (fun i => EuclideanSpace.single i 1) u ψ
    _ = 0 := by
        rw [← setIntegral_smul_eq_integral_smul]
        exact (integral_congr_ae (g := fun _ => (0 : ℝ))
          (heq.mono fun x hx => by simp [hx])).trans (by simp)

/-- **Strong solutions of constant-coefficient equations are smooth.** Let `A` be a square
matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ`, `0 < λ`, and let `u ∈ W^{2,p}(Ω)` solve
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on the open set `Ω`, with `∂ᵢ∂ⱼu = ⟪D²u eᵢ, eⱼ⟫` the entries
of the weak Hessian. Then `u` agrees almost everywhere on `Ω` with a function `g` that is smooth
on `Ω` and solves `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼg = 0` classically there. This is Weyl's lemma for the operator
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ`, for strong solutions in `W^{2,p}` with any `p ≥ 1`. -/
theorem exists_contDiffOn_ae_eq_and_sum_smul_fderiv_fderiv_eq_zero (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (u : Wkp mu Omega p 2)
    (heq : ∀ᵐ x ∂mu.restrict Omega, ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] g ∧
      ∀ x ∈ Omega, ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
  -- The operator is the Laplacian in the coordinates given by a linear automorphism `e`; an upper
  -- bound on the quadratic form, which `e` requires, is the norm of the attached bilinear form.
  have hA' := toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A
  obtain ⟨e, -, -, -, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA hA'
  have hmp : MeasurePreserving e (mu.map e.symm) mu := e.measurePreserving_map_symm mu
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  -- Weyl's lemma gives a harmonic `h` with `u ∘ e = h` almost everywhere; then `g = h ∘ e⁻¹`.
  obtain ⟨h, hh, hfh⟩ := (weaklyHarmonicOn_value_comp he u heq).exists_harmonicOnNhd_ae_eq
  -- Name the representative of `u`, so that the measure in its type can be rewritten.
  set f : EuclideanSpace ℝ ι → ℝ := (Wkp.value 2 u : EuclideanSpace ℝ ι → ℝ)
  have hmem : ∀ x ∈ Omega, e.symm x ∈ e ⁻¹' (Omega : Set (EuclideanSpace ℝ ι)) := fun x hx => by
    simpa using hx
  have han : ∀ x ∈ Omega, AnalyticAt ℝ (h ∘ e.symm) x := fun x hx =>
    (hh _ (hmem x hx)).analyticAt.comp
      ((e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).analyticAt x)
  refine ⟨h ∘ e.symm, fun x hx => (han x hx).contDiffAt.contDiffWithinAt, ?_, fun x hx => ?_⟩
  · rw [Filter.EventuallyEq, ← (hmp.restrict_preimage_emb hemb Omega).map_eq, hemb.ae_map_iff]
    filter_upwards [hfh] with y hy
    simpa using hy
  · have hcd : ContDiffAt ℝ 2 (h ∘ e.symm) (e (e.symm x)) := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (han x hx).contDiffAt
    have hΔ := he (h ∘ e.symm) (e.symm x) hcd
    have hcomp : (h ∘ e.symm) ∘ e = h := funext fun y => by simp
    rw [hcomp, ContinuousLinearEquiv.apply_symm_apply, (hh _ (hmem x hx)).2.eq_of_nhds] at hΔ
    exact hΔ.symm

/-- **The Hessian of a constant-coefficient solution is harmonic after a change of variables.**
If `u ∈ W^{2,p}(Ω)` solves `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on `B_R = ball x₀ R ⊆ Ω`, then its
weak Hessian agrees almost everywhere on `B_R` with a field `H` such that `H ∘ e` is harmonic on
`e⁻¹(B_R)`, for a linear automorphism `e` with `‖e⁻¹ x‖ ≤ λ^(-1/2) ‖x‖` and `‖e y‖ ≤ Λ^(1/2) ‖y‖`:
`H` is the Hessian of the smooth representative of `u`. -/
private theorem exists_harmonicOnNhd_comp_and_iteratedGradient_ae_eq (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {R : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0) :
    ∃ (H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
      (e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι),
      (∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖) ∧ (∀ y, ‖e y‖ ≤ √Lam * ‖y‖) ∧
        HarmonicOnNhd (H ∘ e) (e ⁻¹' ball x₀ R) ∧
          Wkp.iteratedGradient 1 u =ᵐ[mu.restrict (ball x₀ R)] H := by
  -- Restrict `u` to `B_R`, where the equation holds, and take its smooth representative `g`.
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hHB : Wkp.iteratedGradient 1 (Wkp.restrictL hB 2 u)
      =ᵐ[mu.restrict (ball x₀ R)] Wkp.iteratedGradient 1 u :=
    Wkp.iteratedGradient_restrictL_ae hB 1 u
  have heqB : ∀ᵐ x ∂mu.restrict (B : Set (EuclideanSpace ℝ ι)), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 (Wkp.restrictL hB 2 u) x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = 0 := by
    filter_upwards [heq, hHB] with x hx h
    rw [h]
    exact hx
  obtain ⟨g, hg, hval, hLg⟩ :=
    exists_contDiffOn_ae_eq_and_sum_smul_fderiv_fderiv_eq_zero hlam hA _ heqB
  have hg2 : ContDiffOn ℝ 2 g (ball x₀ R) := hg.of_le (by simp)
  -- The weak Hessian is the classical Hessian `D²g = D(∇g)` almost everywhere on `B_R`.
  have hU : Wkp.iteratedGradient 1 u =ᵐ[mu.restrict (ball x₀ R)] fderiv ℝ (∇ g) := by
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 _ (hg.of_le (by simp)) hval, hHB]
      with x hx hx'
    rw [← hx', hx, iteratedGradientChain_succ, iteratedGradientChain_zero]
  -- After the change of variables `e`, the Hessian of `g` becomes harmonic: it is the derivative of
  -- the harmonic field `∇g ∘ e`, followed by `e⁻¹`.
  obtain ⟨e, -, hae, hbe, he⟩ := exists_continuousLinearEquiv_laplacian_comp_eq (F := ℝ) hlam hA hA'
  have hW := harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero he isOpen_ball hg2 hLg
  set M : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip
      (e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  have hUe : HarmonicOnNhd (fderiv ℝ (∇ g) ∘ e) (e ⁻¹' ball x₀ R) := by
    convert hW.fderiv.comp_CLM M using 1
    funext y
    ext v
    simp [M, e.comp_right_fderiv]
  exact ⟨_, e, hae, hbe, hUe, hU⟩

/-- **Decay of the `L^γ` mean oscillation of the Hessian for constant coefficients.** Let `A` be
a square matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` and `0 < λ`, and let `u ∈ W^{2,p}(Ω)`, `p ≥ 1`,
solve `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on a ball `B_R = ball x₀ R ⊆ Ω ⊆ ℝⁿ`. Let `1 ≤ γ` and
let `c` be a constant with `‖D²u - c‖^γ` integrable on `B_R`. Then for every `0 ≤ ρ ≤ R`,

`⨍_{B_ρ} ‖D²u - (D²u)_ρ‖^γ ≤ (C (Λ / λ)^((n + 1) / 2) ρ / R)^γ ⨍_{B_R} ‖D²u - c‖^γ`
with `C = 2^(3n + 4) (n + 1)`,

where `(D²u)_ρ` is the average of `D²u` over `B_ρ`. The constant depends only on `n` and the
ellipticity ratio `Λ / λ`. For `1 < γ < 2` this is the decay of the frozen problem in the
mean oscillation estimates in `L^γ` behind the `W^{2,q}` theory for coefficients of small mean
oscillation in the range `1 < q ≤ 2`. -/
theorem setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {ρ R γ : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (hγ : 1 ≤ γ) {c : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hint : IntegrableOn (fun x ↦ ‖Wkp.iteratedGradient 1 u x - c‖ ^ γ) (ball x₀ R) mu)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y ∂mu‖ ^ γ ∂mu ≤
      (2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) *
          √(Lam / lam) ^ (Fintype.card ι + 1) * (ρ / R)) ^ γ *
        ⨍ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ^ γ ∂mu := by
  obtain ⟨H, e, hae, hbe, hUe, hU⟩ :=
    exists_harmonicOnNhd_comp_and_iteratedGradient_ae_eq hlam hA hA' u hball heq
  have hint' : IntegrableOn (fun x ↦ ‖H x - c‖ ^ γ) (ball x₀ R) mu :=
    hint.congr (hU.mono fun x hx ↦ by simp only [hx])
  have hdec := setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp e hae hbe
    (by positivity) hUe hγ hint' hρ hρR
  rw [finrank_euclideanSpace, inv_mul_eq_div, ← Real.sqrt_div' _ hlam.le] at hdec
  have hUρ := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) hU
  have hL : ⨍ x in ball x₀ ρ, ‖Wkp.iteratedGradient 1 u x -
        ⨍ y in ball x₀ ρ, H y ∂mu‖ ^ γ ∂mu =
      ⨍ x in ball x₀ ρ, ‖H x - ⨍ y in ball x₀ ρ, H y ∂mu‖ ^ γ ∂mu :=
    average_congr (hUρ.mono fun x hx ↦ by simp only [hx])
  have hR : ⨍ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ^ γ ∂mu =
      ⨍ x in ball x₀ R, ‖H x - c‖ ^ γ ∂mu :=
    average_congr (hU.mono fun x hx ↦ by simp only [hx])
  rwa [average_congr hUρ, hL, hR]

/-- **Decay of the mean oscillation of the Hessian for constant coefficients, averaged form.**
Let `A` be a square matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` and `0 < λ`, and let `u ∈ W^{2,p}(Ω)`,
`p ≥ 1`, solve `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on a ball `B_R = ball x₀ R ⊆ Ω ⊆ ℝⁿ`. Then for
every constant `c` and every `0 ≤ ρ ≤ R`,

`⨍_{B_ρ} ‖D²u - (D²u)_ρ‖ ≤ C (Λ / λ)^((n + 1) / 2) (ρ / R) ⨍_{B_R} ‖D²u - c‖`
with `C = 2^(3n + 4) (n + 1)`.

This is the case `γ = 1` of
`TauCeti.PDE.setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`,
where the integrability of `‖D²u - c‖` on `B_R` follows from `u ∈ W^{2,p}`. It is the
scale-invariant form in which the mean oscillation of the frozen problem enters the sharp function
method. -/
theorem setAverage_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {ρ R : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (c : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y ∂mu‖ ∂mu ≤
      2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) * √(Lam / lam) ^ (Fintype.card ι + 1) *
        (ρ / R) * ⨍ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ∂mu := by
  have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (fun x ↦ ‖Wkp.iteratedGradient 1 u x - c‖ ^ (1 : ℝ)) (ball x₀ R) mu := by
    simp_rw [Real.rpow_one]
    exact ((((Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure
      (Measure.restrict_mono hball le_rfl)).integrable Fact.out).sub
        (integrableOn_const measure_ball_lt_top.ne)).norm
  simpa only [Real.rpow_one] using
    setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
      hlam hA hA' u hball heq le_rfl hint hρ hρR

/-- **Decay of the `L¹` mean oscillation of the Hessian for constant coefficients.** Let `A` be a
square matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` and `0 < λ`, and let `u ∈ W^{2,p}(Ω)`, `p ≥ 1`,
solve `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on a ball `B_R = ball x₀ R ⊆ Ω ⊆ ℝⁿ`. Then for every
constant `c` and every `0 ≤ ρ ≤ R`, the weak Hessian `D²u` satisfies

`∫_{B_ρ} ‖D²u - (D²u)_ρ‖ ≤ C (Λ / λ)^((n + 1) / 2) (ρ / R)^(n + 1) ∫_{B_R} ‖D²u - c‖`
with `C = 2^(3n + 4) (n + 1)`,

where `(D²u)_ρ` is the average of `D²u` over `B_ρ`. The constant depends only on `n` and the
ellipticity ratio `Λ / λ`. -/
theorem setIntegral_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) (u : Wkp mu Omega p 2)
    {x₀ : EuclideanSpace ℝ ι} {ρ R : ℝ} (hball : ball x₀ R ⊆ Omega)
    (heq : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∑ i, ∑ j, A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (c : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ,
        ‖Wkp.iteratedGradient 1 u x - ⨍ y in ball x₀ ρ, Wkp.iteratedGradient 1 u y ∂mu‖ ∂mu ≤
      2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) * √(Lam / lam) ^ (Fintype.card ι + 1) *
        (ρ / R) ^ (Fintype.card ι + 1) *
          ∫ x in ball x₀ R, ‖Wkp.iteratedGradient 1 u x - c‖ ∂mu := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  have hR : 0 < R := hρ.trans_le hρR
  have hω : 0 < mu.real (ball (0 : EuclideanSpace ℝ ι) 1) := measureReal_ball_pos mu 0 one_pos
  -- Multiply the averaged form by the volumes of the balls.
  have h := setAverage_ball_norm_iteratedGradient_sub_setAverage_le_of_sum_mul_inner_eq_zero
    hlam hA hA' u hball heq c hρ.le hρR
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne,
    ← measure_smul_setAverage _ measure_ball_lt_top.ne, smul_eq_mul, smul_eq_mul,
    mu.addHaar_real_ball_of_pos x₀ hρ, mu.addHaar_real_ball_of_pos x₀ hR, finrank_euclideanSpace]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp
  ring

/-! ### Mean oscillation in `L^γ` with a right-hand side -/

section RightHandSide

open Filter Set
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The constant of the decay estimate for the Hessian of constant-coefficient solutions,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`, in
dimension `n + 1`. -/
private noncomputable def oscConstRpow (n : ℕ) (lam Lam : ℝ) : ℝ :=
  2 ^ (3 * (n + 1) + 4) * (((n + 1 : ℕ) : ℝ) + 1) * √(Lam / lam) ^ (n + 1 + 1)

/-- The constant of the decaying term in the one-ball estimate in `L^γ`. -/
private noncomputable def decayConstRpow (n : ℕ) (lam Lam γ : ℝ) : ℝ :=
  2 ^ γ * 2 ^ (γ - 1) * oscConstRpow n lam Lam ^ γ * 2 ^ (γ - 1)

/-- The constant of the frozen right-hand side in the one-ball estimate in `L^γ` for constant
coefficients; `C` is the constant of the `W^{2,γ}` estimate on balls. -/
private noncomputable def frozenConstRpow (n : ℕ) (lam Lam γ C : ℝ) : ℝ :=
  2 ^ γ * 2 ^ (γ - 1) * (oscConstRpow n lam Lam ^ γ * 2 ^ (γ - 1) + 1) * C ^ γ

/-- **Splitting on one ball.** Let `u ∈ W^{2,s}(Ω)`, `1 < γ ≤ s`, let `C ≥ 0` be a constant
of the `W^{2,γ}` estimate for constant coefficients on balls, and let `A` be elliptic. On a ball
`B_r ⊆ Ω` the Hessian of `u` splits as `D²u = D²h + D²w` with `h, w ∈ W^{2,γ}(B_r)`, where `h`
solves the homogeneous equation `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼh = 0` and `w` solves the Dirichlet problem with datum
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`, so that `⨍_{B_r} ‖D²w‖^γ ≤ C^γ ⨍_{B_r} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`. -/
private theorem exists_iteratedGradient_ae_eq_add {lam Lam C γ : ℝ} (hC0 : 0 ≤ C) (hγ : 1 < γ)
    [Fact (1 ≤ ENNReal.ofReal γ)]
    (hC : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ‖matrixBilinearForm A‖ ≤ Lam →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ), 0 < R →
      ∀ Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))),
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R →
      ∀ f : Lp ℝ (ENNReal.ofReal γ)
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega),
        ∃ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega
            (ENNReal.ofReal γ) 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (ENNReal.ofReal γ) ∧
          (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega,
            ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ = f x) ∧
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hγs : ENNReal.ofReal γ ≤ s)
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega s 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hAΛ : ‖matrixBilinearForm A‖ ≤ Lam) (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) (hball : ball c r ⊆ Omega) :
    ∃ h w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⟨ball c r, isOpen_ball⟩
        (ENNReal.ofReal γ) 2,
      (∀ᵐ x ∂volume.restrict (ball c r), Wkp.iteratedGradient 1 u x =
        Wkp.iteratedGradient 1 h x + Wkp.iteratedGradient 1 w x) ∧
      (∀ᵐ x ∂volume.restrict (ball c r), ∑ i, ∑ j, A i j *
        ⟪Wkp.iteratedGradient 1 h x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          0) ∧
      ⨍ x in ball c r, ‖Wkp.iteratedGradient 1 w x‖ ^ γ ≤
        C ^ γ * ⨍ x in ball c r, ‖Matrix.contraction A (Wkp.iteratedGradient 1 u x)‖ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  set H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ⇑(Wkp.iteratedGradient 1 u)
  -- The restriction `v` of `u` to `B_r`, in `W^{2,γ}(B_r)`.
  set B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball c r, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) B (ENNReal.ofReal γ) 2 :=
    Wkp.ofExponentLEL hγs 2 (Wkp.restrictL (hball : B ≤ Omega) 2 u)
  have hvH : ⇑(Wkp.iteratedGradient 1 v) =ᵐ[volume.restrict (ball c r)] H :=
    (Wkp.iteratedGradient_ofExponentLEL_ae hγs 1 _).trans
      (Wkp.iteratedGradient_restrictL_ae (hball : B ≤ Omega) 1 u)
  -- The Dirichlet problem with the frozen datum `F = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` on `B_r`, and `h = v - w`.
  set F : Lp ℝ (ENNReal.ofReal γ) (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (Matrix.contraction A).compLp (Wkp.iteratedGradient 1 v)
  obtain ⟨w, -, hwF, hwC⟩ := hC A hlow hAΛ c r hr B rfl F
  have hFH : ∀ᵐ x ∂volume.restrict (ball c r), F x = Matrix.contraction A (H x) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp (Matrix.contraction A)
      (Wkp.iteratedGradient 1 v), hvH] with x hx hvx
    rw [hx, hvx]
  have hsplit : ∀ᵐ x ∂volume.restrict (ball c r),
      Wkp.iteratedGradient 1 (v - w) x = H x - Wkp.iteratedGradient 1 w x := by
    filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 v) (Wkp.iteratedGradient 1 w), hvH]
      with x hx hvx
    rw [Wkp.iteratedGradient_sub, hx, Pi.sub_apply, hvx]
  refine ⟨v - w, w, hsplit.mono fun x hx => by rw [hx, sub_add_cancel], ?_, ?_⟩
  · filter_upwards [hsplit, hwF, hFH] with x hx hwx hFx
    rw [← Matrix.contraction_apply] at hwx ⊢
    rw [hx, map_sub, hwx, hFx, sub_self]
  -- The `W^{2,γ}` estimate for `w`, in averages.
  have hγ' : (ENNReal.ofReal γ).toReal = γ := ENNReal.toReal_ofReal hγ0.le
  have hFint := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hγ0) ENNReal.ofReal_ne_top F
  have hwint : ∫ x in ball c r, ‖Wkp.iteratedGradient 1 w x‖ ^ γ =
      ‖Wkp.iteratedGradient 1 w‖ ^ γ := by
    have := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hγ0) ENNReal.ofReal_ne_top
      (Wkp.iteratedGradient 1 w)
    rwa [hγ'] at this
  rw [hγ'] at hFint
  have hF : ⨍ y in ball c r, ‖Matrix.contraction A (H y)‖ ^ γ =
      (volume.real (ball c r))⁻¹ * ‖F‖ ^ γ := by
    rw [← hFint, setAverage_eq, smul_eq_mul]
    congr 1
    exact integral_congr_ae (hFH.mono fun x hx => by simp only [hx])
  rw [hF, setAverage_eq, smul_eq_mul, hwint]
  calc (volume.real (ball c r))⁻¹ * ‖Wkp.iteratedGradient 1 w‖ ^ γ
      ≤ (volume.real (ball c r))⁻¹ * (C * ‖F‖) ^ γ := by gcongr
    _ = C ^ γ * ((volume.real (ball c r))⁻¹ * ‖F‖ ^ γ) := by
        rw [Real.mul_rpow hC0 (norm_nonneg _)]
        ring

/-- **Comparison of mean oscillations in `L^γ`.** If `H = Hh + Hw` almost everywhere on `B_r`,
with all three in `L^γ(B_r)` and `γ ≥ 1`, then for `0 < ρ ≤ r` the mean oscillation of `H` in
`L^γ` on `B_ρ` is at most `2^γ 2^(γ - 1)` times the sum of that of `Hh` and of
`(r / ρ)^(n + 1) ⨍_{B_r} ‖Hw‖^γ`, and
`⨍_{B_r} ‖Hh‖^γ ≤ 2^(γ - 1) (⨍_{B_r} ‖H‖^γ + ⨍_{B_r} ‖Hw‖^γ)`. -/
private theorem setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add {γ : ℝ} (hγ : 1 ≤ γ)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {H Hh Hw : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hH : MemLp H (ENNReal.ofReal γ) (volume.restrict (ball c r)))
    (hHh : MemLp Hh (ENNReal.ofReal γ) (volume.restrict (ball c r)))
    (hHw : MemLp Hw (ENNReal.ofReal γ) (volume.restrict (ball c r)))
    (hsplit : ∀ᵐ x ∂volume.restrict (ball c r), H x = Hh x + Hw x) :
    ⨍ y in ball c ρ, ‖H y - ⨍ z in ball c ρ, H z‖ ^ γ ≤
        2 ^ γ * (2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - ⨍ z in ball c ρ, Hh z‖ ^ γ) +
          (r / ρ) ^ (n + 1) * ⨍ y in ball c r, ‖Hw y‖ ^ γ)) ∧
      ⨍ y in ball c r, ‖Hh y‖ ^ γ ≤
        2 ^ (γ - 1) * ((⨍ y in ball c r, ‖H y‖ ^ γ) + ⨍ y in ball c r, ‖Hw y‖ ^ γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hrp : ∀ {g : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))},
      MemLp g (ENNReal.ofReal γ) (volume.restrict (ball c r)) →
        IntegrableOn (fun x => ‖g x‖ ^ γ) (ball c r) := fun hg =>
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hg.aestronglyMeasurable).1 hg
  have hρsub : ball c ρ ⊆ ball c r := ball_subset_ball hρr
  set m := ⨍ y in ball c ρ, Hh y
  -- Compare with the constant `m`, then split `H - m = (Hh - m) + Hw`.
  have hA1 := setAverage_norm_sub_setAverage_rpow_le (μ := volume) (s := ball c ρ)
    (IntegrableOn.mono_set (hH.integrable (by simpa using hγ)) hρsub) hγ (c := m)
    ((hrp (hH.sub (memLp_const m))).mono_set hρsub)
  have hB1 : ⨍ y in ball c ρ, ‖H y - m‖ ^ γ ≤
      2 ^ (γ - 1) * ((⨍ y in ball c ρ, ‖Hh y - m‖ ^ γ) + ⨍ y in ball c ρ, ‖Hw y‖ ^ γ) :=
    setAverage_le_mul_add_of_ae_le ((hrp (hHh.sub (memLp_const m))).mono_set hρsub)
      ((hrp hHw).mono_set hρsub) (ae_of_all _ fun x => by positivity) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρsub hsplit] with x hx
        have htri : ‖H x - m‖ ≤ ‖Hh x - m‖ + ‖Hw x‖ := by
          rw [hx]
          calc ‖Hh x + Hw x - m‖ = ‖(Hh x - m) + Hw x‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
          (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ))
  have hC1 := setAverage_ball_le (μ := volume) hρ hρsub (hrp hHw)
    (ae_of_all _ fun x => by positivity)
  rw [finrank_euclideanSpace_fin] at hC1
  refine ⟨hA1.trans (by gcongr; exact hB1.trans (by gcongr)),
    setAverage_le_mul_add_of_ae_le (hrp hH) (hrp hHw) (ae_of_all _ fun x => by positivity) ?_⟩
  filter_upwards [hsplit] with x hx
  have htri : ‖Hh x‖ ≤ ‖H x‖ + ‖Hw x‖ := by
    rw [hx]
    calc ‖Hh x‖ = ‖(Hh x + Hw x) - Hw x‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hγ0.le).trans
    (Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hγ)

/-- The arithmetic of the one-ball estimate: the decay of the homogeneous part and the `W^{2,γ}`
estimate combine into the constants `decayConstRpow` and `frozenConstRpow`, using
`κ^(-γ) ≤ 1 ≤ κ^(n + 1)`. -/
private theorem le_decayConstRpow_add_frozenConstRpow {lam Lam C γ κ L P Uh U W G : ℝ}
    (hγ : 0 < γ) (hκ : 1 ≤ κ) (hW : 0 ≤ W)
    (hL : L ≤ 2 ^ γ * (2 ^ (γ - 1) * (P + κ ^ (n + 1) * W)))
    (hP : P ≤ oscConstRpow n lam Lam ^ γ / κ ^ γ * Uh) (hUh : Uh ≤ 2 ^ (γ - 1) * (U + W))
    (hWG : W ≤ C ^ γ * G) :
    L ≤ decayConstRpow n lam Lam γ / κ ^ γ * U +
      frozenConstRpow n lam Lam γ C * κ ^ (n + 1) * G := by
  set O := oscConstRpow n lam Lam
  set t : ℝ := 2 ^ (γ - 1)
  have hOγ : 0 ≤ O ^ γ := Real.rpow_nonneg (by simp only [O, oscConstRpow]; positivity) γ
  have hκγ : 1 ≤ κ ^ γ := Real.one_le_rpow hκ hγ.le
  have hκn : 1 ≤ κ ^ (n + 1) := one_le_pow₀ hκ
  -- `κ^(-γ) ≤ 1 ≤ κ^(n + 1)` moves the decaying part of `D²w` into the frozen term.
  have hmove : O ^ γ / κ ^ γ * (t * (U + W)) + κ ^ (n + 1) * W ≤
      O ^ γ / κ ^ γ * (t * U) + (O ^ γ * t + 1) * κ ^ (n + 1) * W := by
    have h1 : O ^ γ / κ ^ γ ≤ O ^ γ * κ ^ (n + 1) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hκn hκγ zero_le_one (by positivity)) hOγ]
    have h2 : O ^ γ / κ ^ γ * (t * W) ≤ O ^ γ * κ ^ (n + 1) * (t * W) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  calc L ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * (U + W)) + κ ^ (n + 1) * W)) :=
        hL.trans (by gcongr; exact hP.trans (by gcongr))
    _ ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * U) + (O ^ γ * t + 1) * κ ^ (n + 1) * W)) := by
        gcongr
    _ ≤ 2 ^ γ * (t * (O ^ γ / κ ^ γ * (t * U) + (O ^ γ * t + 1) * κ ^ (n + 1) * (C ^ γ * G))) := by
        gcongr
    _ = _ := by
        simp only [decayConstRpow, frozenConstRpow, O, t]
        ring

/-- **The mean oscillation estimate in `L^γ` on one ball, for constant coefficients.** Let
`1 < γ`, let `C ≥ 0` be a constant of the `W^{2,γ}` estimate for constant coefficients on balls
(`TauCeti.exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball`), let
`u ∈ W^{2,s}(Ω)`, `γ ≤ s`, let `κ ≥ 1` with `B_{κρ} ⊆ Ω` and let `A` be elliptic on `B_{κρ}`. On
`B_{κρ}` split `D²u = D²h + D²w` as in `exists_iteratedGradient_ae_eq_add`. The Hessian of `h` has
decaying mean oscillation in `L^γ`, and that of `w` is bounded by the frozen right-hand side, so
the mean oscillation in `L^γ` of `D²u` on `B_ρ` is bounded by the averages over `B_{κρ}` of
`‖D²u‖ ^ γ`, with the small factor `κ^(-γ)`, and of `|∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu| ^ γ`. -/
private theorem setAverage_norm_iteratedGradient_sub_rpow_le_of_contraction
    {lam Lam C γ : ℝ} (hC0 : 0 ≤ C) (hγ : 1 < γ) [Fact (1 ≤ ENNReal.ofReal γ)]
    (hC : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ‖matrixBilinearForm A‖ ≤ Lam →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ), 0 < R →
      ∀ Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))),
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R →
      ∀ f : Lp ℝ (ENNReal.ofReal γ)
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega),
        ∃ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega
            (ENNReal.ofReal γ) 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (ENNReal.ofReal γ) ∧
          (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega,
            ∑ i, ∑ j, A i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ = f x) ∧
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hγs : ENNReal.ofReal γ ≤ s)
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega s 2)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))}
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 1 ≤ κ) (hball : ball c (κ * ρ) ⊆ Omega)
    (hA : UniformlyEllipticOn (ball c (κ * ρ)) (fun _ => A) lam Lam) :
    ⨍ y in ball c ρ,
        ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
      decayConstRpow n lam Lam γ / κ ^ γ *
          (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
        frozenConstRpow n lam Lam γ C * κ ^ (n + 1) *
          ⨍ y in ball c (κ * ρ), ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ := by
  set r := κ * ρ with hr_def
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hr : 0 < r := mul_pos hκ0 hρ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hAΛ : ‖matrixBilinearForm A‖ ≤ Lam := hA.opNorm_matrixBilinearForm_le (mem_ball_self hr)
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- Split `D²u = D²h + D²w` on `B_r`; `D²h` has decaying mean oscillation in `L^γ`.
  obtain ⟨h, w, hsplit, heqh, hw⟩ := exists_iteratedGradient_ae_eq_add hC0 hγ hC hγs u
    (hA.lower_bound (mem_ball_self hr)) hAΛ c hr hball
  have hint : Integrable (fun x => ‖Wkp.iteratedGradient 1 h x - 0‖ ^ γ)
      (volume.restrict (ball c r)) := by
    simpa [ENNReal.toReal_ofReal hγ0.le] using
      (Lp.memLp (Wkp.iteratedGradient 1 h)).integrable_norm_rpow (by simpa using hγ0)
        ENNReal.ofReal_ne_top
  have hdec := setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
    (ι := Fin (n + 1)) (Lam := Lam) hA.pos (hA.lower_bound (mem_ball_self hr))
    (fun ξ => (toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A ξ).trans (by gcongr))
    h subset_rfl heqh hγ.le hint hρ.le (le_mul_of_one_le_left hρ.le hκ)
  simp only [Fintype.card_fin, sub_zero] at hdec
  -- Fold the constant of the decay estimate into `oscConstRpow`.
  have hO : 2 ^ (3 * (n + 1) + 4) * (((n + 1 : ℕ) : ℝ) + 1) * √(Lam / lam) ^ (n + 1 + 1) =
      oscConstRpow n lam Lam := by
    simp only [oscConstRpow]
  rw [hO, Real.mul_rpow (by simp only [oscConstRpow]; positivity) (by positivity),
    show ρ / r = κ⁻¹ by rw [hr_def]; field_simp, Real.inv_rpow hκ0.le, ← div_eq_mul_inv] at hdec
  -- `D²u ∈ L^γ(B_r)`, as `D²u ∈ Lˢ` and `B_r` has finite measure.
  have hHγ : MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (ENNReal.ofReal γ) (volume.restrict (ball c r)) :=
    Wkp.memLp_iteratedGradient_restrict 1 u hγs hball measure_ball_lt_top.ne
  obtain ⟨hT1, hT2⟩ := setAverage_norm_sub_setAverage_rpow_le_of_ae_eq_add hγ.le hρ
    (le_mul_of_one_le_left hρ.le hκ) hHγ (Lp.memLp _) (Lp.memLp _) hsplit
  rw [show r / ρ = κ by rw [hr_def]; field_simp] at hT1
  exact le_decayConstRpow_add_frozenConstRpow hγ0 hκ (average_nonneg fun y => by positivity)
    hT1 hdec hT2 hw

/-- **The mean oscillation of the Hessian in `L^γ` on one ball, for constant coefficients.** Let
`1 < γ` and `0 < λ`. There is a constant `K ≥ 0`, depending only on `n`, `γ`, `λ` and `Λ`, with
the following property. Let `u ∈ W^{2,s}(Ω)` for an open `Ω ⊆ ℝ^{n+1}`, with `γ ≤ s`, let `0 < ρ`
and `1 ≤ κ`, and let `A` be a constant matrix, uniformly elliptic with constants `λ, Λ`. Then for
concentric balls `B_ρ ⊆ B_{κρ} ⊆ Ω`

`⨍_{B_ρ} ‖D²u - (D²u)_{B_ρ}‖^γ ≤ K κ^(-γ) ⨍_{B_{κρ}} ‖D²u‖^γ`
`  + K κ^(n + 1) ⨍_{B_{κρ}} |∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu|^γ`.

No equation is assumed: the last average measures how far `u` is from solving
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` on `B_{κρ}`. When `u` solves an equation with variable coefficients, freezing
them at `A` turns this into the mean oscillation estimate behind Krylov's sharp function method
in `L^γ`, which reaches the `W^{2,p}` estimates for `1 < p ≤ 2`. -/
theorem exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le {lam γ : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) (hγ : 1 < γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)]
      {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega s 2)
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))} {ρ κ : ℝ},
      ENNReal.ofReal γ ≤ s → 0 < ρ → 1 ≤ κ → ball c (κ * ρ) ⊆ Omega →
      UniformlyEllipticOn (ball c (κ * ρ)) (fun _ => A) lam Lam →
      ⨍ y in ball c ρ,
          ‖Wkp.iteratedGradient 1 u y - ⨍ z in ball c ρ, Wkp.iteratedGradient 1 u z‖ ^ γ ≤
        K / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ) +
          K * κ ^ (n + 1) *
            ⨍ y in ball c (κ * ρ), ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ := by
  have : Fact (1 ≤ ENNReal.ofReal γ) := ⟨ENNReal.one_le_ofReal.2 hγ.le⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_forall_exists_sum_mul_inner_iteratedGradient_eq_and_norm_le_of_ball (n := n)
      (ENNReal.one_lt_ofReal.2 hγ) ENNReal.ofReal_ne_top hlam Lam
  refine ⟨max (decayConstRpow n lam Lam γ) (frozenConstRpow n lam Lam γ C₀),
    le_max_of_le_left (by simp only [decayConstRpow, oscConstRpow]; positivity),
    fun {s} _ Omega u A c ρ κ hγs hρ hκ hball hA => ?_⟩
  refine (setAverage_norm_iteratedGradient_sub_rpow_le_of_contraction hC₀0 hγ hC₀ hγs u hρ hκ
    hball hA).trans ?_
  have h1 : 0 ≤ ⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 u y‖ ^ γ :=
    average_nonneg fun y => by positivity
  have h2 : 0 ≤ ⨍ y in ball c (κ * ρ),
      ‖Matrix.contraction A (Wkp.iteratedGradient 1 u y)‖ ^ γ :=
    average_nonneg fun y => by positivity
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

end RightHandSide

end PDE

end TauCeti
