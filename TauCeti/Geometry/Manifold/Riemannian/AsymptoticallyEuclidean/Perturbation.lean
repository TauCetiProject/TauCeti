/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Matrix
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Coordinate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Analysis.Calculus.FDeriv.Add
public import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.FDeriv.Trace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Invariance of the ADM flux under asymptotic perturbations of the identity

This file establishes the perturbation step in the proof of coordinate invariance of the ADM mass
(Bartnik; Lee–Parker, Theorem 9.6):

* `TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_eq_zero`: for any vector field `ξ` of class
  `C²` near the sphere of radius `r`, the symmetric derivative `h_ij = ∂ᵢξⱼ + ∂ⱼξᵢ` has zero
  normalized ADM flux at radius `r`. The proof applies the shell divergence theorem to the
  tangential vector field `Wᵢ(x) = Σⱼ (∂ᵢξⱼ - ∂ⱼξᵢ) xⱼ` and polar integration over spherical
  shells.
* `TauCeti.tendsto_normalizedCoordinateFlux_pullback_id_add_sub`: for metric coefficients `g` with
  `g_ij - δ_ij = O₂(|x| ^ (-t))` (`t ≥ 0`) and a perturbation `ψ(x) = x + e(x)` with
  `e = O₂(|x| ^ σ)` (`σ - t - 2 < 1 - n`, `2 σ - 3 < 1 - n`), pulling `g` back along `ψ`
  (`TauCeti.coordinatePullback (fun z ↦ z + e z) g`) changes the normalized ADM flux by `o(1)` as
  `r → ∞`.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3–§4.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9.
-/

public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Measure Metric Module Set
open scoped ContDiff InnerProductSpace Topology Matrix

namespace TauCeti

variable {n : ℕ}

/-! ### Vanishing flux of a linearized diffeomorphism -/

private def skewDerivative (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) -
    fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)

/-- The tangential vector field `Wᵢ(x) = Σⱼ (∂ᵢξⱼ - ∂ⱼξᵢ) xⱼ` built from a vector field `ξ`:
it is orthogonal to `x` everywhere, `C¹` where `ξ` is `C²`, and its divergence is `‖x‖` times the
ADM flux density of the symmetric derivative `∂ᵢξⱼ + ∂ⱼξᵢ`. -/
private def antisymmFluxField (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (skewDerivative ξ x *ᵥ x.ofLp)

private lemma inner_antisymmFluxField_self
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪antisymmFluxField ξ x, x⟫_ℝ = 0 := by
  have hK : skewDerivative ξ x ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp [skewDerivative]
  have h := skewAdjoint.mem_iff.mp
    (Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint hK x.ofLp)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, antisymmFluxField, WithLp.ofLp_toLp] at h ⊢
  linarith

private lemma contDiffAt_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) : ContDiffAt ℝ 1 (antisymmFluxField ξ) x := by
  have hD (k l : Fin n) := hξ.fderiv_piLp_apply (m := 1) (by norm_num) k (EuclideanSpace.single l 1)
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  simp only [antisymmFluxField, PiLp.toLp_apply, Matrix.mulVec_apply, dotProduct]
  exact ContDiffAt.sum fun j _ ↦
    ((hD j i).sub (hD i j)).mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt

private lemma sum_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) :
    ∑ i, fderiv ℝ (fun y ↦ antisymmFluxField ξ y i) x (EuclideanSpace.single i 1) =
      ∑ j, x j * ∑ i, fderiv ℝ (fun y ↦ skewDerivative ξ y i j) x
        (EuclideanSpace.single i 1) := by
  have hD (j k : Fin n) :=
    (hξ.fderiv_piLp_apply (m := 1) (by norm_num) j (EuclideanSpace.single k 1)).differentiableAt
      one_ne_zero
  have hproj (j : Fin n) : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) = EuclideanSpace.proj j :=
    funext fun y ↦ (PiLp.proj_apply 2 (fun _ ↦ ℝ) j y).symm
  have hM : Matrix.of (fun j i : Fin n ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x (EuclideanSpace.single i 1)) = 1 := by
    ext j i
    rw [Matrix.of_apply, hproj, ContinuousLinearMap.fderiv, PiLp.proj_apply, PiLp.single_apply,
      Matrix.one_apply]
  have htr : (skewDerivative ξ x).trace = 0 := by simp [Matrix.trace, skewDerivative]
  simpa only [hM, Matrix.mul_one, htr, zero_add, antisymmFluxField, PiLp.toLp_apply] using
    Matrix.sum_fderiv_mulVec_eq_trace_add (skewDerivative ξ) (fun y ↦ y.ofLp)
      (fun i ↦ EuclideanSpace.single i 1) x (fun i j ↦ (hD j i).fun_sub (hD i j))
      (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt)

private lemma trace_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) (hx : x ≠ 0) :
    LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ‖x‖ * coordinateFluxIntegrand (symmetricDerivative ξ) x := by
  have hcoord (j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ ξ y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hξ
  have hD (j k : Fin n) :=
    (hξ.fderiv_piLp_apply (m := 1) (by norm_num) j (EuclideanSpace.single k 1)).differentiableAt
      one_ne_zero
  have hDadd (i j k : Fin n) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single k 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single k 1) := by
    rw [fderiv_fun_add (hD j i) (hD i j), _root_.add_apply]
  rw [trace_fderiv_eq_sum_fderiv_apply_single
      ((contDiffAt_antisymmFluxField hξ).differentiableAt one_ne_zero),
    sum_fderiv_antisymmFluxField hξ, coordinateFluxIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx), mul_comm]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [symmetricDerivative_apply, skewDerivative, Matrix.of_apply]
  rw [fderiv_fun_sub (hD j i) (hD i j), _root_.sub_apply,
    hDadd i j i, hDadd i i j, fderiv_fderiv_apply_comm (hcoord i) (by simp)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  ring

/-- Vanishing of the radial integral of `s * ∫_{S_s} coordinateFluxIntegrand (∂ᵢξⱼ + ∂ⱼξᵢ)` over
any subshell `(r₁, r₂) ⊆ (r - δ, r + δ)` on which `ξ` is `C²`. -/
private lemma setIntegral_Ioo_mul_setIntegral_sphere_fderiv_add_fderiv_eq_zero
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r δ r₁ r₂ : ℝ}
    (hδr : δ ≤ r / 2) (hr₁ : r - δ < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < r + δ)
    (hshell : ∀ x : EuclideanSpace ℝ (Fin n), r - δ ≤ ‖x‖ → ‖x‖ ≤ r + δ → ContDiffAt ℝ 2 ξ x)
    (hcont_h : ContinuousOn (coordinateFluxIntegrand (symmetricDerivative ξ))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ))) :
    ∫ s in Ioo r₁ r₂, s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand (symmetricDerivative ξ) x ∂μHE[n - 1] = 0 := by
  let h := symmetricDerivative ξ
  have hr₁0 : 0 < r₁ := by linarith
  have hmem_closed {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 r₂ \ ball 0 r₁) :
      r - δ ≤ ‖x‖ ∧ ‖x‖ ≤ r + δ :=
    ⟨le_trans (by linarith : r - δ ≤ r₁) (by simpa [mem_ball_zero_iff] using hx.2),
      by linarith [mem_closedBall_zero_iff.1 hx.1]⟩
  have hmem_open {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 r₂ \ closedBall 0 r₁) :
      r₁ < ‖x‖ ∧ ‖x‖ < r₂ :=
    ⟨by simpa [mem_closedBall_zero_iff] using hx.2, mem_ball_zero_iff.1 hx.1⟩
  have hc : IntegrableOn (fun x ↦ ‖x‖ * coordinateFluxIntegrand h x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁) :=
    ((continuous_norm.continuousOn.mul hcont_h).integrableOn_compact
      ((isCompact_closedBall 0 (r + δ)).diff isOpen_ball)).mono_set fun x hx ↦
        ⟨mem_closedBall_zero_iff.2 (by linarith [(hmem_open hx).2]),
          by simpa [mem_ball_zero_iff] using (by linarith [(hmem_open hx).1] : r - δ ≤ ‖x‖)⟩
  have hpolar : ∫ s in Ioo r₁ r₂, s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
        coordinateFluxIntegrand h x ∂μHE[n - 1] =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁,
        ‖x‖ * coordinateFluxIntegrand h x := by
    have hp := setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo_sphere hr₁0.le hc
    simp only [finrank_euclideanSpace_fin] at hp
    rw [hp]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
      congrArg (· * _) (mem_sphere_zero_iff_norm.1 hy).symm
  have hdiv : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁,
        ‖x‖ * coordinateFluxIntegrand h x =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁,
        LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦
      (trace_fderiv_antisymmFluxField
        (hshell x (by linarith [(hmem_open hx).1]) (by linarith [(hmem_open hx).2]))
        (norm_pos_iff.1 (by linarith [(hmem_open hx).1]))).symm
  rw [hpolar, hdiv, integral_divergence_ball_sdiff_closedBall hr₁0.le hr₁₂ fun x hx ↦
    contDiffAt_antisymmFluxField (hshell x (hmem_closed hx).1 (hmem_closed hx).2)]
  simp [inner_antisymmFluxField_self]

/-- **Vanishing ADM flux of a linearized diffeomorphism.** For any vector field `ξ` of class `C²`
near the sphere of radius `r`, the symmetric derivative `h_ij = ∂ᵢξⱼ + ∂ⱼξᵢ` has zero normalized
ADM flux at radius `r`. -/
theorem normalizedCoordinateFlux_fderiv_add_fderiv_eq_zero
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hξ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 ξ x) :
    normalizedCoordinateFlux (symmetricDerivative ξ) r = 0 := by
  set h := symmetricDerivative ξ
  rcases le_or_gt r 0 with hr | hr
  · rw [normalizedCoordinateFlux_def, setIntegral_sphere_eq_zero_of_nonpos _ _ hr (by simp),
      zero_div]
  by_cases hn : n = 0
  · exact normalizedCoordinateFlux_eq_zero_of_lt_two h (by omega) r
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨δ, hδ, hδr, hshell⟩ := exists_shell_contDiffAt_of_sphere (by simp) hr hξ
  have hcont_h : ContinuousOn (coordinateFluxIntegrand h)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ)) := by
    refine continuousOn_coordinateFluxIntegrand (fun h0 ↦ by
      have : r - δ ≤ 0 := by simpa using h0.2
      linarith) fun i j x hx ↦ ?_
    have hreg := hshell x (not_lt.1 (by simpa using hx.2)) (mem_closedBall_zero_iff.1 hx.1)
    exact ((contDiffAt_symmetricDerivative hreg i j).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hcont_F : ContinuousOn (fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand h x ∂μHE[n - 1]) (Icc (r - δ) (r + δ)) := by
    have hsp := continuousOn_setIntegral_sphere (by linarith) hcont_h
    simp only [finrank_euclideanSpace_fin] at hsp
    exact continuousOn_id.mul hsp
  have hFr0 : (fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand h x ∂μHE[n - 1]) r = 0 :=
    eq_zero_of_continuousOn_of_setIntegral_Ioo_eq_zero (x := r)
      (hcont_F.mono (Icc_subset_Icc_left (a₂ := r - δ / 2) (by linarith)))
      ⟨by linarith, by linarith⟩ fun t ht ↦
        setIntegral_Ioo_mul_setIntegral_sphere_fderiv_add_fderiv_eq_zero
          hδr (by linarith) ht.1.le ht.2 hshell hcont_h
  simp [normalizedCoordinateFlux_def, (mul_eq_zero.1 hFr0).resolve_left hr.ne']

/-! ### Asymptotic perturbations of the identity -/

private def quadraticRemainder (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k, (g (y + e y) k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j) *
      fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1)) +
    (∑ l, (g (y + e y) i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l) *
      fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) +
    ∑ k, ∑ l, g (y + e y) k l *
      fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1) *
      fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)

/-- Algebraic splitting of the metric pulled back along `ψ(y) = y + e(y)` into `g(ψ(y))`, the
symmetric derivative `∂ᵢeⱼ + ∂ⱼeᵢ`, and the quadratic remainder. -/
private lemma pullback_id_add_sub_symDeriv_eq {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hey : DifferentiableAt ℝ e y) (i j : Fin n) :
    coordinatePullback (fun z ↦ z + e z) g y i j - symmetricDerivative e y i j =
      g (y + e y) i j + quadraticRemainder g e i j y := by
  have hD (p q : Fin n) : fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single p 1) q =
      (1 : Matrix (Fin n) (Fin n) ℝ) q p +
        fderiv ℝ (fun z ↦ e z q) y (EuclideanSpace.single p 1) := by
    have h1 : fderiv ℝ (fun z ↦ z + e z) y = ContinuousLinearMap.id ℝ _ + fderiv ℝ e y :=
      ((hasFDerivAt_id y).add hey.hasFDerivAt).fderiv
    have h2 : (fderiv ℝ e y (EuclideanSpace.single p 1)) q =
        fderiv ℝ (fun z ↦ e z q) y (EuclideanSpace.single p 1) :=
      (hey.fderiv_piLp_apply q (EuclideanSpace.single p 1)).symm
    rw [h1, add_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, h2, Matrix.one_apply,
      PiLp.single_apply]
  unfold quadraticRemainder
  simp only [symmetricDerivative_apply, coordinatePullback_apply, hD, mul_add, add_mul,
    Finset.sum_add_distrib, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun k l ↦ if k = i then g (y + e y) k l *
    fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  ring

/-- Eventual differentiability and derivative decay of the quadratic remainder in
`pullback (id + e) g - symmetricDerivative e - g(id + e)`. -/
private lemma isLittleO_fderiv_pullback_id_add_rem {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 ≤ t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (i j : Fin n) :
    let rem := quadraticRemainder g e i j
    (∀ᶠ x in cobounded _, DifferentiableAt ℝ rem x) ∧
      fderiv ℝ rem =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  intro rem
  have hde (p q : Fin n) : IsSymbolAtInfinity 1 (σ - 1)
      fun x ↦ fderiv ℝ (fun z ↦ e z p) x (EuclideanSpace.single q 1) :=
    IsSymbolAlong.fderiv_apply (n := 1)
      (he.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) p)) (EuclideanSpace.single q 1)
  have hsub (k l : Fin n) := (hg k l).comp_id_add he hσ1
  have hfull (k l : Fin n) : IsSymbolAtInfinity 1 0 fun x ↦ g (x + e x) k l := by
    simpa [IsSymbolAtInfinity] using ((hsub k l).mono (neg_nonpos.2 ht)).add
      (isSymbolAlong_const ((1 : Matrix (Fin n) (Fin n) ℝ) k l))
  have hrem : IsSymbolAtInfinity 1 (max (-t + (σ - 1)) (0 + (σ - 1) + (σ - 1))) rem := by
    apply IsSymbolAlong.add
    · apply IsSymbolAtInfinity.mono _ (le_max_left _ _)
      exact (IsSymbolAlong.sum fun k _ ↦ (hsub k j).mul (hde k i)).add
        (IsSymbolAlong.sum fun l _ ↦ (hsub i l).mul (hde l j))
    · apply IsSymbolAtInfinity.mono _ (le_max_right _ _)
      exact IsSymbolAlong.sum fun k _ ↦ IsSymbolAlong.sum fun l _ ↦
        ((hfull k l).mul (hde k i)).mul (hde l j)
  exact ⟨hrem.eventually_differentiableAt le_rfl, hrem.fderiv.isBigO.trans_isLittleO
    (isLittleO_norm_rpow_norm_rpow_cobounded (sub_lt_iff_lt_add.2
      (max_lt (by linarith) (by linarith))))⟩

/-- Derivative decay of the difference `(pullback (id + e) g - symmetricDerivative e) - g`:
its derivative is
`o(‖x‖ ^ (1 - n))`. -/
private lemma isLittleO_fderiv_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 ≤ t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (i j : Fin n) :
    (fun x ↦ fderiv ℝ (fun y ↦
      coordinatePullback (fun z ↦ z + e z) g y i j -
        symmetricDerivative e y i j) x -
      fderiv ℝ (fun y ↦ g y i j) x) =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  have hmain := ((hg i j).isBigO_fderiv_comp_id_add_sub he hσ1).trans_isLittleO
    (isLittleO_norm_rpow_norm_rpow_cobounded (b := 1 - (n : ℝ)) (by linarith))
  obtain ⟨hdrem, hrem⟩ := isLittleO_fderiv_pullback_id_add_rem ht hσ1 hσt hσ2 hg he i j
  refine (hmain.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2
    ((he.eventually_differentiableAt one_le_two).mono fun y hey ↦
      pullback_id_add_sub_symDeriv_eq (g := g) hey i j),
    ((hg i j).comp_id_add he hσ1).eventually_contDiffAt_of_sub,
    hdrem]
    with x hEqx hgx hdremx
  rw [Filter.EventuallyEq.fderiv_eq hEqx, fderiv_fun_add (hgx.differentiableAt (by simp)) hdremx]
  abel

/-- Local `C¹` regularity of the pulled-back coefficients `g₁` and the symmetric derivative `h`
along `ψ(x) = x + e(x)` where `e` and `g` are `C²`. -/
private lemma contDiffAt_pullback_id_add_and_symDeriv
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (he : ContDiffAt ℝ 2 e x) (hg : ∀ k l, ContDiffAt ℝ 2 (fun y ↦ g y k l) (x + e x))
    (i j : Fin n) :
    ContDiffAt ℝ 1 (fun y ↦ coordinatePullback (fun z ↦ z + e z) g y i j) x ∧
      ContDiffAt ℝ 1 (fun y ↦ symmetricDerivative e y i j) x :=
  ⟨contDiffAt_coordinatePullback (contDiffAt_id.add he)
    (fun k l ↦ (hg k l).of_le one_le_two) i j, contDiffAt_symmetricDerivative he i j⟩

/-- Decay of the flux density difference after subtracting the symmetric derivative. -/
private lemma isLittleO_coordinateFluxIntegrand_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 ≤ t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) :
    (fun x ↦ coordinateFluxIntegrand
      (coordinatePullback (fun z ↦ z + e z) g - symmetricDerivative e) x -
      coordinateFluxIntegrand g x) =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  let G := coordinatePullback (fun z ↦ z + e z) g - symmetricDerivative e
  have hreg := eventually_contDiffAt_of_isSymbolAtInfinity hg
  have hd : ∀ᶠ x in cobounded _, ∀ i j, DifferentiableAt ℝ (fun y ↦ G y i j) x ∧
      DifferentiableAt ℝ (fun y ↦ g y i j) x := by
    filter_upwards [he.eventually_contDiffAt, hreg, (he.tendsto_id_add_cobounded hσ1).eventually
      hreg] with x hex hx hx' i j
    obtain ⟨hp, hs⟩ := contDiffAt_pullback_id_add_and_symDeriv hex hx' i j
    exact ⟨(hp.sub hs).differentiableAt one_ne_zero, (hx i j).differentiableAt two_ne_zero⟩
  have hbound : coordinateFluxIntegrand (G - g) =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
    refine isLittleO_coordinateFluxIntegrand fun i j ↦
      (isLittleO_fderiv_pullback_id_add_sub ht hσ1 hσt hσ2 hg he i j).congr' ?_ EventuallyEq.rfl
    exact hd.mono fun x hx ↦ (fderiv_fun_sub (hx i j).1 (hx i j).2).symm
  refine hbound.congr' ?_ EventuallyEq.rfl
  filter_upwards [hd] with x hx
  have hadd := coordinateFluxIntegrand_add (g := G - g) (h := g)
    (fun i j ↦ (hx i j).1.sub (hx i j).2) (fun i j ↦ (hx i j).2)
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

/-- At a radius `r` on whose sphere `e`, `g`, and `g ∘ (id + e)` are `C²`, the difference between
the flux of `pullback (id + e) g` and the flux of `g` equals the normalized sphere integral of the
flux density difference for `pullback (id + e) g - symmetricDerivative e` vs `g`. -/
private lemma normalizedCoordinateFlux_pullback_id_add_sub_eq
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (he : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 e x)
    (hg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ i j,
      ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hgψ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ i j,
      ContDiffAt ℝ 2 (fun y ↦ g y i j) (x + e x)) :
    let g₁ := coordinatePullback (fun z ↦ z + e z) g
    let h := symmetricDerivative e
    normalizedCoordinateFlux g₁ r - normalizedCoordinateFlux g r =
      (∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
        (coordinateFluxIntegrand (fun y i j ↦ g₁ y i j - h y i j) x -
          coordinateFluxIntegrand g x) ∂μHE[n - 1]) /
        (2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1)) := by
  intro g₁ h
  have hC1 x (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r) (i j : Fin n) :=
    contDiffAt_pullback_id_add_and_symDeriv (he x hx) (hgψ x hx) i j
  have hig : IntegrableOn (coordinateFluxIntegrand g) (sphere 0 r) μHE[n - 1] :=
    integrableOn_coordinateFluxIntegrand fun i j x hx ↦
      ((hg x hx i j).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hih : IntegrableOn (coordinateFluxIntegrand h) (sphere 0 r) μHE[n - 1] :=
    integrableOn_coordinateFluxIntegrand fun i j x hx ↦
      ((hC1 x hx i j).2.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hig1h : IntegrableOn (coordinateFluxIntegrand fun y i j ↦ g₁ y i j - h y i j)
      (sphere 0 r) μHE[n - 1] :=
    integrableOn_coordinateFluxIntegrand fun i j x hx ↦
      (((hC1 x hx i j).1.sub (hC1 x hx i j).2).fderiv_right (m := 0)
        (by norm_num)).continuousAt.continuousWithinAt
  have hadd := normalizedCoordinateFlux_add (g := fun y i j ↦ g₁ y i j - h y i j) (h := h) (r := r)
    (fun x hx i j ↦ ((hC1 x hx i j).1.sub (hC1 x hx i j).2).differentiableAt one_ne_zero)
    (fun x hx i j ↦ (hC1 x hx i j).2.differentiableAt one_ne_zero) hig1h hih
  have hsum_eq : (fun y i j ↦ g₁ y i j - h y i j) + h = g₁ := by ext y i j; simp
  rw [hsum_eq, normalizedCoordinateFlux_fderiv_add_fderiv_eq_zero he, add_zero] at hadd
  rw [hadd, normalizedCoordinateFlux_def, normalizedCoordinateFlux_def, ← sub_div,
    ← integral_sub hig1h hig]

/-- **Invariance of the ADM flux under asymptotic perturbations of the identity.** Let `g` satisfy
`g_ij - δ_ij = O₂(‖x‖ ^ (-t))` with `t ≥ 0`, and let `e = O₂(‖x‖ ^ σ)` with
`σ - t - 2 < 1 - n`, and `2 σ - 3 < 1 - n`. Then the pullback of `g` along `ψ(x) = x + e(x)` has
normalized ADM flux differing from that of `g` by `o(1)` as `r → ∞`. -/
theorem tendsto_normalizedCoordinateFlux_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 ≤ t)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) :
    Tendsto (fun r ↦ normalizedCoordinateFlux (coordinatePullback (fun z ↦ z + e z) g) r -
      normalizedCoordinateFlux g r) atTop (𝓝 0) := by
  by_cases hn : n < 2
  · simp [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
  have hσ1 : σ < 1 := by linarith
  let g₁ := coordinatePullback (fun z ↦ z + e z) g
  let h := symmetricDerivative e
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 1 + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  have hdiff_o := isLittleO_coordinateFluxIntegrand_pullback_id_add_sub ht hσ1 hσt hσ2 hg he
  have hlim' : Tendsto (fun r ↦ (∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      (coordinateFluxIntegrand (fun y i j ↦ g₁ y i j - h y i j) x -
        coordinateFluxIntegrand g x) ∂μHE[n - 1]) /
      (2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1))) atTop (𝓝 0) := by
    have hlim := tendsto_setIntegral_sphere_of_isLittleO hE (f := fun x ↦
      coordinateFluxIntegrand (fun y i j ↦ g₁ y i j - h y i j) x - coordinateFluxIntegrand g x)
      (by rwa [Nat.cast_sub (by omega), Nat.cast_one, neg_sub])
    simpa [zero_div] using hlim.div_const (2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1))
  have hgC2 := eventually_contDiffAt_of_isSymbolAtInfinity hg
  have hreg := he.eventually_contDiffAt.and
    (hgC2.and ((he.tendsto_id_add_cobounded hσ1).eventually hgC2))
  refine hlim'.congr' ((eventually_forall_mem_sphere_of_eventually_cobounded 0 hreg).mono
    fun r hsphere ↦ ?_)
  exact (normalizedCoordinateFlux_pullback_id_add_sub_eq (fun x hx ↦ (hsphere x hx).1)
    (fun x hx ↦ (hsphere x hx).2.1) (fun x hx ↦ (hsphere x hx).2.2)).symm

end TauCeti
