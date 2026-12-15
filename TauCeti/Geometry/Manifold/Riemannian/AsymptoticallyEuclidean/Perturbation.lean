/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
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
  `g_ij - δ_ij = O₂(|x| ^ (-t))` (`t > 0`) and a perturbation `ψ(x) = x + e(x)` with
  `e = O₂(|x| ^ σ)` (`σ < 1`, `σ - t - 2 < 1 - n`, `2 σ - 3 < 1 - n`), pulling `g` back along `ψ`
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
open scoped ContDiff InnerProductSpace Topology

namespace TauCeti

variable {n : ℕ}

/-! ### Vanishing flux of a linearized diffeomorphism -/

/-- The tangential vector field `Wᵢ(x) = Σⱼ (∂ᵢξⱼ - ∂ⱼξᵢ) xⱼ` built from a vector field `ξ`:
it is orthogonal to `x` everywhere, `C¹` where `ξ` is `C²`, and its divergence is `‖x‖` times the
ADM flux density of the symmetric derivative `∂ᵢξⱼ + ∂ⱼξᵢ`. -/
private def antisymmFluxField (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∑ j,
    (fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)) * x j

private lemma antisymmFluxField_apply (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    antisymmFluxField ξ x i = ∑ j,
      (fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)) * x j := by
  simp only [antisymmFluxField, PiLp.toLp_apply]

private lemma inner_antisymmFluxField_self
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪antisymmFluxField ξ x, x⟫_ℝ = 0 := by
  let w : Fin n → Fin n → ℝ := fun i j ↦
    fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)
  have hskew (i j : Fin n) : w j i = -w i j := by simp [w]
  have hsum : ∑ i, ∑ j, w i j * x j * x i = -∑ i, ∑ j, w i j * x j * x i := by
    calc ∑ i, ∑ j, w i j * x j * x i
        = ∑ j, ∑ i, w i j * x j * x i := Finset.sum_comm
      _ = ∑ j, ∑ i, -(w j i * x i * x j) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hskew i j]; ring
      _ = -∑ j, ∑ i, w j i * x i * x j := by simp [Finset.sum_neg_distrib]
  have hinner : ⟪antisymmFluxField ξ x, x⟫_ℝ = ∑ i, ∑ j, w i j * x j * x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_eq_re_inner]
    simp only [RCLike.re_to_real, RCLike.inner_apply, conj_trivial, antisymmFluxField_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
  linarith

private lemma contDiffAt_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) : ContDiffAt ℝ 1 (antisymmFluxField ξ) x := by
  have hD (k l : Fin n) := hξ.fderiv_piLp_apply (m := 1) (by norm_num) k (EuclideanSpace.single l 1)
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  simp only [antisymmFluxField_apply]
  exact ContDiffAt.sum fun j _ ↦
    ((hD j i).sub (hD i j)).mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt

/-- Directional derivative of the `i`-th component of `antisymmFluxField ξ` along `eᵢ`. -/
private lemma fderiv_antisymmFluxField_apply
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) (i : Fin n) :
    fderiv ℝ (fun y ↦ antisymmFluxField ξ y i) x (EuclideanSpace.single i 1) =
      ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1)) * x j := by
  have hD (j k : Fin n) :=
    (hξ.fderiv_piLp_apply (m := 1) (by norm_num) j (EuclideanSpace.single k 1)).differentiableAt
      one_ne_zero
  simp only [antisymmFluxField_apply]
  have hsum_eq : fderiv ℝ (fun y ↦ ∑ j,
      (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j) x =
      ∑ j, fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j) x :=
    fderiv_fun_sum fun j _ ↦ ((hD j i).fun_sub (hD i j)).fun_mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  rw [hsum_eq, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
      fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j) x =
      (fderiv ℝ (fun z ↦ ξ z j) x (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) x (EuclideanSpace.single j 1)) •
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x +
        x j • fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
          fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x :=
    fderiv_fun_mul ((hD j i).fun_sub (hD i j)) (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hproj : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x (EuclideanSpace.single i 1) =
      if i = j then 1 else 0 := by
    have hp : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) = EuclideanSpace.proj (𝕜 := ℝ) j :=
      funext fun y ↦ (PiLp.proj_apply 2 (fun _ ↦ ℝ) j y).symm
    rw [hp, ContinuousLinearMap.fderiv, PiLp.proj_apply, PiLp.single_apply]
    simp [eq_comm]
  have hsub : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
      fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := by
    rw [fderiv_fun_sub (hD j i) (hD i j), _root_.sub_apply]
  rw [hmul]
  simp only [add_apply, smul_apply, smul_eq_mul, hsub, hproj]
  split_ifs with hij
  · subst hij; ring
  · ring

private lemma trace_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) (hx : x ≠ 0) :
    LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ‖x‖ * coordinateFluxIntegrand (fun y i j ↦
        fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x := by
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
    Finset.sum_congr rfl fun i _ ↦ fderiv_antisymmFluxField_apply hξ i,
    coordinateFluxIntegrand_def, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hDadd i j i, hDadd i i j, fderiv_fderiv_apply_comm (hcoord i) (by simp)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]
  ring

/-- Vanishing of the radial integral of `s * ∫_{S_s} coordinateFluxIntegrand (∂ᵢξⱼ + ∂ⱼξᵢ)` over
any subshell `(r₁, r₂) ⊆ (r - δ, r + δ)` on which `ξ` is `C²`. -/
private lemma setIntegral_Ioo_mul_setIntegral_sphere_fderiv_add_fderiv_eq_zero
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r δ r₁ r₂ : ℝ}
    (hδr : δ ≤ r / 2) (hr₁ : r - δ < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < r + δ)
    (hshell : ∀ x : EuclideanSpace ℝ (Fin n), r - δ ≤ ‖x‖ → ‖x‖ ≤ r + δ → ContDiffAt ℝ 2 ξ x)
    (hcont_h : ContinuousOn (coordinateFluxIntegrand fun x i j ↦
        fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ))) :
    ∫ s in Ioo r₁ r₂, s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand (fun y i j ↦
        fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x ∂μHE[n - 1] = 0 := by
  set h : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦
    fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) +
      fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)
  have hr₁0 : 0 < r₁ := by linarith
  have hmem_closed {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 r₂ \ ball 0 r₁) :
      r - δ ≤ ‖x‖ ∧ ‖x‖ ≤ r + δ :=
    ⟨by linarith [show r₁ ≤ ‖x‖ by simpa [mem_ball_zero_iff] using hx.2],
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
    have hp := setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo_sphere hr₁0 hc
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
    normalizedCoordinateFlux (fun x i j ↦
      fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)) r = 0 := by
  set h : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦
    fderiv ℝ (fun y ↦ ξ y j) x (EuclideanSpace.single i 1) +
      fderiv ℝ (fun y ↦ ξ y i) x (EuclideanSpace.single j 1)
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
    have hD (k l : Fin n) :=
      (hshell x (not_lt.1 (by simpa using hx.2)) (mem_closedBall_zero_iff.1 hx.1)).fderiv_piLp_apply
        (m := 1) (by norm_num) k (EuclideanSpace.single l 1)
    exact (((hD j i).add (hD i j)).fderiv_right (m := 0) (by norm_num)).continuousAt
      |>.continuousWithinAt
  have hcont_F : ContinuousOn (fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand h x ∂μHE[n - 1]) (Icc (r - δ) (r + δ)) := by
    have hsp := continuousOn_setIntegral_sphere (by linarith) hcont_h
    simp only [finrank_euclideanSpace_fin] at hsp
    exact continuousOn_id.mul hsp
  have hFr0 : (fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand h x ∂μHE[n - 1]) r = 0 :=
    eq_zero_of_continuousOn_of_setIntegral_Ioo_eq_zero (r := r) hδ hcont_F
      fun r₁ r₂ hr₁ hr₁₂ hr₂ ↦
        setIntegral_Ioo_mul_setIntegral_sphere_fderiv_add_fderiv_eq_zero
          hδr hr₁ hr₁₂ hr₂ hshell hcont_h
  simp [normalizedCoordinateFlux_def, (mul_eq_zero.1 hFr0).resolve_left hr.ne']

/-! ### Asymptotic perturbations of the identity -/

/-- Algebraic splitting of the metric pulled back along `ψ(y) = y + e(y)` into `g(ψ(y))`, the
symmetric derivative `∂ᵢeⱼ + ∂ⱼeᵢ`, and the quadratic remainder. -/
private lemma pullback_id_add_sub_symDeriv_eq {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hey : DifferentiableAt ℝ e y) (i j : Fin n) :
    coordinatePullback (fun z ↦ z + e z) g y i j -
      (fderiv ℝ (fun z ↦ e z j) y (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ e z i) y (EuclideanSpace.single j 1)) =
    g (y + e y) i j +
      ((∑ k, (g (y + e y) k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j) *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1)) +
        (∑ l, (g (y + e y) i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) +
        ∑ k, ∑ l, g (y + e y) k l *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) := by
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
  simp only [coordinatePullback_apply, hD, mul_add, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun k l ↦ if k = i then g (y + e y) k l *
    fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  ring

/-- Differentiability near infinity of `y ↦ g (y + e y) k l`. -/
private lemma eventually_differentiableAt_comp_id_add {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (hσ1 : σ < 1) (k l : Fin n) :
    ∀ᶠ x in cobounded _, DifferentiableAt ℝ (fun y ↦ g (y + e y) k l) x := by
  filter_upwards [(he.tendsto_id_add_cobounded hσ1).eventually
      ((hg k l).eventually_differentiableAt one_le_two),
    he.eventually_differentiableAt one_le_two] with x hgx hex
  have h1 : DifferentiableAt ℝ (fun y ↦ g y k l) (x + e x) := by
    simpa using hgx.add_const ((1 : Matrix (Fin n) (Fin n) ℝ) k l)
  exact (h1.hasFDerivAt.comp x ((hasFDerivAt_id x).add hex.hasFDerivAt)).differentiableAt

/-- Derivative decay of each linear and quadratic remainder term for `pullback (id + e) g`. -/
private lemma isLittleO_fderiv_pullback_id_add_terms {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (k l p q : Fin n) :
    (fderiv ℝ (fun y ↦ (g (y + e y) k l - (1 : Matrix (Fin n) (Fin n) ℝ) k l) *
        fderiv ℝ (fun z ↦ e z p) y (EuclideanSpace.single q 1)) =o[cobounded _]
        fun x ↦ ‖x‖ ^ (1 - (n : ℝ))) ∧
      (fderiv ℝ (fun y ↦ g (y + e y) k l *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single p 1) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single q 1)) =o[cobounded _]
        fun x ↦ ‖x‖ ^ (1 - (n : ℝ))) := by
  have hΘ := he.isTheta_norm_id_add hσ1
  have hlim := he.tendsto_id_add_cobounded hσ1
  have hde (a b : Fin n) : IsSymbolAtInfinity 1 (σ - 1)
      fun x ↦ fderiv ℝ (fun z ↦ e z a) x (EuclideanSpace.single b 1) :=
    IsSymbolAtInfinity.fderiv_apply (he.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) a))
      (EuclideanSpace.single b 1)
  have hgψ_diff := eventually_differentiableAt_comp_id_add hg he hσ1
  have hgψ_sub0 :
      (fun x ↦ g (x + e x) k l - (1 : Matrix (Fin n) (Fin n) ℝ) k l) =O[cobounded _]
        fun x ↦ ‖x‖ ^ (-t) :=
    ((hg k l).isBigO.comp_tendsto hlim).trans
      (hΘ.rpow (r := -t) (.of_forall fun _ ↦ norm_nonneg _)
        (.of_forall fun _ ↦ norm_nonneg _)).isBigO
  have hgψ_d : fderiv ℝ (fun y ↦ g (y + e y) k l) =O[cobounded _] fun x ↦ ‖x‖ ^ (-t - 1) :=
    ((((hg k l).isBigO_fderiv_comp_id_add_sub he hσ1).trans
      (isBigO_norm_rpow_norm_rpow_cobounded (by linarith))).add
      (hg k l).fderiv_of_sub.isBigO).congr_left fun _ ↦ sub_add_cancel _ _
  have hgψ0 : (fun x ↦ g (x + e x) k l) =O[cobounded _] fun x ↦ ‖x‖ ^ (0 : ℝ) :=
    ((hgψ_sub0.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith : -t ≤ 0))).add
      ((isBigO_const_one ℝ ((1 : Matrix (Fin n) (Fin n) ℝ) k l) (cobounded _)).congr_right
        fun x ↦ (Real.rpow_zero ‖x‖).symm)).congr_left fun _ ↦ sub_add_cancel _ _
  refine ⟨(isBigO_fderiv_mul_rpow ((hgψ_diff k l).mono fun _ h ↦ h.sub_const _)
    ((hde p q).eventually_differentiableAt le_rfl) hgψ_sub0
    (by simpa [fderiv_sub_const_fun] using hgψ_d) (hde p q).isBigO
    (hde p q).fderiv.isBigO).trans_isLittleO
    (isLittleO_norm_rpow_norm_rpow_cobounded (by linarith)), ?_⟩
  have hp0 : (fun y ↦ g (y + e y) k l *
      fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single p 1)) =O[cobounded _]
      fun x ↦ ‖x‖ ^ (σ - 1) :=
    (hgψ0.mul (hde k p).isBigO).congr_right fun x ↦ by simp
  have hp1 : fderiv ℝ (fun y ↦ g (y + e y) k l *
      fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single p 1)) =O[cobounded _]
      fun x ↦ ‖x‖ ^ (σ - 1 - 1) :=
    (isBigO_fderiv_mul_rpow (hgψ_diff k l) ((hde k p).eventually_differentiableAt le_rfl)
      hgψ0 (hgψ_d.trans (isBigO_norm_rpow_norm_rpow_cobounded (by linarith)))
      (hde k p).isBigO (hde k p).fderiv.isBigO).congr_right fun x ↦ by congr 1; ring
  exact (isBigO_fderiv_mul_rpow
    ((hgψ_diff k l).and ((hde k p).eventually_differentiableAt le_rfl) |>.mono
      fun _ h ↦ h.1.mul h.2)
    ((hde l q).eventually_differentiableAt le_rfl) hp0 hp1 (hde l q).isBigO
    (hde l q).fderiv.isBigO).trans_isLittleO
    (isLittleO_norm_rpow_norm_rpow_cobounded (by linarith))

/-- Eventual differentiability and derivative decay of the quadratic remainder in
`pullback (id + e) g - symDeriv e - g(id + e)`. -/
private lemma isLittleO_fderiv_pullback_id_add_rem {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (i j : Fin n) :
    let rem : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (∑ k, (g (y + e y) k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j) *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1)) +
        (∑ l, (g (y + e y) i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) +
        ∑ k, ∑ l, g (y + e y) k l *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)
    (∀ᶠ x in cobounded _, DifferentiableAt ℝ rem x) ∧
      fderiv ℝ rem =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  intro rem
  have hde (p q : Fin n) : IsSymbolAtInfinity 1 (σ - 1)
      fun x ↦ fderiv ℝ (fun z ↦ e z p) x (EuclideanSpace.single q 1) :=
    IsSymbolAtInfinity.fderiv_apply (he.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) p))
      (EuclideanSpace.single q 1)
  have hdiff_ev :=
    (eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
      eventually_differentiableAt_comp_id_add hg he hσ1 k l).and
    (eventually_all.2 fun p ↦ eventually_all.2 fun q ↦
      (hde p q).eventually_differentiableAt le_rfl)
  refine ⟨hdiff_ev.mono fun x ⟨hgx, hdx⟩ ↦ ?_, ?_⟩
  · exact ((DifferentiableAt.fun_sum fun k _ ↦
        ((hgx k j).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) k j)).fun_mul (hdx k i)).fun_add
      (DifferentiableAt.fun_sum fun l _ ↦
        ((hgx i l).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) i l)).fun_mul (hdx l j))).fun_add
      (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
        ((hgx k l).fun_mul (hdx k i)).fun_mul (hdx l j))
  · have hterms := isLittleO_fderiv_pullback_id_add_terms ht hσ1 hσt hσ2 hg he
    have htot := ((IsLittleO.fun_sum (s := Finset.univ) fun k _ ↦ (hterms k j k i).1).add
      (IsLittleO.fun_sum (s := Finset.univ) fun l _ ↦ (hterms i l l j).1)).add
      (IsLittleO.fun_sum (s := Finset.univ) fun k _ ↦
        IsLittleO.fun_sum (s := Finset.univ) fun l _ ↦ (hterms k l i j).2)
    refine htot.congr' (hdiff_ev.mono fun x ⟨hgx, hdx⟩ ↦ ?_) EventuallyEq.rfl
    have hd1 (k : Fin n) : DifferentiableAt ℝ (fun y ↦ (g (y + e y) k j -
        (1 : Matrix (Fin n) (Fin n) ℝ) k j) *
        fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1)) x :=
      ((hgx k j).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) k j)).fun_mul (hdx k i)
    have hd2 (l : Fin n) : DifferentiableAt ℝ (fun y ↦ (g (y + e y) i l -
        (1 : Matrix (Fin n) (Fin n) ℝ) i l) *
        fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) x :=
      ((hgx i l).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) i l)).fun_mul (hdx l j)
    have hd3 (k l : Fin n) : DifferentiableAt ℝ (fun y ↦ g (y + e y) k l *
        fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1) *
        fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) x :=
      ((hgx k l).fun_mul (hdx k i)).fun_mul (hdx l j)
    rw [fderiv_fun_add ((DifferentiableAt.fun_sum fun k _ ↦ hd1 k).fun_add
        (DifferentiableAt.fun_sum fun l _ ↦ hd2 l))
        (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hd3 k l),
      fderiv_fun_add (DifferentiableAt.fun_sum fun k _ ↦ hd1 k)
        (DifferentiableAt.fun_sum fun l _ ↦ hd2 l),
      fderiv_fun_sum fun k _ ↦ hd1 k, fderiv_fun_sum fun l _ ↦ hd2 l,
      fderiv_fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hd3 k l]
    simp_rw [fderiv_fun_sum fun l _ ↦ hd3 _ l]

/-- Derivative decay of the difference `(pullback (id + e) g - symDeriv e) - g`: its derivative is
`o(‖x‖ ^ (1 - n))`. -/
private lemma isLittleO_fderiv_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (i j : Fin n) :
    (fun x ↦ fderiv ℝ (fun y ↦
      coordinatePullback (fun z ↦ z + e z) g y i j -
        (fderiv ℝ (fun z ↦ e z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ e z i) y (EuclideanSpace.single j 1))) x -
      fderiv ℝ (fun y ↦ g y i j) x) =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  have hmain := ((hg i j).isBigO_fderiv_comp_id_add_sub he hσ1).trans_isLittleO
    (isLittleO_norm_rpow_norm_rpow_cobounded (b := 1 - (n : ℝ)) (by linarith))
  obtain ⟨hdrem, hrem⟩ := isLittleO_fderiv_pullback_id_add_rem ht hσ1 hσt hσ2 hg he i j
  refine (hmain.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2
    ((he.eventually_differentiableAt one_le_two).mono fun y hey ↦
      pullback_id_add_sub_symDeriv_eq (g := g) hey i j),
    eventually_differentiableAt_comp_id_add hg he hσ1 i j, hdrem]
    with x hEqx hgx hdremx
  rw [Filter.EventuallyEq.fderiv_eq hEqx, fderiv_fun_add hgx hdremx]
  abel

/-- Decay of the difference of flux densities for `pullback (id + e) g - symDeriv e` vs `g`. -/
private lemma isLittleO_coordinateFluxIntegrand_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) :
    (fun x ↦ coordinateFluxIntegrand (fun y i j ↦
      coordinatePullback (fun z ↦ z + e z) g y i j -
        (fderiv ℝ (fun z ↦ e z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ e z i) y (EuclideanSpace.single j 1))) x -
      coordinateFluxIntegrand g x) =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  have hD (i j k : Fin n) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).isBigO_comp _ _).trans_isLittleO
      (isLittleO_fderiv_pullback_id_add_sub ht hσ1 hσt hσ2 hg he i j)
  refine (IsLittleO.fun_sum (s := Finset.univ) fun j _ ↦ by
    simpa using (IsLittleO.fun_sum (s := Finset.univ) fun i _ ↦
      (hD i j i).sub (hD i i j)).mul_isBigO
      (EuclideanSpace.isBigO_apply_div_norm _ j)).congr_left fun x ↦ ?_
  simp only [coordinateFluxIntegrand_def, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Local `C¹` regularity of the pulled-back coefficients `g₁` and the symmetric derivative `h`
along `ψ(x) = x + e(x)` where `e` and `g` are `C²`. -/
private lemma contDiffAt_pullback_id_add_and_symDeriv
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (he : ContDiffAt ℝ 2 e x) (hg : ∀ k l, ContDiffAt ℝ 2 (fun y ↦ g y k l) (x + e x))
    (i j : Fin n) :
    ContDiffAt ℝ 1 (fun y ↦ coordinatePullback (fun z ↦ z + e z) g y i j) x ∧
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ e z j) y (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ e z i) y (EuclideanSpace.single j 1)) x := by
  have hψ : ContDiffAt ℝ 2 (fun z ↦ z + e z) x := contDiffAt_id.add he
  have hD (k l : Fin n) := he.fderiv_piLp_apply (m := 1) (by norm_num) k (EuclideanSpace.single l 1)
  have hdψ (p q : Fin n) : ContDiffAt ℝ 1
      (fun y ↦ fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single p 1) q) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.contDiffAt.comp x
      ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  simp_rw [coordinatePullback_apply]
  refine ⟨ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦ ?_, (hD j i).add (hD i j)⟩
  exact ((((hg k l).comp x hψ).of_le one_le_two).mul (hdψ i k)).mul (hdψ j l)

/-- At a radius `r` on whose sphere `e`, `g`, and `g ∘ (id + e)` are `C²`, the difference between
the flux of `pullback (id + e) g` and the flux of `g` equals the normalized sphere integral of the
flux density difference for `pullback (id + e) g - symDeriv e` vs `g`. -/
private lemma normalizedCoordinateFlux_pullback_id_add_sub_eq
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (he : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 e x)
    (hg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ i j,
      ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hgψ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ i j,
      ContDiffAt ℝ 2 (fun y ↦ g y i j) (x + e x)) :
    let g₁ := coordinatePullback (fun z ↦ z + e z) g
    let h : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦
      fderiv ℝ (fun z ↦ e z j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ e z i) x (EuclideanSpace.single j 1)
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
`g_ij - δ_ij = O₂(‖x‖ ^ (-t))` with `t > 0`, and let `e = O₂(‖x‖ ^ σ)` with `σ < 1`,
`σ - t - 2 < 1 - n`, and `2 σ - 3 < 1 - n`. Then the pullback of `g` along `ψ(x) = x + e(x)` has
normalized ADM flux differing from that of `g` by `o(1)` as `r → ∞`. -/
theorem tendsto_normalizedCoordinateFlux_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) :
    Tendsto (fun r ↦ normalizedCoordinateFlux (coordinatePullback (fun z ↦ z + e z) g) r -
      normalizedCoordinateFlux g r) atTop (𝓝 0) := by
  by_cases hn : n < 2
  · simp [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  let g₁ := coordinatePullback (fun z ↦ z + e z) g
  let h : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦
    fderiv ℝ (fun z ↦ e z j) x (EuclideanSpace.single i 1) +
      fderiv ℝ (fun z ↦ e z i) x (EuclideanSpace.single j 1)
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
  have hgC2 : ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg i j).eventually_contDiffAt_of_sub
  obtain ⟨R₀, -, hR₀⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      (he.eventually_contDiffAt.and
        (hgC2.and ((he.tendsto_id_add_cobounded hσ1).eventually hgC2)))
  refine hlim'.congr' ((eventually_gt_atTop R₀).mono fun r hr ↦ ?_)
  have hsphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ContDiffAt ℝ 2 e x ∧ (∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x) ∧
        (∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) (x + e x)) := fun x hx ↦
    hR₀ (by rwa [mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hx, not_le])
  exact (normalizedCoordinateFlux_pullback_id_add_sub_eq (fun x hx ↦ (hsphere x hx).1)
    (fun x hx ↦ (hsphere x hx).2.1) (fun x hx ↦ (hsphere x hx).2.2)).symm

end TauCeti
