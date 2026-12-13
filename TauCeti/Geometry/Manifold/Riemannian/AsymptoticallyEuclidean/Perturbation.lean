/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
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
  changes the normalized ADM flux by `o(1)` as `r → ∞`.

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
    simp only [RCLike.re_to_real, RCLike.inner_apply, conj_trivial, antisymmFluxField,
      PiLp.toLp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
  linarith

private lemma contDiffAt_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) : ContDiffAt ℝ 1 (antisymmFluxField ξ) x := by
  have hD (j k : Fin n) :
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single k 1)) x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hξ).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  have hf : (fun y ↦ antisymmFluxField ξ y i) = fun y ↦ ∑ j,
      (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j := by
    ext y; simp [antisymmFluxField]
  rw [hf]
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
  have hD (j k : Fin n) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single k 1)) x :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hξ).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hf : (fun y ↦ antisymmFluxField ξ y i) = fun y ↦ ∑ j,
      (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j := by
    ext y; simp [antisymmFluxField]
  have hsum_eq : fderiv ℝ (fun y ↦ ∑ j,
      (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j) x =
      ∑ j, fderiv ℝ (fun y ↦ (fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
        fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) * y j) x :=
    fderiv_fun_sum fun j _ ↦ ((hD j i).fun_sub (hD i j)).fun_mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  rw [hf, hsum_eq, sum_apply]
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
    have hp : (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) = EuclideanSpace.proj (𝕜 := ℝ) j := rfl
    rw [hp, ContinuousLinearMap.fderiv]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij]
  have hsub : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) -
      fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := by
    rw [fderiv_fun_sub (hD j i) (hD i j)]; rfl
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
  have hD (j k : Fin n) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single k 1)) x :=
    (((hcoord j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hDadd (i j k : Fin n) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z j) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single k 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ξ z i) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single k 1) := by
    rw [fderiv_fun_add (hD j i) (hD i j)]; rfl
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

/-- A real function continuous on `[r - δ, r + δ]` whose integral over every open subinterval
vanishes must vanish at `r`. -/
private lemma eq_zero_of_continuousOn_of_setIntegral_Ioo_eq_zero {F : ℝ → ℝ} {r δ : ℝ}
    (hδ : 0 < δ) (hF : ContinuousOn F (Icc (r - δ) (r + δ)))
    (hzero : ∀ r₁ r₂, r - δ < r₁ → r₁ ≤ r₂ → r₂ < r + δ → ∫ s in Ioo r₁ r₂, F s = 0) :
    F r = 0 := by
  have hpos : ∀ {G : ℝ → ℝ}, ContinuousOn G (Icc (r - δ) (r + δ)) → 0 < G r →
      (∀ r₁ r₂, r - δ < r₁ → r₁ ≤ r₂ → r₂ < r + δ → ∫ s in Ioo r₁ r₂, G s = 0) → False := by
    intro G hGc hG0 hGz
    have hGcat : ContinuousAt G r := hGc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨η, hη, hηG⟩ := Metric.continuousAt_iff.1 hGcat (G r / 2) (half_pos hG0)
    set ε : ℝ := min (η / 2) (δ / 2)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεη : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
    have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hle : ∀ s ∈ Ioo (r - ε) (r + ε), G r / 2 ≤ G s := fun s hs ↦ by
      have hd : dist s r < η := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      have := hηG hd
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hGint : IntegrableOn G (Ioo (r - ε) (r + ε)) :=
      ((hGc.mono (Icc_subset_Icc (by linarith) (by linarith))).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have h1 := setIntegral_mono_on (integrableOn_const (by simp)) hGint measurableSet_Ioo hle
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at h1
    linarith [hGz (r - ε) (r + ε) (by linarith) (by linarith) (by linarith),
      mul_pos (show 0 < 2 * ε by linarith) (half_pos hG0)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos hF.neg (neg_pos.2 hlt) fun r₁ r₂ h1 h2 h3 ↦ by
      simp only [Pi.neg_apply, integral_neg, hzero r₁ r₂ h1 h2 h3, neg_zero]
  · exact hpos hF hgt hzero

/-- For a function `φ` continuous on a closed spherical shell `r - δ ≤ ‖x‖ ≤ r + δ` with
`0 < r - δ`, the weighted sphere integral `s ↦ s * ∫_{sphere 0 s} φ dμHE[n - 1]` is continuous on
`[r - δ, r + δ]`. -/
private lemma continuousOn_mul_setIntegral_sphere (hn : n ≠ 0) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {r δ : ℝ} (hrδ : 0 < r - δ)
    (hφ : ContinuousOn φ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ))) :
    ContinuousOn (fun s : ℝ ↦
      s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s, φ x ∂μHE[n - 1])
      (Icc (r - δ) (r + δ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hK : IsCompact
      (Icc (r - δ) (r + δ) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    isCompact_Icc.prod isCompact_univ
  have hmap : ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ (p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))) (Icc (r - δ) (r + δ) ×ˢ univ) := by
    refine hφ.comp (continuousOn_fst.smul (continuous_subtypeVal.comp continuous_snd).continuousOn)
      ?_
    rintro ⟨s, θ⟩ ⟨hs, -⟩
    have hs0 : 0 ≤ s := by linarith [hs.1]
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hs0, norm_eq_of_mem_sphere θ, mul_one]; exact hs.2
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0, norm_eq_of_mem_sphere θ,
        mul_one, not_lt]; exact hs.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hmap
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    ⟨by rw [toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  have hI : ContinuousOn (fun s : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ (s • (θ : EuclideanSpace ℝ (Fin n)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (Icc (r - δ) (r + δ)) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · intro s hs
      exact (continuousOn_univ.1 (hmap.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ _ ↦ ⟨hs, trivial⟩)).aestronglyMeasurable
    · intro s hs
      exact ae_of_all _ fun θ ↦ hM (s, θ) ⟨hs, trivial⟩
    · exact ae_of_all _ fun θ ↦ hmap.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, trivial⟩
  refine ((continuousOn_id.pow n).mul hI).congr fun s hs ↦ ?_
  have hs0 : 0 < s := by linarith [hs.1]
  have hsp := setIntegral_sphere_eq_smul_integral_toSphere (0 : EuclideanSpace ℝ (Fin n)) hs0 φ
  simp only [finrank_euclideanSpace_fin, zero_add, smul_eq_mul] at hsp
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq, hsp]
  rw [← mul_assoc, mul_comm s (s ^ (n - 1)), ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

/-- On a shell `r₁ < ‖x‖ < r₂` (with `0 < r₁`), the integral of `‖x‖ * φ x` is the interval
integral over `(r₁, r₂)` of `s * ∫_{sphere 0 s} φ dμHE[n - 1]`. -/
private lemma setIntegral_shell_norm_mul_eq_integral_Ioo (hn : n ≠ 0)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hφ : IntegrableOn (fun x ↦ ‖x‖ * φ x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁, ‖x‖ * φ x =
      ∫ s in Ioo r₁ r₂, s * ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) s, φ y ∂μHE[n - 1] := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let s₀ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 r₂ \ closedBall 0 r₁
  have hs₀ : MeasurableSet s₀ := measurableSet_ball.diff measurableSet_closedBall
  let f : EuclideanSpace ℝ (Fin n) → ℝ := s₀.indicator fun x ↦ ‖x‖ * φ x
  have hfint : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) :=
    (integrableOn_indicator_iff hs₀.nullMeasurableSet).2 (hφ.mono_set inter_subset_left)
  have hpol := setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : EuclideanSpace ℝ (Fin n))
    r₂ hfint
  simp only [finrank_euclideanSpace_fin] at hpol
  rw [setIntegral_indicator hs₀, inter_eq_right.2 sdiff_subset] at hpol
  have hsub : Ioo r₁ r₂ ⊆ Ioo 0 r₂ := Ioo_subset_Ioo_left hr₁.le
  rw [hpol, ← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  by_cases hsr : s ∈ Ioo r₁ r₂
  · rw [indicator_of_mem hsr]
    have hsp : EqOn f (fun y ↦ s * φ y) (sphere (0 : EuclideanSpace ℝ (Fin n)) s) := fun y hy ↦ by
      have hyn : ‖y‖ = s := mem_sphere_zero_iff_norm.1 hy
      have hyin : y ∈ s₀ := ⟨mem_ball_zero_iff.2 (hyn.symm ▸ hsr.2), by
        rw [mem_closedBall_zero_iff, hyn, not_le]; exact hsr.1⟩
      simp [f, indicator_of_mem hyin, hyn]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hsp, integral_const_mul]
  · rw [indicator_of_notMem hsr]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hyn : ‖y‖ = s := mem_sphere_zero_iff_norm.1 hy
    have hyout : y ∉ s₀ := by
      rintro ⟨h1, h2⟩; exact hsr ⟨by simpa [hyn] using h2, by simpa [hyn] using h1⟩
    simp [f, indicator_of_notMem hyout]

/-- A function that is `C²` at every point of `sphere 0 r` (`r > 0`) is `C²` on a closed spherical
shell `r - δ ≤ ‖x‖ ≤ r + δ` with `0 < δ ≤ r / 2`. -/
private lemma exists_shell_contDiffAt_of_sphere
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hξ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 ξ x) :
    ∃ δ > 0, δ ≤ r / 2 ∧ ∀ x, r - δ ≤ ‖x‖ → ‖x‖ ≤ r + δ → ContDiffAt ℝ 2 ξ x := by
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin n) | ContDiffAt ℝ 2 ξ x} :=
    isOpen_iff_mem_nhds.2 fun x hx ↦ hx.eventually (by simp)
  obtain ⟨δ₀, hδ₀, hthick⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).exists_thickening_subset_open hU hξ
  refine ⟨min (δ₀ / 2) (r / 2), lt_min (by positivity) (by positivity), min_le_right _ _,
    fun x h1 h2 ↦ ?_⟩
  have hδr : min (δ₀ / 2) (r / 2) ≤ r / 2 := min_le_right _ _
  have hx0 : 0 < ‖x‖ := by linarith
  let y : EuclideanSpace ℝ (Fin n) := (r / ‖x‖) • x
  have hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx0.ne']
  have hxy : dist x y < δ₀ := by
    have hsub : x - y = (1 - r / ‖x‖) • x := by simp [y, sub_smul]
    have hprod : |1 - r / ‖x‖| * ‖x‖ = |‖x‖ - r| := by
      calc |1 - r / ‖x‖| * ‖x‖ = |1 - r / ‖x‖| * |‖x‖| := by rw [abs_of_pos hx0]
        _ = |(1 - r / ‖x‖) * ‖x‖| := (abs_mul _ _).symm
        _ = |‖x‖ - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hprod, abs_lt]
    have : min (δ₀ / 2) (r / 2) < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    constructor <;> linarith
  exact hthick (mem_thickening_iff.2 ⟨y, hy, hxy⟩)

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
  · rcases hr.eq_or_lt with rfl | hrlt
    · simp only [normalizedCoordinateFlux_def, sphere_zero]
      rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [mem_singleton_iff.1 hx],
        zero_div]
    · simp [normalizedCoordinateFlux_def, Metric.sphere_eq_empty_of_neg hrlt]
  by_cases hn : n = 0
  · exact normalizedCoordinateFlux_eq_zero_of_lt_two h (by omega) r
  obtain ⟨δ, hδ, hδr, hshell⟩ := exists_shell_contDiffAt_of_sphere hr hξ
  have hcont_h : ContinuousOn (coordinateFluxIntegrand h)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + δ) \ ball 0 (r - δ)) := by
    refine continuousOn_coordinateFluxIntegrand (fun h0 ↦ by
      have : r - δ ≤ 0 := by simpa using h0.2
      linarith) fun i j x hx ↦ ?_
    have hxξ : ContDiffAt ℝ 2 ξ x := hshell x (not_lt.1 (by simpa using hx.2))
      (mem_closedBall_zero_iff.1 hx.1)
    have hD (k l : Fin n) :
        ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ ξ z k) y (EuclideanSpace.single l 1)) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hxξ).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const
    exact (((hD j i).add (hD i j)).fderiv_right (m := 0) (by norm_num)).continuousAt
      |>.continuousWithinAt
  have hFr0 : (fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
      coordinateFluxIntegrand h x ∂μHE[n - 1]) r = 0 := by
    refine eq_zero_of_continuousOn_of_setIntegral_Ioo_eq_zero
      (F := fun s : ℝ ↦ s * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
        coordinateFluxIntegrand h x ∂μHE[n - 1]) hδ
      (continuousOn_mul_setIntegral_sphere hn (by linarith) hcont_h) fun r₁ r₂ hr₁ hr₁₂ hr₂ ↦ ?_
    have hr₁0 : 0 < r₁ := by linarith
    have hc : IntegrableOn (fun x ↦ ‖x‖ * coordinateFluxIntegrand h x)
        (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁) :=
      ((continuous_norm.continuousOn.mul hcont_h).integrableOn_compact
        ((isCompact_closedBall 0 (r + δ)).diff isOpen_ball)).mono_set fun x hx ↦
          ⟨mem_closedBall_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hx.1]),
            by rw [mem_ball_zero_iff, not_lt]; linarith [not_le.1 (by simpa using hx.2)]⟩
    rw [← setIntegral_shell_norm_mul_eq_integral_Ioo hn hr₁0 hc,
      ← setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦
        trace_fderiv_antisymmFluxField (hshell x (by linarith [not_le.1 (by simpa using hx.2)])
          (by linarith [mem_ball_zero_iff.1 hx.1]))
          (norm_pos_iff.1 (by linarith [not_le.1 (by simpa using hx.2)])),
      integral_divergence_ball_sdiff_closedBall hr₁0.le hr₁₂ fun x hx ↦
        contDiffAt_antisymmFluxField (hshell x (by linarith [not_lt.1 (by simpa using hx.2)])
          (by linarith [mem_closedBall_zero_iff.1 hx.1]))]
    simp [inner_antisymmFluxField_self]
  simp [normalizedCoordinateFlux_def, (mul_eq_zero.1 hFr0).resolve_left hr.ne']

/-! ### Asymptotic perturbations of the identity -/

/-- If `e = O₂(‖x‖ ^ σ)` with `σ < 1`, then `ψ(x) = x + e(x)` satisfies `‖e x‖ ≤ ‖x‖ / 2` near
infinity, `‖ψ x‖ =Θ ‖x‖`, and `ψ` tends to `cobounded`. -/
private lemma eventually_id_add_bounds {σ : ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (he : IsSymbolAtInfinity 2 σ e) (hσ1 : σ < 1) :
    (∀ᶠ x in cobounded _, ‖e x‖ ≤ ‖x‖ / 2) ∧
      ((fun x ↦ ‖x + e x‖) =Θ[cobounded _] fun x ↦ ‖x‖) ∧
      Tendsto (fun x ↦ x + e x) (cobounded _) (cobounded _) := by
  have he_o : e =o[cobounded _] fun x ↦ x :=
    he.isBigO.trans_isLittleO
      (((isLittleO_norm_rpow_norm_rpow_cobounded (E := EuclideanSpace ℝ (Fin n)) hσ1).congr_right
        fun x ↦ Real.rpow_one ‖x‖).of_norm_right)
  have hhalf : ∀ᶠ x in cobounded _, ‖e x‖ ≤ ‖x‖ / 2 := by
    simpa [div_eq_inv_mul] using he_o.def (c := (2 : ℝ)⁻¹) (by positivity)
  have hΘ : (fun x ↦ ‖x + e x‖) =Θ[cobounded _] fun x ↦ ‖x‖ := by
    refine ⟨IsBigO.of_bound 2 (hhalf.mono fun x hx ↦ ?_),
      IsBigO.of_bound 2 (hhalf.mono fun x hx ↦ ?_)⟩
    · rw [norm_norm, norm_norm]; linarith [norm_add_le x (e x), norm_nonneg x]
    · rw [norm_norm, norm_norm]
      have hsub : ‖x‖ - ‖e x‖ ≤ ‖x + e x‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le x (-e x)
      linarith
  exact ⟨hhalf, hΘ, tendsto_cobounded_of_isBigO_id hΘ.2.of_norm_left.of_norm_right⟩

/-- If `‖v‖ ≤ ‖x‖ / 2`, every point `y` on the segment between `x` and `x + v` satisfies
`‖x‖ / 2 ≤ ‖y‖`. -/
private lemma norm_div_two_le_of_mem_segment {x v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ ‖x‖ / 2) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ segment ℝ x (x + v)) :
    ‖x‖ / 2 ≤ ‖y‖ := by
  rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : a • x + b • (x + v) = x + b • v := by
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
  rw [h1]
  have hsub : ‖x‖ - ‖b • v‖ ≤ ‖x + b • v‖ := by
    simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le x (-(b • v))
  rw [norm_smul, Real.norm_of_nonneg hb] at hsub
  have : b * ‖v‖ ≤ 1 * (‖x‖ / 2) := mul_le_mul (by linarith) hv (norm_nonneg _) zero_le_one
  linarith

/-- Mean-value bound on `fderiv f (x + e x) - fderiv f x` for a symbol `f - c = O₂(‖x‖ ^ (-t))`
and a perturbation `e = O₂(‖x‖ ^ σ)` with `t > 0` and `σ < 1`. -/
private lemma isBigO_fderiv_apply_id_add_sub {t σ c : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t)
    (hf : IsSymbolAtInfinity 2 (-t) fun x ↦ f x - c)
    (he : IsSymbolAtInfinity 2 σ e) (hσ1 : σ < 1) :
    (fun x ↦ fderiv ℝ f (x + e x) - fderiv ℝ f x) =O[cobounded _]
      fun x ↦ ‖x‖ ^ (σ - t - 2) := by
  obtain ⟨hhalf, _, _⟩ := eventually_id_add_bounds he hσ1
  have hDf : IsSymbolAtInfinity 1 (-t - 1) (fderiv ℝ f) := hf.fderiv_of_sub
  have hD2f : fderiv ℝ (fderiv ℝ f) =O[cobounded _] fun x ↦ ‖x‖ ^ (-t - 2) := by
    simpa [sub_sub, one_add_one_eq_two] using hDf.fderiv.isBigO
  obtain ⟨C₂, hC₂⟩ := hD2f.bound
  obtain ⟨Ce, hCe⟩ := he.isBigO.bound
  obtain ⟨R₀, -, hR₀⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      ((hDf.eventually_differentiableAt le_rfl).and hC₂)
  refine IsBigO.of_bound (|C₂| * (2 : ℝ) ^ (t + 2) * Ce) ?_
  filter_upwards [hhalf, hCe, eventually_cobounded_le_norm (max (2 * R₀ + 1) 1)]
    with x hxh hxe hxR
  have hx0 : 0 < ‖x‖ := by linarith [le_max_right (2 * R₀ + 1) 1]
  have hseg : ∀ y ∈ segment ℝ x (x + e x),
      y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ∧ ‖x‖ / 2 ≤ ‖y‖ := fun y hy ↦ by
    have hylow := norm_div_two_le_of_mem_segment hxh hy
    exact ⟨by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
              linarith [le_max_left (2 * R₀ + 1) 1], hylow⟩
  have hmvt := (convex_segment x (x + e x)).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ f) (C := |C₂| * (2 : ℝ) ^ (t + 2) * ‖x‖ ^ (-t - 2))
    (fun y hy ↦ (hR₀ (hseg y hy).1).1) (fun y hy ↦ ?_)
    (left_mem_segment ℝ x (x + e x)) (right_mem_segment ℝ x (x + e x))
  · rw [add_sub_cancel_left] at hmvt
    have hpow : ‖x‖ ^ (-t - 2) * ‖x‖ ^ σ = ‖x‖ ^ (σ - t - 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hxe ⊢
    calc ‖fderiv ℝ f (x + e x) - fderiv ℝ f x‖
        ≤ |C₂| * (2 : ℝ) ^ (t + 2) * ‖x‖ ^ (-t - 2) * ‖e x‖ := hmvt
      _ ≤ |C₂| * (2 : ℝ) ^ (t + 2) * ‖x‖ ^ (-t - 2) * (Ce * ‖x‖ ^ σ) := by gcongr
      _ = |C₂| * (2 : ℝ) ^ (t + 2) * Ce * ‖x‖ ^ (σ - t - 2) := by rw [← hpow]; ring
  · have hy0 : 0 < ‖y‖ := by linarith [(hseg y hy).2]
    have hbd := (hR₀ (hseg y hy).1).2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at hbd
    have hdiv : (‖x‖ / 2) ^ (-t - 2) = (2 : ℝ) ^ (t + 2) * ‖x‖ ^ (-t - 2) := by
      rw [Real.div_rpow hx0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
      congr 1; ring_nf
    calc ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C₂ * ‖y‖ ^ (-t - 2) := hbd
      _ ≤ |C₂| * (‖x‖ / 2) ^ (-t - 2) := mul_le_mul (le_abs_self C₂)
          (Real.rpow_le_rpow_of_nonpos (by positivity) (hseg y hy).2 (by linarith))
          (Real.rpow_nonneg hy0.le _) (abs_nonneg C₂)
      _ = |C₂| * (2 : ℝ) ^ (t + 2) * ‖x‖ ^ (-t - 2) := by rw [hdiv]; ring

/-- For a scalar symbol `f - c = O₂(‖x‖ ^ (-t))` (`t > 0`) and a perturbation `e = O₂(‖x‖ ^ σ)`
with `σ < 1`, the derivative of `y ↦ f (y + e y)` differs from that of `f` by
`O(‖x‖ ^ (σ - t - 2))`. -/
private lemma isBigO_fderiv_comp_id_add_sub {t σ c : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t)
    (hf : IsSymbolAtInfinity 2 (-t) fun x ↦ f x - c)
    (he : IsSymbolAtInfinity 2 σ e) (hσ1 : σ < 1) :
    (fun x ↦ fderiv ℝ (fun y ↦ f (y + e y)) x - fderiv ℝ f x) =O[cobounded _]
      fun x ↦ ‖x‖ ^ (σ - t - 2) := by
  obtain ⟨_, hΘ, hlim⟩ := eventually_id_add_bounds he hσ1
  have h1 : (fun x ↦ fderiv ℝ f (x + e x)) =O[cobounded _] fun x ↦ ‖x‖ ^ (-t - 1) :=
    (hf.fderiv_of_sub.isBigO.comp_tendsto hlim).trans
      (hΘ.rpow (r := -t - 1) (.of_forall fun _ ↦ norm_nonneg _)
        (.of_forall fun _ ↦ norm_nonneg _)).isBigO
  have hterm2 : (fun x ↦ (fderiv ℝ f (x + e x)).comp (fderiv ℝ e x)) =O[cobounded _]
      fun x ↦ ‖x‖ ^ (σ - t - 2) := by
    obtain ⟨C₁, hC₁⟩ := h1.bound
    obtain ⟨C₂, hC₂⟩ := he.fderiv.isBigO.bound
    refine IsBigO.of_bound (|C₁| * |C₂|) ?_
    filter_upwards [hC₁, hC₂, eventually_cobounded_le_norm 1] with x hx1 hx2 hxR
    have hx0 : 0 < ‖x‖ := one_pos.trans_le hxR
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx1 hx2 ⊢
    have hpow : ‖x‖ ^ (-t - 1) * ‖x‖ ^ (σ - 1) = ‖x‖ ^ (σ - t - 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc ‖(fderiv ℝ f (x + e x)).comp (fderiv ℝ e x)‖
        ≤ ‖fderiv ℝ f (x + e x)‖ * ‖fderiv ℝ e x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (|C₁| * ‖x‖ ^ (-t - 1)) * (|C₂| * ‖x‖ ^ (σ - 1)) := by
          refine mul_le_mul (hx1.trans ?_) (hx2.trans ?_) (norm_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.rpow_nonneg hx0.le _)
          · exact mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_nonneg hx0.le _)
      _ = |C₁| * |C₂| * ‖x‖ ^ (σ - t - 2) := by rw [← hpow]; ring
  refine ((isBigO_fderiv_apply_id_add_sub ht hf he hσ1).add hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hlim.eventually (hf.eventually_differentiableAt one_le_two),
    he.eventually_differentiableAt one_le_two] with x hfx hex
  have hfx' : DifferentiableAt ℝ f (x + e x) := by simpa using hfx.add_const c
  have hcomp : HasFDerivAt (fun y ↦ f (y + e y))
      ((fderiv ℝ f (x + e x)).comp (ContinuousLinearMap.id ℝ _ + fderiv ℝ e x)) x :=
    hfx'.hasFDerivAt.comp x ((hasFDerivAt_id x).add hex.hasFDerivAt)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]
  abel

/-- Product-rule derivative estimate at infinity for two real-valued functions. -/
private lemma isBigO_fderiv_mul_rpow {u v : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ}
    (hud : ∀ᶠ x in cobounded _, DifferentiableAt ℝ u x)
    (hvd : ∀ᶠ x in cobounded _, DifferentiableAt ℝ v x)
    (hu0 : u =O[cobounded _] fun x ↦ ‖x‖ ^ α)
    (hu1 : fderiv ℝ u =O[cobounded _] fun x ↦ ‖x‖ ^ (α - 1))
    (hv0 : v =O[cobounded _] fun x ↦ ‖x‖ ^ β)
    (hv1 : fderiv ℝ v =O[cobounded _] fun x ↦ ‖x‖ ^ (β - 1)) :
    fderiv ℝ (fun x ↦ u x * v x) =O[cobounded _] fun x ↦ ‖x‖ ^ (α + β - 1) := by
  have h1 : (fun x ↦ u x • fderiv ℝ v x) =O[cobounded _] fun x ↦ ‖x‖ ^ (α + β - 1) := by
    refine (hu0.smul hv1).trans_eventuallyEq ?_
    filter_upwards [eventually_cobounded_le_norm 1] with x hx
    rw [smul_eq_mul, ← Real.rpow_add (one_pos.trans_le hx)]; congr 1; ring
  have h2 : (fun x ↦ v x • fderiv ℝ u x) =O[cobounded _] fun x ↦ ‖x‖ ^ (α + β - 1) := by
    refine (hv0.smul hu1).trans_eventuallyEq ?_
    filter_upwards [eventually_cobounded_le_norm 1] with x hx
    rw [smul_eq_mul, ← Real.rpow_add (one_pos.trans_le hx)]; congr 1; ring
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hud, hvd] with x hu hv
  exact (fderiv_fun_mul hu hv).symm

/-- Algebraic splitting of the metric pulled back along `ψ(y) = y + e(y)` into `g(ψ(y))`, the
symmetric derivative `∂ᵢeⱼ + ∂ⱼeᵢ`, and the quadratic remainder. -/
private lemma pullback_id_add_sub_symDeriv_eq {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hey : DifferentiableAt ℝ e y) (i j : Fin n) :
    (∑ k, ∑ l, g (y + e y) k l *
        fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single i 1) k *
        fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single j 1) l) -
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
        fderiv ℝ (fun z ↦ e z q) y (EuclideanSpace.single p 1) := by
      have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp y hey.hasFDerivAt).fderiv
      exact (congrArg (fun L ↦ L (EuclideanSpace.single p 1)) hcomp).symm
    rw [h1, add_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, h2, Matrix.one_apply]
    congr 1
    by_cases hqp : q = p
    · subst hqp; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hqp]
  simp only [hD, mul_add, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun k l ↦ if k = i then g (y + e y) k l *
    fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  ring

/-- Partial derivatives of a symbol `e = O₂(‖x‖ ^ σ)` are symbols of order `σ - 1` and regularity
`1` at infinity. -/
private lemma isSymbolAtInfinity_fderiv_apply_single {σ : ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (he : IsSymbolAtInfinity 2 σ e) (q p : Fin n) :
    IsSymbolAtInfinity 1 (σ - 1)
      fun x ↦ fderiv ℝ (fun z ↦ e z q) x (EuclideanSpace.single p 1) :=
  (he.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) q)).fderiv.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p 1))

/-- Differentiability near infinity of `y ↦ g (y + e y) k l`. -/
private lemma eventually_differentiableAt_comp_id_add {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (hσ1 : σ < 1) (k l : Fin n) :
    ∀ᶠ x in cobounded _, DifferentiableAt ℝ (fun y ↦ g (y + e y) k l) x := by
  obtain ⟨_, _, hlim⟩ := eventually_id_add_bounds he hσ1
  filter_upwards [hlim.eventually ((hg k l).eventually_differentiableAt one_le_two),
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
  obtain ⟨_, hΘ, hlim⟩ := eventually_id_add_bounds he hσ1
  have hde := isSymbolAtInfinity_fderiv_apply_single he
  have hgψ_diff := eventually_differentiableAt_comp_id_add hg he hσ1
  have hgψ_sub0 :
      (fun x ↦ g (x + e x) k l - (1 : Matrix (Fin n) (Fin n) ℝ) k l) =O[cobounded _]
        fun x ↦ ‖x‖ ^ (-t) :=
    ((hg k l).isBigO.comp_tendsto hlim).trans
      (hΘ.rpow (r := -t) (.of_forall fun _ ↦ norm_nonneg _)
        (.of_forall fun _ ↦ norm_nonneg _)).isBigO
  have hgψ_d : fderiv ℝ (fun y ↦ g (y + e y) k l) =O[cobounded _] fun x ↦ ‖x‖ ^ (-t - 1) :=
    (((isBigO_fderiv_comp_id_add_sub ht (hg k l) he hσ1).trans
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

/-- Derivative decay of the quadratic remainder in
`pullback (id + e) g - symDeriv e - g(id + e)`. -/
private lemma isLittleO_fderiv_pullback_id_add_rem {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) (i j : Fin n) :
    fderiv ℝ (fun y ↦
      (∑ k, (g (y + e y) k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j) *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1)) +
        (∑ l, (g (y + e y) i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) +
        ∑ k, ∑ l, g (y + e y) k l *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) =o[cobounded _]
      fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  have hterms := isLittleO_fderiv_pullback_id_add_terms ht hσ1 hσt hσ2 hg he
  have htot := ((IsLittleO.fun_sum (s := Finset.univ) fun k _ ↦ (hterms k j k i).1).add
    (IsLittleO.fun_sum (s := Finset.univ) fun l _ ↦ (hterms i l l j).1)).add
    (IsLittleO.fun_sum (s := Finset.univ) fun k _ ↦
      IsLittleO.fun_sum (s := Finset.univ) fun l _ ↦ (hterms k l i j).2)
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
      eventually_differentiableAt_comp_id_add hg he hσ1 k l,
    eventually_all.2 fun p ↦ eventually_all.2 fun q ↦
      (isSymbolAtInfinity_fderiv_apply_single he p q).eventually_differentiableAt le_rfl]
    with x hgx hdx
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
      (∑ k, ∑ l, g (y + e y) k l *
          fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single i 1) k *
          fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single j 1) l) -
        (fderiv ℝ (fun z ↦ e z j) y (EuclideanSpace.single i 1) +
          fderiv ℝ (fun z ↦ e z i) y (EuclideanSpace.single j 1))) x -
      fderiv ℝ (fun y ↦ g y i j) x) =o[cobounded _] fun x ↦ ‖x‖ ^ (1 - (n : ℝ)) := by
  have hmain := (isBigO_fderiv_comp_id_add_sub ht (hg i j) he hσ1).trans_isLittleO
    (isLittleO_norm_rpow_norm_rpow_cobounded hσt)
  have hrem := isLittleO_fderiv_pullback_id_add_rem ht hσ1 hσt hσ2 hg he i j
  refine (hmain.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2
    ((he.eventually_differentiableAt one_le_two).mono fun y hey ↦
      pullback_id_add_sub_symDeriv_eq (g := g) hey i j),
    eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
      eventually_differentiableAt_comp_id_add hg he hσ1 k l,
    eventually_all.2 fun p ↦ eventually_all.2 fun q ↦
      (isSymbolAtInfinity_fderiv_apply_single he p q).eventually_differentiableAt le_rfl]
    with x hEqx hgx hdx
  have hdrem : DifferentiableAt ℝ (fun y ↦
      (∑ k, (g (y + e y) k j - (1 : Matrix (Fin n) (Fin n) ℝ) k j) *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1)) +
        (∑ l, (g (y + e y) i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) +
        ∑ k, ∑ l, g (y + e y) k l *
          fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z ↦ e z l) y (EuclideanSpace.single j 1)) x :=
    ((DifferentiableAt.fun_sum fun k _ ↦
        ((hgx k j).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) k j)).mul (hdx k i)).add
      (DifferentiableAt.fun_sum fun l _ ↦
        ((hgx i l).sub_const ((1 : Matrix (Fin n) (Fin n) ℝ) i l)).mul (hdx l j))).add
      (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
        ((hgx k l).mul (hdx k i)).mul (hdx l j))
  rw [Filter.EventuallyEq.fderiv_eq hEqx, fderiv_fun_add (hgx i j) hdrem]
  abel

/-- Decay of the difference of flux densities for `pullback (id + e) g - symDeriv e` vs `g`. -/
private lemma isLittleO_coordinateFluxIntegrand_pullback_id_add_sub {t σ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t) (hσ1 : σ < 1)
    (hσt : σ - t - 2 < 1 - (n : ℝ)) (hσ2 : 2 * σ - 3 < 1 - (n : ℝ))
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (he : IsSymbolAtInfinity 2 σ e) :
    (fun x ↦ coordinateFluxIntegrand (fun y i j ↦
      (∑ k, ∑ l, g (y + e y) k l *
          fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single i 1) k *
          fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single j 1) l) -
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
    ContDiffAt ℝ 1 (fun y ↦ ∑ k, ∑ l, g (y + e y) k l *
        fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single i 1) k *
        fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single j 1) l) x ∧
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ e z j) y (EuclideanSpace.single i 1) +
        fderiv ℝ (fun z ↦ e z i) y (EuclideanSpace.single j 1)) x := by
  have hψ : ContDiffAt ℝ 2 (fun z ↦ z + e z) x := contDiffAt_id.add he
  have hD (k l : Fin n) :
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ e z k) y (EuclideanSpace.single l 1)) x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x he).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const
  have hdψ (p q : Fin n) : ContDiffAt ℝ 1
      (fun y ↦ fderiv ℝ (fun z ↦ z + e z) y (EuclideanSpace.single p 1) q) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.contDiffAt.comp x
      ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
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
    let g₁ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦
      ∑ k, ∑ l, g (x + e x) k l *
        fderiv ℝ (fun z ↦ z + e z) x (EuclideanSpace.single i 1) k *
        fderiv ℝ (fun z ↦ z + e z) x (EuclideanSpace.single j 1) l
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
    Tendsto (fun r ↦ normalizedCoordinateFlux (fun x i j ↦
      ∑ k, ∑ l, g (x + e x) k l *
        fderiv ℝ (fun z ↦ z + e z) x (EuclideanSpace.single i 1) k *
        fderiv ℝ (fun z ↦ z + e z) x (EuclideanSpace.single j 1) l) r -
      normalizedCoordinateFlux g r) atTop (𝓝 0) := by
  by_cases hn : n < 2
  · simp [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  let g₁ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦
    ∑ k, ∑ l, g (x + e x) k l *
      fderiv ℝ (fun z ↦ z + e z) x (EuclideanSpace.single i 1) k *
      fderiv ℝ (fun z ↦ z + e z) x (EuclideanSpace.single j 1) l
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
  obtain ⟨_, _, hlimψ⟩ := eventually_id_add_bounds he hσ1
  have hgC2 : ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg i j).eventually_contDiffAt_of_sub
  obtain ⟨R₀, -, hR₀⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      (he.eventually_contDiffAt.and (hgC2.and (hlimψ.eventually hgC2)))
  refine hlim'.congr' ((eventually_gt_atTop R₀).mono fun r hr ↦ ?_)
  have hsphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ContDiffAt ℝ 2 e x ∧ (∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x) ∧
        (∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) (x + e x)) := fun x hx ↦
    hR₀ (by rwa [mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hx, not_le])
  exact (normalizedCoordinateFlux_pullback_id_add_sub_eq (fun x hx ↦ (hsphere x hx).1)
    (fun x hx ↦ (hsphere x hx).2.1) (fun x hx ↦ (hsphere x hx).2.2)).symm

end TauCeti
