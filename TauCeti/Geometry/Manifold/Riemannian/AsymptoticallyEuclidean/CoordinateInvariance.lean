/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ChartChange
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Exhaustion
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Mass
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Perturbation
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Matrix
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Coordinate invariance of the ADM mass

This file proves that the ADM mass of an asymptotically Euclidean end of order `t > (n - 2) / 2`
with integrable scalar curvature is independent of the choice of asymptotically Euclidean
coordinates (Bartnik's theorem; Lee–Parker, Theorem 9.6).

Given two coordinate representations `g₁` and `g₂` of the same metric near infinity related by a
`C²` coordinate change `ψ` with `‖x‖ = O(‖ψ x‖)` and `g₁ - δ, g₂ - δ = O₂(|x| ^ (-t))`, the
rigidity theorem `TauCeti.exists_isSymbolAtInfinity_sub_of_pullback` decomposes `ψ` as a Euclidean
rigid motion plus a lower-order error: `ψ(x) = A x + c + e(x)` with `A` a linear isometry, `c` a
translation, and `e = O₂(|x| ^ (1 - t + ε))` for every `ε > 0`. Writing `ψ = T_c ∘ A ∘ ψ₀` with
`ψ₀(x) = x + A⁻¹ e(x)`, invariance of the ADM mass reduces to three steps:

1. **Orthogonal invariance** (`LinearIsometryEquiv.normalizedCoordinateFlux_pullback`):
   pulling back the metric coefficients by a linear isometry `A` rotates `coordinateFluxIntegrand`
   by `A` and leaves `normalizedCoordinateFlux` unchanged at every radius on whose sphere the
   coefficients are differentiable.
2. **Translation invariance** (`TauCeti.tendsto_normalizedCoordinateFlux_comp_add_iff`):
   when the linearized scalar curvature is integrable at infinity, the non-concentric divergence
   identity
   `TauCeti.normalizedCoordinateFlux_sub_comp_add_eq_setIntegral_linearizedScalarCurvature`
   bounds the absolute difference between the translated flux at radius `r` and the original flux
   at radius `r + ‖c‖` by the normalized tail integral of the absolute linearized scalar curvature
   outside radius `r - ‖c‖`, which vanishes as `r → ∞`.
3. **Asymptotic perturbations of the identity**
   (`TauCeti.tendsto_normalizedCoordinateFlux_pullback_id_add_sub` from `Perturbation.lean`).

Passing to a smooth Riemannian manifold `M` with its Riemannian distance (`IsRiemannianManifold`),
if two asymptotically Euclidean ends `φ₁` and `φ₂` satisfy `φ₁ x ∈ φ₂ '' (closedBall 0 R₂)ᶜ`
for large `‖x‖`, then the transition map `ψ = φ₂⁻¹ ∘ φ₁` satisfies `‖ψ x‖ / ‖x‖ → 1` by
`TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_dist_div_norm`, yielding both the manifold form of
Lee–Parker Theorem 9.5
(`TauCeti.IsAsymptoticallyEuclideanEnd.exists_forall_isSymbolAtInfinity_sub_comp_symm`) and
coordinate invariance of the ADM mass
(`IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image`).

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3–§4 (Theorem 4.2, coordinate invariance of the mass).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9
  (Theorems 9.5 and 9.6).
-/

public section

noncomputable section

open Asymptotics Bornology Bundle Filter Manifold MeasureTheory Measure Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace LinearIsometryEquiv

open TauCeti

variable {n : ℕ}

/-! ### Orthogonal invariance of the ADM flux -/

/-- Partial derivative of orthogonally pulled-back metric coefficients. -/
private lemma fderiv_pullback
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ k l, DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) (i j p : Fin n) :
    fderiv ℝ (fun y ↦ coordinatePullback A g y i j) x (EuclideanSpace.single p 1) =
      ∑ k, ∑ l, ∑ q, fderiv ℝ (fun z ↦ g z k l) (A x) (EuclideanSpace.single q 1) *
        A (EuclideanSpace.single p 1) q * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l := by
  simp_rw [coordinatePullback_linearIsometryEquiv]
  have hterm (k l : Fin n) : DifferentiableAt ℝ (fun y ↦ g (A y) k l *
      A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) x :=
    (((hg k l).comp x A.toContinuousLinearMap.differentiableAt).mul_const _).mul_const _
  rw [fderiv_fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦ hterm k l, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_fun_sum fun l _ ↦ hterm k l, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h0 : HasFDerivAt (fun y ↦ g (A y) k l)
      ((fderiv ℝ (fun z ↦ g z k l) (A x)).comp A.toContinuousLinearMap) x :=
    (hg k l).hasFDerivAt.comp x A.toContinuousLinearMap.hasFDerivAt
  have hf1 : fderiv ℝ (fun y ↦ g (A y) k l * A (EuclideanSpace.single i 1) k *
      A (EuclideanSpace.single j 1) l) x (EuclideanSpace.single p 1) =
      fderiv ℝ (fun z ↦ g z k l) (A x) (A (EuclideanSpace.single p 1)) *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l := by
    rw [((h0.mul_const _).mul_const _).fderiv]
    simp [mul_comm, mul_left_comm]
  have hexp := (fderiv ℝ (fun z ↦ g z k l) (A x)).toLinearMap.apply_eq_sum_smul_apply_single
    (A (EuclideanSpace.single p 1))
  rw [hf1, ← ContinuousLinearMap.coe_coe, hexp, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]; ring

/-- Orthogonal contraction of a 3-tensor `F r s t` against row-orthonormal factors `a r i * a s i`
and the rotated radial vector `a t j * (x j / ‖x‖)`. -/
private lemma sum_contract_orthog (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ j, (∑ i, ∑ r, ∑ s, ∑ t,
        F r s t * A (EuclideanSpace.single i 1) r * A (EuclideanSpace.single i 1) s *
          A (EuclideanSpace.single j 1) t) * (x j / ‖x‖) =
      ∑ t, (∑ r, F r r t) * (A x t / ‖x‖) := by
  simp_rw [Finset.sum_mul]
  have hreidx : ∑ j, ∑ i, ∑ r, ∑ s, ∑ t,
        F r s t * A (EuclideanSpace.single i 1) r * A (EuclideanSpace.single i 1) s *
          A (EuclideanSpace.single j 1) t * (x j / ‖x‖) =
      ∑ rst : (Fin n × Fin n) × Fin n, ∑ ji : Fin n × Fin n,
        F rst.1.1 rst.1.2 rst.2 * A (EuclideanSpace.single ji.2 1) rst.1.1 *
          A (EuclideanSpace.single ji.2 1) rst.1.2 * A (EuclideanSpace.single ji.1 1) rst.2 *
          (x ji.1 / ‖x‖) := by
    calc ∑ j, ∑ i, ∑ r, ∑ s, ∑ t,
            F r s t * A (EuclideanSpace.single i 1) r * A (EuclideanSpace.single i 1) s *
              A (EuclideanSpace.single j 1) t * (x j / ‖x‖)
        = ∑ ji : Fin n × Fin n, ∑ rst : (Fin n × Fin n) × Fin n,
            F rst.1.1 rst.1.2 rst.2 * A (EuclideanSpace.single ji.2 1) rst.1.1 *
              A (EuclideanSpace.single ji.2 1) rst.1.2 * A (EuclideanSpace.single ji.1 1) rst.2 *
              (x ji.1 / ‖x‖) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      _ = _ := Finset.sum_comm
  have hinner (rst : (Fin n × Fin n) × Fin n) :
      ∑ ji : Fin n × Fin n, F rst.1.1 rst.1.2 rst.2 * A (EuclideanSpace.single ji.2 1) rst.1.1 *
          A (EuclideanSpace.single ji.2 1) rst.1.2 * A (EuclideanSpace.single ji.1 1) rst.2 *
          (x ji.1 / ‖x‖) =
        if rst.1.1 = rst.1.2 then F rst.1.1 rst.1.2 rst.2 * (A x rst.2 / ‖x‖) else 0 := by
    rw [Fintype.sum_prod_type]
    have hfac (j i : Fin n) : F rst.1.1 rst.1.2 rst.2 * A (EuclideanSpace.single i 1) rst.1.1 *
        A (EuclideanSpace.single i 1) rst.1.2 * A (EuclideanSpace.single j 1) rst.2 *
        (x j / ‖x‖) =
        (F rst.1.1 rst.1.2 rst.2 * (A (EuclideanSpace.single j 1) rst.2 * x j / ‖x‖)) *
          (A (EuclideanSpace.single i 1) rst.1.1 * A (EuclideanSpace.single i 1) rst.1.2) := by ring
    simp_rw [hfac, ← Finset.mul_sum, A.sum_apply_single_mul_apply_single]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    have hAx : ∑ j, A (EuclideanSpace.single j 1) rst.2 * x j = A x rst.2 := by
      simpa [mul_comm] using
        (A.toLinearMap.apply_apply_eq_sum_mul_apply_single x rst.2).symm
    rw [hAx]
    split_ifs <;> ring
  rw [hreidx]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Orthogonal invariance of the flux density.** Pulling back metric coefficients `g` by a
linear isometric equivalence `A` evaluates `coordinateFluxIntegrand` at `A x`. -/
theorem coordinateFluxIntegrand_pullback
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ k l, DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) :
    coordinateFluxIntegrand (coordinatePullback A g) x = coordinateFluxIntegrand g (A x) := by
  let D : Fin n → Fin n → Fin n → ℝ :=
    fun q k l ↦ fderiv ℝ (fun z ↦ g z k l) (A x) (EuclideanSpace.single q 1)
  have h1 : ∑ j, (∑ i, ∑ k, ∑ l, ∑ q, D q k l * A (EuclideanSpace.single i 1) q *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) * (x j / ‖x‖) =
      ∑ l, (∑ k, D k k l) * (A x l / ‖x‖) := by
    rw [← A.sum_contract_orthog x D]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  have h2 : ∑ j, (∑ i, ∑ k, ∑ l, ∑ q, D q k l * A (EuclideanSpace.single j 1) q *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single i 1) l) * (x j / ‖x‖) =
      ∑ q, (∑ k, D q k k) * (A x q / ‖x‖) := by
    rw [← A.sum_contract_orthog x (fun r s t ↦ D t r s)]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [coordinateFluxIntegrand_def, coordinateFluxIntegrand_def, A.norm_map]
  simp_rw [A.fderiv_pullback hg, Finset.sum_sub_distrib, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) h1 h2

/-- **Orthogonal invariance of the normalized ADM flux.** Pulling back metric coefficients `g` by
a linear isometric equivalence `A` preserves the normalized ADM flux at every radius `r` on whose
sphere `g` is differentiable. -/
theorem normalizedCoordinateFlux_pullback
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {r : ℝ}
    (hg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ k l,
      DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) :
    normalizedCoordinateFlux (coordinatePullback A g) r = normalizedCoordinateFlux g r := by
  have hmp := A.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hpre : (A.toIsometryEquiv : _ → _) ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) r =
      sphere 0 r := by
    ext x; simp
  rw [normalizedCoordinateFlux_def, normalizedCoordinateFlux_def,
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      A.coordinateFluxIntegrand_pullback (hg x hx),
    ← hpre]
  congr 1
  simpa using hmp.setIntegral_preimage_emb A.toIsometryEquiv.toHomeomorph.measurableEmbedding
    (coordinateFluxIntegrand g) (sphere 0 r)

end LinearIsometryEquiv

/-! ### Translation invariance of the ADM mass -/

namespace TauCeti

variable {n : ℕ}

/-- **Translation invariance of the ADM flux difference.** If metric coefficients `g` are `C²` near
infinity and their linearized scalar curvature is integrable at infinity, then for any translation
`c` the normalized flux of `x ↦ g (x + c)` at radius `r` differs from the normalized flux of `g` at
radius `r + ‖c‖` by `o(1)` as `r → ∞`. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_sub
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hL : IntegrableAtFilter (linearizedScalarCurvature g) (cobounded _)) :
    Tendsto (fun r ↦ normalizedCoordinateFlux (fun x ↦ g (x + c)) r -
      normalizedCoordinateFlux g (r + ‖c‖)) atTop (𝓝 0) := by
  by_cases hn : n < 2
  · simp [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  obtain ⟨s, hs, hLs⟩ := hL
  obtain ⟨R₀, -, hR₀⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      (Filter.inter_mem hg hs)
  have hInt : IntegrableOn (fun x ↦ ‖linearizedScalarCurvature g x‖)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ :=
    (hLs.mono_set fun x hx ↦ (hR₀ hx).2).norm
  set K : ℝ := 2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1)
  have hK : 0 < K := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (not_lt.1 hn)
    exact mul_pos (mul_pos two_pos (by linarith)) (roundSphereVolume_pos (n - 1))
  have htail : Tendsto (fun r : ℝ ↦ (∫ x in (ball (0 : EuclideanSpace ℝ (Fin n)) (r - ‖c‖))ᶜ,
      ‖linearizedScalarCurvature g x‖
        ∂(volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ)) / K)
      atTop (𝓝 0) := by
    simpa [zero_div, sub_eq_add_neg] using
      ((tendsto_setIntegral_compl_ball
        (μ := volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ)
        hInt (0 : EuclideanSpace ℝ (Fin n))).comp
        (tendsto_atTop_add_const_right atTop (-‖c‖) tendsto_id)).div_const K
  refine squeeze_zero_norm' ?_ htail
  filter_upwards [eventually_gt_atTop (max R₀ 0 + ‖c‖)] with r hr
  have hr0 : 0 ≤ r := by linarith [le_max_right R₀ 0, norm_nonneg c]
  have hrc : R₀ < r - ‖c‖ := by linarith [le_max_left R₀ 0]
  have hcompl : (ball (0 : EuclideanSpace ℝ (Fin n)) (r - ‖c‖))ᶜ ⊆ (closedBall 0 R₀)ᶜ :=
    fun x hx ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith [show r - ‖c‖ ≤ ‖x‖ by simpa [mem_ball_zero_iff] using hx]
  have hshell : closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ‖c‖) \ ball c r ⊆
      (closedBall 0 R₀)ᶜ := fun x hx ↦
    hcompl (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
               linarith [norm_sub_le x c, show r ≤ ‖x - c‖ by simpa [dist_eq_norm] using hx.2])
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (r + ‖c‖) \ closedBall c r ⊆
      (ball 0 (r - ‖c‖))ᶜ := fun x hx ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    linarith [norm_sub_le x c, show r < ‖x - c‖ by simpa [dist_eq_norm] using hx.2]
  have hid := normalizedCoordinateFlux_sub_comp_add_eq_setIntegral_linearizedScalarCurvature
    (c := c) hr0 le_rfl fun x hx ↦ (hR₀ (hshell hx)).1
  rw [← neg_sub, norm_neg, hid, norm_div, Real.norm_of_nonneg hK.le,
    Measure.restrict_restrict measurableSet_ball.compl, inter_eq_left.2 hcompl]
  gcongr
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    (hInt.mono_set hcompl) (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub))

/-- **Translation invariance of the ADM mass.** If metric coefficients `g` are `C²` near infinity
and their linearized scalar curvature is integrable at infinity, then `g` and its translate
`x ↦ g (x + c)` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_iff
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n)} {m : ℝ}
    (hg : ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hL : IntegrableAtFilter (linearizedScalarCurvature g) (cobounded _)) :
    Tendsto (normalizedCoordinateFlux fun x ↦ g (x + c)) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux g) atTop (𝓝 m) := by
  have hdist : Tendsto (fun r ↦ dist (normalizedCoordinateFlux (fun x ↦ g (x + c)) r)
      (normalizedCoordinateFlux g (r + ‖c‖))) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using (tendsto_normalizedCoordinateFlux_comp_add_sub (c := c) hg hL).norm
  rw [tendsto_iff_of_dist hdist, ← Function.comp_def (normalizedCoordinateFlux g),
    ← tendsto_map'_iff, Filter.map_add_atTop_eq]

/-! ### Coordinate invariance of the ADM mass -/

/-- Factoring the coordinate pullback of `g₂` along `ψ` through the rigid motion `y ↦ A y + c` and
the perturbation `id + e₀` where `e₀ x = A.symm (ψ x - A x - c)`. -/
private lemma _root_.LinearIsometryEquiv.pullback_eq_pullback_id_add_of_rigid
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    {g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hψx : DifferentiableAt ℝ ψ x) :
    let e₀ := fun z ↦ A.symm.toContinuousLinearMap (ψ z - A z - c)
    coordinatePullback ψ g₂ x =
      coordinatePullback (fun z ↦ z + e₀ z) (coordinatePullback A (fun y ↦ g₂ (y + c))) x := by
  intro e₀
  have hψeq : (fun z ↦ z + c) ∘ (A : _ → _) ∘ (fun z ↦ z + e₀ z) = ψ := funext fun z ↦ by
    simp [e₀]
    abel
  have he₀d : DifferentiableAt ℝ (fun z ↦ z + e₀ z) x :=
    differentiableAt_id.fun_add (A.symm.toContinuousLinearMap.differentiableAt.comp x
      ((hψx.fun_sub A.toContinuousLinearMap.differentiableAt).fun_sub (differentiableAt_const c)))
  have hAd : DifferentiableAt ℝ (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x + e₀ x) := A.toContinuousLinearMap.differentiableAt
  have hcd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z + c) (A (x + e₀ x)) :=
    differentiableAt_id.fun_add (differentiableAt_const c)
  rw [← hψeq, coordinatePullback_comp g₂ (hAd.comp x he₀d) hcd,
    coordinatePullback_comp (coordinatePullback (fun z ↦ z + c) g₂) he₀d hAd]
  congr 2
  funext y
  exact coordinatePullback_add_right c g₂ y

/-- **Coordinate invariance of the ADM mass (forward direction).** Let `g₁` and `g₂` be metric
coefficients with `g₁ - δ = O₁(‖x‖ ^ (-t))`, `g₂ - δ = O₂(‖x‖ ^ (-t))`, `t > 0`, `2 t + 2 > n`,
`g₂` symmetric near infinity, and `linearizedScalarCurvature g₂` integrable at infinity. Let `ψ`
be a `C²` map near infinity with `‖x‖ = O(‖ψ x‖)` pulling `g₂` back to `g₁`. If the normalized
ADM flux of `g₂` converges to `m`, then so does that of `g₁`. -/
theorem tendsto_normalizedCoordinateFlux_of_pullback {t m : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t)
    (htn : (n : ℝ) < 2 * t + 2)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : g₁ =ᶠ[cobounded _] coordinatePullback ψ g₂)
    (hL₂ : IntegrableAtFilter (linearizedScalarCurvature g₂) (cobounded _))
    (hm : Tendsto (normalizedCoordinateFlux g₂) atTop (𝓝 m)) :
    Tendsto (normalizedCoordinateFlux g₁) atTop (𝓝 m) := by
  by_cases hn : n < 2
  · exact hm.congr fun r ↦ by simp [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  obtain ⟨A, hA⟩ := exists_isSymbolAtInfinity_sub_of_pullback
    (by rw [finrank_euclideanSpace_fin]; omega) ht (isSymbolAlong_toEuclideanCLM_sub_one hg₁)
    ((isSymbolAlong_toEuclideanCLM_sub_one hg₂).of_le one_le_two)
    (hg₂s.mono fun y hy ↦ (Matrix.isSelfAdjoint_toEuclideanCLM_iff (g₂ y)).2 (by
      ext i j; exact hy j i))
    hψ hψx (hpull.mono fun x hx u v ↦ Matrix.inner_toEuclideanCLM_eq_of_pullback
      (fun i j ↦ (congrFun (congrFun hx i) j).trans (coordinatePullback_apply _ _ x i j)) u v)
  obtain ⟨c, hc⟩ := hA (min (t / 2) ((2 * t + 2 - n) / 3)) (lt_min (by linarith) (by linarith))
  have hgc_sym (i j : Fin n) := (hg₂ i j).comp_add_right c
  have hgA_sym (i j : Fin n) : IsSymbolAtInfinity 2 (-t) fun x ↦
      coordinatePullback A (fun y ↦ g₂ (y + c)) x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    simpa only [coordinatePullback_linearIsometryEquiv] using
      A.isSymbolAtInfinity_sum_mul_apply_single_sub_one hgc_sym i j
  have hmc : Tendsto (normalizedCoordinateFlux fun y ↦ g₂ (y + c)) atTop (𝓝 m) :=
    (tendsto_normalizedCoordinateFlux_comp_add_iff
      (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg₂ i j).eventually_contDiffAt_of_sub)
      hL₂).2 hm
  have hmA : Tendsto (normalizedCoordinateFlux (coordinatePullback A fun y ↦ g₂ (y + c)))
      atTop (𝓝 m) := by
    obtain ⟨R₁, -, hR₁⟩ :=
      (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
        (A.isometry.antilipschitzWith.tendsto_cobounded.eventually
          (eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
            (hgc_sym k l).eventually_contDiffAt_of_sub.mono fun _ hx ↦
              hx.differentiableAt two_ne_zero))
    refine hmc.congr' ((eventually_gt_atTop R₁).mono fun r hr ↦
      (A.normalizedCoordinateFlux_pullback fun x hx ↦
        hR₁ (by simpa [mem_sphere_zero_iff_norm.1 hx] using hr)).symm)
  have hpert := tendsto_normalizedCoordinateFlux_pullback_id_add_sub ht
    (by linarith [min_le_left (t / 2) ((2 * t + 2 - n) / 3)])
    (by linarith [min_le_right (t / 2) ((2 * t + 2 - n) / 3)])
    (by linarith [min_le_right (t / 2) ((2 * t + 2 - n) / 3)]) hgA_sym
    (hc.continuousLinearMap_comp A.symm.toContinuousLinearMap)
  obtain ⟨R₂, -, hR₂⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      ((hpull.and hψ).mono fun x ⟨hpx, hψx'⟩ ↦
        hpx.trans (A.pullback_eq_pullback_id_add_of_rigid c (hψx'.differentiableAt two_ne_zero)))
  exact ((zero_add m ▸ (hpert.add hmA)).congr fun r ↦ sub_add_cancel _ _).congr'
    (normalizedCoordinateFlux_eventuallyEq_of_eqOn fun x hx ↦ hR₂ (by simpa using hx)).symm

/-- **Coordinate invariance of the ADM mass.** Under the hypotheses of
`TauCeti.tendsto_normalizedCoordinateFlux_of_pullback`, the pulled-back metric coefficients `g₁`
and `g₂` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_iff_of_pullback {t m : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t)
    (htn : (n : ℝ) < 2 * t + 2)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 1 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : g₁ =ᶠ[cobounded _] coordinatePullback ψ g₂)
    (hL₂ : IntegrableAtFilter (linearizedScalarCurvature g₂) (cobounded _)) :
    Tendsto (normalizedCoordinateFlux g₁) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux g₂) atTop (𝓝 m) := by
  obtain ⟨s, hs, hLs⟩ := hL₂
  obtain ⟨R, -, hR⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      (Filter.inter_mem
        (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg₂ i j).eventually_contDiffAt_of_sub)
        hs)
  obtain ⟨m₀, hm₀⟩ := exists_tendsto_normalizedCoordinateFlux_of_integrableOn (R := R)
    (fun i j x hx ↦ ((hR hx).1 i j).contDiffWithinAt) (hLs.mono_set fun x hx ↦ (hR hx).2)
  have hm₁ := tendsto_normalizedCoordinateFlux_of_pullback ht htn hg₁ hg₂ hg₂s hψ hψx hpull
    ⟨s, hs, hLs⟩ hm₀
  exact ⟨fun h ↦ tendsto_nhds_unique h hm₁ ▸ hm₀, fun h ↦ tendsto_nhds_unique h hm₀ ▸ hm₁⟩

/-! ### Chart independence on an asymptotically Euclidean end -/

namespace IsAsymptoticallyEuclideanEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
/-- Near infinity, the transition map `ψ = φ₂⁻¹ ∘ φ₁` lands in `(closedBall 0 R₂)ᶜ` and satisfies
`φ₂ (ψ x) = φ₁ x`. -/
private lemma eventually_transition_mem {t R₂ : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∀ᶠ x in cobounded _,
      (h₂.toPartialDiffeomorph.symm ∘ φ₁) x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ ((h₂.toPartialDiffeomorph.symm ∘ φ₁) x) = φ₁ x :=
  hsub.mono fun x hx ↦ by
    have hmem' : φ₁ x ∈ h₂.toPartialDiffeomorph.target := by simpa using hx
    exact ⟨by simpa using h₂.toPartialDiffeomorph.map_target hmem',
      by simpa using h₂.toPartialDiffeomorph.right_inv hmem'⟩

omit [FiniteDimensional ℝ E] in
/-- The transition map `ψ = φ₂⁻¹ ∘ φ₁` between two asymptotically Euclidean ends of order `t > 0`
with `φ₁ x ∈ φ₂ '' (closedBall 0 R₂)ᶜ` near infinity is `C²` near infinity and satisfies
`‖x‖ = O(‖ψ x‖)`. -/
private lemma transition_contDiffAt_and_isBigO {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    let ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
    (∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x) ∧ ((fun x ↦ x) =O[cobounded _] ψ) := by
  intro ψ
  have hmem : ∀ᶠ x in cobounded _, ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ (ψ x) = φ₁ x := eventually_transition_mem h₂ hsub
  have hψlim : Tendsto ψ (cobounded _) (cobounded _) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun b ↦ ?_)
    have hb := h₂.isBounded_image_inter_closedBall b
    filter_upwards [hmem, (h₁.tendsto_cobounded ht) (isBounded_def.1 hb)] with x ⟨hxR, hxφ⟩ hnot
    by_contra hlt; push Not at hlt
    exact hnot ⟨ψ x, ⟨hxR, mem_closedBall_zero_iff.2 hlt.le⟩, hxφ⟩
  have hψx : (fun x ↦ x) =O[cobounded _] ψ := by
    obtain ⟨p, -⟩ := h₁.nonempty_image
    have hd₁ := h₁.tendsto_dist_div_norm ht p
    have hd₂ := (h₂.tendsto_dist_div_norm ht p).comp hψlim
    have hrat : Tendsto (fun x ↦ ‖x‖ / ‖ψ x‖) (cobounded _) (𝓝 1) := by
      have hdiv := hd₂.div hd₁ one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hmem, hd₁.eventually (lt_mem_nhds one_pos),
        tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with x ⟨_, hxφ⟩ hd1pos hx0
      have hdp : dist p (φ₁ x) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hd1pos; exact lt_irrefl 0 hd1pos
      simp only [Pi.div_apply, Function.comp_apply, hxφ]
      field_simp [hdp, hx0.ne']
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hrat.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      (tendsto_norm_cobounded_atTop.comp hψlim).eventually_gt_atTop 0] with x hx2 hψ0
    exact (div_le_iff₀ hψ0).1 hx2.le
  have hψsmooth : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x := by
    filter_upwards [hsub, eventually_cobounded_le_norm (R₁ + 1)] with x hx hxR
    have hxR₁ : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
    have hφ₁ := h₁.contMDiffOn.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hxR₁)
    have hφ₂inv : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ h₂.toPartialDiffeomorph.symm
        (φ₁ x) :=
      h₂.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt
        (by rwa [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
              h₂.toPartialDiffeomorph_target, h₂.isOpen_image.mem_nhds_iff])
    exact (contMDiffAt_iff_contDiffAt.1 (hφ₂inv.comp x hφ₁)).of_le (by simp)
  exact ⟨hψsmooth, hψx⟩

omit [FiniteDimensional ℝ E] [IsRiemannianManifold I M] in
/-- The transition map `ψ = φ₂⁻¹ ∘ φ₁` pulls back the metric coefficients of `φ₂` to those of
`φ₁` near infinity. -/
private lemma transition_pullbackMetricCoeff {t R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ)
    (hψsmooth : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 (h₂.toPartialDiffeomorph.symm ∘ φ₁) x) :
    pullbackMetricCoeff I φ₁ =ᶠ[cobounded _]
      coordinatePullback (h₂.toPartialDiffeomorph.symm ∘ φ₁) (pullbackMetricCoeff I φ₂) := by
  set ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
  have hmem : ∀ᶠ x in cobounded _, ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ (ψ x) = φ₁ x := eventually_transition_mem h₂ hsub
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2 hmem, hψsmooth] with x hnhds hψ2
  have hcomp : φ₂ ∘ ψ =ᶠ[𝓝 x] φ₁ := hnhds.mono fun y hy ↦ hy.2
  have hxR₂ : ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ := hnhds.self_of_nhds.1
  have hmd (v : EuclideanSpace ℝ (Fin n)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (φ₂ ∘ ψ) x v =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₂ (ψ x) (fderiv ℝ ψ x v) := by
    rw [mfderiv_comp x (h₂.mdifferentiableAt hxR₂)
      (hψ2.differentiableAt two_ne_zero).mdifferentiableAt, mfderiv_eq_fderiv]
    -- `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))` is definitionally `EuclideanSpace ℝ (Fin n)`.
    exact ContinuousLinearMap.comp_apply _ _ v
  have hvec (p : Fin n) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (φ₂ ∘ ψ) x (EuclideanSpace.basisFun (Fin n) ℝ p) =
        ∑ k, (fderiv ℝ ψ x (EuclideanSpace.single p 1) k) •
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₂ (ψ x)
            (EuclideanSpace.basisFun (Fin n) ℝ k) := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (φ₂ (ψ x)) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₂ (ψ x)
    rw [hmd]
    simp_rw [EuclideanSpace.basisFun_apply]
    -- Identify `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ψ x)` with `EuclideanSpace ℝ (Fin n)`
    -- so `LinearMap.apply_eq_sum_smul_apply_single` applies to `L.toLinearMap`.
    change L.toLinearMap (fderiv ℝ ψ x (EuclideanSpace.single p 1)) =
      ∑ k, (fderiv ℝ ψ x (EuclideanSpace.single p 1) k) • L (EuclideanSpace.single k 1)
    rw [L.toLinearMap.apply_eq_sum_smul_apply_single]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.coe_coe]
  ext i j
  rw [← pullbackMetricCoeff_congr_of_eventuallyEq hcomp, pullbackMetricCoeff_apply,
    coordinatePullback_apply ψ (pullbackMetricCoeff I φ₂) x i j, hvec i, hvec j, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← pullbackMetricCoeff_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Coordinate rigidity between two parametrizations of an end** (Lee–Parker, Theorem 9.5).
Let `φ₁` and `φ₂` be two asymptotically Euclidean ends of order `t > 0` in dimension `n ≥ 2` such
that `φ₁ x` eventually lies in the image of `φ₂`. Then there is a linear isometry `A` such that
for every `σ ≥ 1 - t` (with `σ > 0` when `t = 1`), the transition map `φ₂⁻¹ ∘ φ₁` differs from a
Euclidean rigid motion `x ↦ A x + c` by a symbol of order `σ` and regularity `2` at infinity. -/
theorem exists_forall_isSymbolAtInfinity_sub_comp_symm {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M} (hn : 1 < n) (ht : 0 < t)
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ σ, 1 - t ≤ σ → (t = 1 → 0 < σ) → ∃ c : EuclideanSpace ℝ (Fin n),
        IsSymbolAtInfinity 2 σ fun x ↦ h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  obtain ⟨hψ, hψx⟩ := transition_contDiffAt_and_isBigO h₁ h₂ ht hsub
  have hpull := transition_pullbackMetricCoeff h₂ hsub hψ
  have hE : 1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [finrank_euclideanSpace_fin]; exact hn
  exact exists_forall_isSymbolAtInfinity_sub_of_pullback hE ht
    ((isSymbolAlong_toEuclideanCLM_sub_one
      h₁.isSymbolAtInfinity_pullbackMetricCoeff_sub_one).of_le one_le_two)
    ((isSymbolAlong_toEuclideanCLM_sub_one
      h₂.isSymbolAtInfinity_pullbackMetricCoeff_sub_one).of_le one_le_two)
    (Eventually.of_forall fun y ↦ (Matrix.isSelfAdjoint_toEuclideanCLM_iff _).2 (by
      ext i j
      simp [Matrix.conjTranspose_apply, pullbackMetricCoeff_apply, real_inner_comm]))
    hψ hψx (hpull.mono fun x hx u v ↦ Matrix.inner_toEuclideanCLM_eq_of_pullback
      (fun i j ↦ (congrFun (congrFun hx i) j).trans (coordinatePullback_apply _ _ x i j)) u v)

/-- **Chart independence of the ADM mass** (Bartnik; Lee–Parker, Theorem 9.6). Let `φ₁` and `φ₂`
be asymptotically Euclidean ends of orders `t₁, t₂ > (n - 2) / 2` (with `t₁, t₂ > 0`) on a smooth
Riemannian manifold `M`, such that `φ₁ x` eventually lies in the image of `φ₂` and the scalar
curvature of `M` is integrable on the image of `φ₂`. Then `φ₁` and `φ₂` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_iff_of_eventually_mem_image [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {t₁ t₂ R₁ R₂ m : ℝ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t₁ R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t₂ R₂ φ₂)
    (ht₁ : 0 < t₁) (ht₁n : (n : ℝ) < 2 * t₁ + 2)
    (ht₂ : 0 < t₂) (ht₂n : (n : ℝ) < 2 * t₂ + 2)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ₂ '' (closedBall 0 R₂)ᶜ) (riemannianVolume I M)) :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ₁)) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ₂)) atTop (𝓝 m) := by
  set t : ℝ := min t₁ t₂
  have ht : 0 < t := lt_min ht₁ ht₂
  have htn : (n : ℝ) < 2 * t + 2 := by
    rcases le_total t₁ t₂ with h | h
    · simpa [t, min_eq_left h] using ht₁n
    · simpa [t, min_eq_right h] using ht₂n
  have h₁' := h₁.mono_order (min_le_left t₁ t₂)
  have h₂' := h₂.mono_order (min_le_right t₁ t₂)
  obtain ⟨hψ, hψx⟩ := transition_contDiffAt_and_isBigO h₁' h₂' ht hsub
  have hpull := transition_pullbackMetricCoeff h₂' hsub hψ
  have hL₂ : IntegrableAtFilter (linearizedScalarCurvature (pullbackMetricCoeff I φ₂))
      (cobounded _) := by
    have hS₂ := h₂'.integrableAtFilter_coordinateScalarCurvature ht hint
    have hrem := integrableAtFilter_coordinateScalarCurvature_sub_linearizedScalarCurvature ht htn
      h₂'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    exact (hS₂.sub hrem).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  exact tendsto_normalizedCoordinateFlux_iff_of_pullback ht htn
    (fun i j ↦ (h₁'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j).of_le one_le_two)
    h₂'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    (Eventually.of_forall fun y i j ↦ by
      rw [pullbackMetricCoeff_apply, pullbackMetricCoeff_apply, real_inner_comm])
    hψ hψx hpull hL₂

end IsAsymptoticallyEuclideanEnd

end TauCeti
