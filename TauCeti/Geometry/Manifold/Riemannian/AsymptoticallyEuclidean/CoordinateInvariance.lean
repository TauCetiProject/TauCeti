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
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Divergence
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

1. **Orthogonal invariance** (`TauCeti.normalizedCoordinateFlux_pullback_linearIsometryEquiv`):
   pulling back the metric coefficients by a linear isometry `A` rotates `coordinateFluxIntegrand`
   by `A` and leaves `normalizedCoordinateFlux` unchanged at every radius.
2. **Translation invariance** (`TauCeti.tendsto_normalizedCoordinateFlux_comp_add_iff`): when the
   linearized scalar curvature is integrable at infinity, the non-concentric divergence identity
   `TauCeti.normalizedCoordinateFlux_sub_comp_add_eq_setIntegral_linearizedScalarCurvature` bounds
   the difference between the translated flux at radius `r` and the original flux at radius
   `r + ‖c‖` by the tail integral of the linearized scalar curvature, which vanishes as `r → ∞`.
3. **Asymptotic perturbations of the identity**
   (`TauCeti.tendsto_normalizedCoordinateFlux_pullback_id_add_sub` from `Perturbation.lean`).

Passing to a smooth Riemannian manifold `M` with its Riemannian distance (`IsRiemannianManifold`),
if two asymptotically Euclidean ends `φ₁` and `φ₂` satisfy `φ₁ x ∈ φ₂ '' (closedBall 0 R₂)ᶜ`
for large `‖x‖`, then the transition map `ψ = φ₂⁻¹ ∘ φ₁` satisfies `‖ψ x‖ / ‖x‖ → 1` by
`TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_dist_div_norm`, yielding both the manifold form of
Lee–Parker Theorem 9.5
(`TauCeti.IsAsymptoticallyEuclideanEnd.exists_isSymbolAtInfinity_sub_comp_symm`) and coordinate
invariance of the ADM mass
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

namespace TauCeti

variable {n : ℕ}

/-! ### Orthogonal invariance of the ADM flux -/

/-- Row orthogonality of the matrix of a linear isometric equivalence on `EuclideanSpace`. -/
private lemma sum_linearIsometryEquiv_single_mul
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (k q : Fin n) :
    ∑ i, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single i 1) q =
      if k = q then 1 else 0 := by
  have hcoeff (m i : Fin n) :
      A (EuclideanSpace.single i 1) m = A.symm (EuclideanSpace.single m 1) i := by
    have h1 : ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single m 1⟫_ℝ =
        A (EuclideanSpace.single i 1) m := by simp [EuclideanSpace.inner_single_right]
    have h2 : ⟪EuclideanSpace.single i 1, A.symm (EuclideanSpace.single m 1)⟫_ℝ =
        A.symm (EuclideanSpace.single m 1) i := by simp [EuclideanSpace.inner_single_left]
    rw [← h1, ← h2, ← A.symm.inner_map_map, A.symm_apply_apply]
  simp_rw [hcoeff]
  have h3 : ∑ i, A.symm (EuclideanSpace.single k 1) i * A.symm (EuclideanSpace.single q 1) i =
      ⟪A.symm (EuclideanSpace.single q 1), A.symm (EuclideanSpace.single k 1)⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_eq_re_inner]; simp
  rw [h3, A.symm.inner_map_map, EuclideanSpace.inner_single_right]
  by_cases hkq : k = q
  · subst hkq; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hkq]

/-- Matrix-vector evaluation of a linear isometric equivalence on `EuclideanSpace`. -/
private lemma sum_linearIsometryEquiv_single_mul_apply
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    ∑ j, A (EuclideanSpace.single j 1) l * x j = (A x) l := by
  have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x).symm
  conv_rhs => rw [hx, _root_.map_sum]
  simp [mul_comm]

/-- Partial derivative of orthogonally pulled-back metric coefficients. -/
private lemma fderiv_pullback_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ k l, DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) (i j p : Fin n) :
    fderiv ℝ (fun y ↦ ∑ k, ∑ l, g (A y) k l * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l) x (EuclideanSpace.single p 1) =
      ∑ k, ∑ l, ∑ q, fderiv ℝ (fun z ↦ g z k l) (A x) (EuclideanSpace.single q 1) *
        A (EuclideanSpace.single p 1) q * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l := by
  have hterm (k l : Fin n) : DifferentiableAt ℝ (fun y ↦ g (A y) k l *
      A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) x :=
    (((hg k l).comp x A.toContinuousLinearMap.differentiableAt).mul_const _).mul_const _
  have hAe : A (EuclideanSpace.single p 1) =
      ∑ q, A (EuclideanSpace.single p 1) q • EuclideanSpace.single q (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
      (A (EuclideanSpace.single p 1))).symm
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
  conv_lhs => rw [hf1, hAe, _root_.map_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by simp only [map_smul, smul_eq_mul]; ring

/-- Reindexing identity for a 5-fold contraction over `Fin n`. -/
private lemma sum_five_contraction (f : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ j, ∑ i, ∑ k, ∑ l, ∑ q, f i j k l q = ∑ k, ∑ l, ∑ q, ∑ i, ∑ j, f i j k l q := by
  have hswap3 (F : Fin n → Fin n → Fin n → ℝ) :
      ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ q, f i j k l q
      = ∑ i, ∑ k, ∑ l, ∑ j, ∑ q, f i j k l q :=
        Finset.sum_congr rfl fun i _ ↦ hswap3 fun j k l ↦ ∑ q, f i j k l q
    _ = ∑ i, ∑ k, ∑ l, ∑ q, ∑ j, f i j k l q :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ q, ∑ j, f i j k l q := hswap3 fun i k l ↦ ∑ q, ∑ j, f i j k l q
    _ = ∑ k, ∑ l, ∑ q, ∑ i, ∑ j, f i j k l q :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm

/-- **Orthogonal invariance of the flux density.** Pulling back metric coefficients `g` by a
linear isometric equivalence `A` evaluates `coordinateFluxIntegrand` at `A x`. -/
theorem coordinateFluxIntegrand_pullback_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ k l, DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) :
    coordinateFluxIntegrand (fun y i j ↦
      ∑ k, ∑ l, g (A y) k l * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l) x = coordinateFluxIntegrand g (A x) := by
  let a : Fin n → Fin n → ℝ := fun k i ↦ A (EuclideanSpace.single i 1) k
  let D : Fin n → Fin n → Fin n → ℝ :=
    fun q k l ↦ fderiv ℝ (fun z ↦ g z k l) (A x) (EuclideanSpace.single q 1)
  have h1 : ∑ j, (∑ i, ∑ k, ∑ l, ∑ q, D q k l * a q i * a k i * a l j) * (x j / ‖x‖) =
      ∑ l, (∑ k, D k k l) * ((A x) l / ‖x‖) := by
    simp_rw [Finset.sum_mul]
    rw [sum_five_contraction (fun i j k l q ↦ D q k l * a q i * a k i * a l j * (x j / ‖x‖))]
    have hstep (k l q : Fin n) :
        ∑ i, ∑ j, D q k l * a q i * a k i * a l j * (x j / ‖x‖) =
          if q = k then D q k l * ((A x) l / ‖x‖) else 0 := by
      have hfac : ∀ i j, D q k l * a q i * a k i * a l j * (x j / ‖x‖) =
          D q k l * (a q i * a k i) * (a l j * x j / ‖x‖) := fun i j ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
      dsimp only [a]
      rw [sum_linearIsometryEquiv_single_mul, sum_linearIsometryEquiv_single_mul_apply]
      split_ifs <;> ring
    simp_rw [hstep, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  have h2 : ∑ j, (∑ i, ∑ k, ∑ l, ∑ q, D q k l * a q j * a k i * a l i) * (x j / ‖x‖) =
      ∑ q, (∑ k, D q k k) * ((A x) q / ‖x‖) := by
    simp_rw [Finset.sum_mul]
    rw [sum_five_contraction (fun i j k l q ↦ D q k l * a q j * a k i * a l i * (x j / ‖x‖))]
    have hstep (k l q : Fin n) :
        ∑ i, ∑ j, D q k l * a q j * a k i * a l i * (x j / ‖x‖) =
          if k = l then D q k l * ((A x) q / ‖x‖) else 0 := by
      have hfac : ∀ i j, D q k l * a q j * a k i * a l i * (x j / ‖x‖) =
          D q k l * (a k i * a l i) * (a q j * x j / ‖x‖) := fun i j ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
      dsimp only [a]
      rw [sum_linearIsometryEquiv_single_mul, sum_linearIsometryEquiv_single_mul_apply]
      split_ifs <;> ring
    simp_rw [hstep]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp
  rw [coordinateFluxIntegrand_def, coordinateFluxIntegrand_def, A.norm_map]
  simp_rw [fderiv_pullback_linearIsometryEquiv A hg, Finset.sum_sub_distrib, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) h1 h2

/-- **Orthogonal invariance of the normalized ADM flux.** Pulling back metric coefficients `g` by
a linear isometric equivalence `A` preserves the normalized ADM flux at every radius `r` on whose
sphere `g` is differentiable. -/
theorem normalizedCoordinateFlux_pullback_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {r : ℝ}
    (hg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ∀ k l,
      DifferentiableAt ℝ (fun y ↦ g y k l) (A x)) :
    normalizedCoordinateFlux (fun y i j ↦
      ∑ k, ∑ l, g (A y) k l * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l) r = normalizedCoordinateFlux g r := by
  have hmp := A.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hpre : (A.toIsometryEquiv : _ → _) ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) r =
      sphere 0 r := by
    ext x; simp
  rw [normalizedCoordinateFlux_def, normalizedCoordinateFlux_def,
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      coordinateFluxIntegrand_pullback_linearIsometryEquiv A (hg x hx),
    ← hpre]
  congr 1
  simpa using hmp.setIntegral_preimage_emb A.toIsometryEquiv.toHomeomorph.measurableEmbedding
    (coordinateFluxIntegrand g) (sphere 0 r)

/-! ### Translation invariance of the ADM mass -/

/-- The integral of an integrable function on the exterior `(closedBall 0 s)ᶜ` tends to `0` as
`s → ∞`. -/
private lemma tendsto_setIntegral_compl_closedBall_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {R₀ : ℝ}
    (hf : IntegrableOn f (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ) :
    Tendsto (fun s : ℝ ↦ ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) s)ᶜ, f x)
      atTop (𝓝 0) := by
  have hU : (⋃ s : ℝ, closedBall (0 : EuclideanSpace ℝ (Fin n)) s \ closedBall 0 R₀) =
      (closedBall 0 R₀)ᶜ := by
    ext x
    simp only [mem_iUnion, Set.mem_sdiff, mem_closedBall_zero_iff, mem_compl_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨‖x‖, le_rfl, h⟩⟩
  have hlim := tendsto_setIntegral_of_monotone
    (fun s ↦ measurableSet_closedBall.diff measurableSet_closedBall)
    (fun _ _ h ↦ sdiff_subset_sdiff_left (closedBall_subset_closedBall h)) (hU ▸ hf)
  rw [hU] at hlim
  have hsub := (tendsto_const_nhds (x :=
    ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ, f x)).sub hlim
  rw [sub_self] at hsub
  refine hsub.congr' ((eventually_gt_atTop R₀).mono fun s hs ↦ ?_)
  have hcb : (closedBall (0 : EuclideanSpace ℝ (Fin n)) s)ᶜ ⊆ (closedBall 0 R₀)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hs.le)
  have hunion : (closedBall (0 : EuclideanSpace ℝ (Fin n)) s \ closedBall 0 R₀) ∪
      (closedBall 0 s)ᶜ = (closedBall 0 R₀)ᶜ := by
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_compl_iff, mem_closedBall_zero_iff]
    by_cases hx : ‖x‖ ≤ s <;> [simp [hx]; (simp [hx]; linarith)]
  have hsplit := setIntegral_union (disjoint_compl_right.mono_left sdiff_subset)
    measurableSet_closedBall.compl (hf.mono_set fun _ hx ↦ hx.2) (hf.mono_set hcb)
  rw [hunion] at hsplit
  dsimp only; linarith

/-- **Translation invariance of the ADM flux difference.** If metric coefficients `g` are `C²` near
infinity and their linearized scalar curvature is integrable at infinity, then for any translation
`c` the normalized flux of `x ↦ g (x + c)` at radius `r` differs from the normalized flux of `g` at
radius `r + ‖c‖` by `o(1)` as `r → ∞`. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_sub
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} (c : EuclideanSpace ℝ (Fin n))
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
    have := roundSphereVolume_pos (n - 1)
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have htail : Tendsto (fun r : ℝ ↦ (∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin n))
      (r - ‖c‖))ᶜ, ‖linearizedScalarCurvature g x‖) / K) atTop (𝓝 0) := by
    simpa [zero_div, sub_eq_add_neg] using ((tendsto_setIntegral_compl_closedBall_zero hInt).comp
      (tendsto_atTop_add_const_right atTop (-‖c‖) tendsto_id)).div_const K
  refine squeeze_zero_norm' ?_ htail
  filter_upwards [eventually_gt_atTop (max R₀ 0 + ‖c‖)] with r hr
  have hr0 : 0 ≤ r := by linarith [le_max_right R₀ 0, norm_nonneg c]
  have hrc : R₀ < r - ‖c‖ := by linarith [le_max_left R₀ 0]
  have hshell : closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + ‖c‖) \ ball c r ⊆
      (closedBall 0 R₀)ᶜ := fun x hx ↦ by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hxc : r ≤ ‖x - c‖ := not_lt.1 fun hlt ↦ hx.2 (by simpa [dist_eq_norm] using hlt)
    linarith [norm_sub_le x c]
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (r + ‖c‖) \ closedBall c r ⊆
      (closedBall 0 (r - ‖c‖))ᶜ := fun x hx ↦ by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hxc : r < ‖x - c‖ := not_le.1 fun hle ↦ hx.2 (by simpa [dist_eq_norm] using hle)
    linarith [norm_sub_le x c]
  have hid := normalizedCoordinateFlux_sub_comp_add_eq_setIntegral_linearizedScalarCurvature c hr0
    le_rfl fun x hx ↦ (hR₀ (hshell hx)).1
  rw [← neg_sub, norm_neg, hid, norm_div, Real.norm_of_nonneg hK.le]
  gcongr
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    (hInt.mono_set (compl_subset_compl.2 (closedBall_subset_closedBall hrc.le)))
    (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub))

/-- **Translation invariance of the ADM mass.** If metric coefficients `g` are `C²` near infinity
and their linearized scalar curvature is integrable at infinity, then `g` and its translate
`x ↦ g (x + c)` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_iff
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} (c : EuclideanSpace ℝ (Fin n)) {m : ℝ}
    (hg : ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hL : IntegrableAtFilter (linearizedScalarCurvature g) (cobounded _)) :
    Tendsto (normalizedCoordinateFlux fun x ↦ g (x + c)) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux g) atTop (𝓝 m) := by
  have hfw : ∀ {g' : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
      (c' : EuclideanSpace ℝ (Fin n)),
      (∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g' y i j) x) →
      IntegrableAtFilter (linearizedScalarCurvature g') (cobounded _) →
      Tendsto (normalizedCoordinateFlux g') atTop (𝓝 m) →
      Tendsto (normalizedCoordinateFlux fun x ↦ g' (x + c')) atTop (𝓝 m) := by
    intro g' c' hg' hL' hm
    have h1 := (tendsto_normalizedCoordinateFlux_comp_add_sub c' hg' hL').add
      (hm.comp (tendsto_atTop_add_const_right atTop ‖c'‖ tendsto_id))
    simpa using h1
  refine ⟨fun h ↦ ?_, hfw c hg hL⟩
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ x + c) (cobounded _) (cobounded _) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    refine tendsto_atTop_mono (fun x ↦ ?_)
      (tendsto_atTop_add_const_right (cobounded _) (-‖c‖) tendsto_norm_cobounded_atTop)
    simpa [sub_neg_eq_add, norm_neg, sub_eq_add_neg] using norm_sub_norm_le x (-c)
  have hgc : ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g (y + c) i j) x :=
    (hlim.eventually hg).mono fun x hx i j ↦ (hx i j).comp x (contDiffAt_id.add contDiffAt_const)
  have hLc : IntegrableAtFilter (linearizedScalarCurvature fun x ↦ g (x + c)) (cobounded _) := by
    obtain ⟨s, hs, hLs⟩ := hL
    refine ⟨(· + c) ⁻¹' s, hlim hs, ?_⟩
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) c
    have heq : linearizedScalarCurvature (fun y ↦ g (y + c)) =
        fun x ↦ linearizedScalarCurvature g (x + c) := funext fun x ↦ by
      have hd (i j k : Fin n) :
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g (z + c) i j) y (EuclideanSpace.single k 1)) x =
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ g z i j) y (EuclideanSpace.single k 1))
              (x + c) := by
        have hinner : (fun y ↦ fderiv ℝ (fun z ↦ g (z + c) i j) y (EuclideanSpace.single k 1)) =
            fun y ↦ fderiv ℝ (fun z ↦ g z i j) (y + c) (EuclideanSpace.single k 1) :=
          funext fun y ↦ by rw [fderiv_comp_add_right (f := fun z ↦ g z i j) c]
        rw [hinner]
        exact fderiv_comp_add_right
          (f := fun y ↦ fderiv ℝ (fun z ↦ g z i j) y (EuclideanSpace.single k 1)) c
      simp only [linearizedScalarCurvature_def, hd]
    rw [heq]
    exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight c)).2 hLs
  simpa using hfw (-c) hgc hLc h

/-! ### Coordinate invariance of the ADM mass -/

section Matrix

open scoped Matrix.Norms.Operator

/-- Turning matrix coefficients `g - 1 = O₂(‖x‖ ^ (-t))` into a field of operators
`G x = Matrix.toEuclideanCLM (g x)` gives `G - 1 = O₁(‖x‖ ^ (-t))`. -/
private lemma isSymbolAtInfinity_toEuclideanCLM_sub_one {t : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    IsSymbolAtInfinity 1 (-t) fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) - 1 := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toLinearMap.toContinuousLinearMap
  have hmat : IsSymbolAtInfinity 2 (-t) fun x ↦ g x - (1 : Matrix (Fin n) (Fin n) ℝ) :=
    isSymbolAlong_matrix_iff.2 hg
  refine IsSymbolAtInfinity.congr
    ((hmat.of_le (by norm_num : (1 : ℕ∞) ≤ 2)).continuousLinearMap_comp L)
    (Eventually.of_forall fun x ↦ ?_)
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (g x - 1) = Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) - 1
  rw [map_sub, map_one]

/-- Pulling back `g - δ = O₂(‖x‖ ^ (-t))` by a linear isometry `A` preserves `O₂(‖x‖ ^ (-t))`. -/
private lemma isSymbolAtInfinity_pullback_linearIsometryEquiv_sub_one {t : ℝ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (i j : Fin n) :
    IsSymbolAtInfinity 2 (-t) fun x ↦
      (∑ k, ∑ l, g (A x) k l * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l) - (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have hcol : ∑ k, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) k =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    have h1 : ∑ k, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) k =
        ⟪A (EuclideanSpace.single j 1), A (EuclideanSpace.single i 1)⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_eq_re_inner]; simp
    rw [h1, A.inner_map_map, EuclideanSpace.inner_single_right, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij]
  have hsum : IsSymbolAtInfinity 2 (-t) fun x ↦
      ∑ k, ∑ l, (g (A x) k l - (1 : Matrix (Fin n) (Fin n) ℝ) k l) *
        A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l :=
    IsSymbolAlong.sum fun k _ ↦ IsSymbolAlong.sum fun l _ ↦ by
      have hterm := ((hg k l).comp_linearIsometryEquiv A).continuousLinearMap_comp
        ((A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l) •
          ContinuousLinearMap.id ℝ ℝ)
      exact IsSymbolAtInfinity.congr hterm
        (Eventually.of_forall fun x ↦ by simp [mul_assoc, mul_comm, mul_left_comm])
  refine IsSymbolAtInfinity.congr hsum (Eventually.of_forall fun x ↦ ?_)
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hcol]

end Matrix

/-- Symmetry of matrix entries implies self-adjointness of `Matrix.toEuclideanCLM`. -/
private lemma isSelfAdjoint_toEuclideanCLM {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, M i j = M j i) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
  ext i j
  exact hM j i

/-- Reindexing identity for a 4-fold sum over `Fin n`. -/
private lemma sum_four_swap (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ b, F a b c d := fun a ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Algebraic helper: if `M₁ i j = ∑ k, ∑ l, M₂ k l * L (eᵢ) k * L (eⱼ) l`, then
`⟪M₁ u, v⟫ = ⟪M₂ (L u), L v⟫` for all vectors `u, v`. -/
private lemma inner_toEuclideanCLM_eq_of_pullback
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : ∀ i j, M₁ i j =
      ∑ k, ∑ l, M₂ k l * L (EuclideanSpace.single i 1) k * L (EuclideanSpace.single j 1) l)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ u, v⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ (L u), L v⟫_ℝ := by
  have hL (w : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
      (L w) k = ∑ i, w i * L (EuclideanSpace.single i 1) k := by
    have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w).symm
    conv_lhs => rw [hw, _root_.map_sum]
    simp
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct]
  have hLHS : ∑ i, v i * ∑ j, M₁ i j * u j =
      ∑ i, ∑ j, ∑ k, ∑ l, M₂ k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l * u j * v i := by
    simp only [h, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hRHS : ∑ k, (L v) k * ∑ l, M₂ k l * (L u) l =
      ∑ k, ∑ l, ∑ i, ∑ j, M₂ k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l * u j * v i := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hL v k]
    simp_rw [hL u, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hLHS, hRHS, sum_four_swap]

/-- Composition of matrix pullbacks along `A ∘ L`: pulling back `M` by `A` and then by `L` equals
pulling back `M` by `A ∘ L`. -/
private lemma pullback_matrix_comp
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (M : Fin n → Fin n → ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    ∑ k, ∑ l, M k l * (A v) k * (A w) l =
      ∑ p, ∑ q, (∑ k, ∑ l, M k l * A (EuclideanSpace.single p 1) k *
        A (EuclideanSpace.single q 1) l) * v p * w q := by
  have hA (u : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
      (A u) k = ∑ p, u p * A (EuclideanSpace.single p 1) k := by
    simpa [mul_comm] using (sum_linearIsometryEquiv_single_mul_apply A u k).symm
  have h1 : ∀ k l, M k l * (A v) k * (A w) l =
      ∑ p, ∑ q, M k l * A (EuclideanSpace.single p 1) k *
        A (EuclideanSpace.single q 1) l * v p * w q := fun k l ↦ by
    rw [hA v k, hA w l]; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [h1, Finset.sum_mul]
  exact sum_four_swap _

/-- Factoring the coordinate pullback of `g₂` along `ψ` through the rigid motion `y ↦ A y + c` and
the perturbation `id + e₀` where `e₀ x = A.symm (ψ x - A x - c)`. -/
private lemma pullback_eq_pullback_id_add_of_rigid
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hψx : DifferentiableAt ℝ ψ x)
    (hpx : ∀ i j, g₁ x i j = ∑ k, ∑ l, g₂ (ψ x) k l *
      fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
      fderiv ℝ ψ x (EuclideanSpace.single j 1) l) :
    let e₀ := fun z ↦ A.symm.toContinuousLinearMap (ψ z - A z - c)
    g₁ x = fun i j ↦ ∑ k, ∑ l,
      (∑ k₁, ∑ l₁, g₂ (A (x + e₀ x) + c) k₁ l₁ * A (EuclideanSpace.single k 1) k₁ *
        A (EuclideanSpace.single l 1) l₁) *
      fderiv ℝ (fun z ↦ z + e₀ z) x (EuclideanSpace.single i 1) k *
      fderiv ℝ (fun z ↦ z + e₀ z) x (EuclideanSpace.single j 1) l := by
  intro e₀
  have hψeq : (fun z ↦ A (z + e₀ z) + c) = ψ := funext fun z ↦ by
    change A (z + A.symm (ψ z - A z - c)) + c = ψ z
    rw [map_add, A.apply_symm_apply]; abel
  have hDψ (v : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ ψ x v = A (fderiv ℝ (fun z ↦ z + e₀ z) x v) := by
    have he₀d : DifferentiableAt ℝ (fun z ↦ z + e₀ z) x :=
      differentiableAt_id.fun_add (A.symm.toContinuousLinearMap.differentiableAt.comp x
        ((hψx.fun_sub A.toContinuousLinearMap.differentiableAt).fun_sub (differentiableAt_const c)))
    have h1 : HasFDerivAt (fun z ↦ A (z + e₀ z) + c)
        (A.toContinuousLinearMap.comp (fderiv ℝ (fun z ↦ z + e₀ z) x)) x :=
      (A.toContinuousLinearMap.hasFDerivAt.comp x he₀d.hasFDerivAt).add_const c
    rw [← hψeq, h1.fderiv]; rfl
  ext i j
  rw [hpx i j, congrFun hψeq x]
  simp only [hDψ]
  exact pullback_matrix_comp A (g₂ (ψ x)) _ _

/-- **Coordinate invariance of the ADM mass (forward direction).** Let `g₁` and `g₂` be metric
coefficients with `g₁ - δ, g₂ - δ = O₂(‖x‖ ^ (-t))`, `t > 0`, `2 t + 2 > n`, `g₂` symmetric near
infinity, and `linearizedScalarCurvature g₂` integrable at infinity. Let `ψ` be a `C²` map near
infinity with `‖x‖ = O(‖ψ x‖)` pulling `g₂` back to `g₁`. If the normalized ADM flux of `g₂`
converges to `m`, then so does that of `g₁`. -/
theorem tendsto_normalizedCoordinateFlux_of_pullback {t m : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t)
    (htn : (n : ℝ) < 2 * t + 2)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : ∀ᶠ x in cobounded _, ∀ i j, g₁ x i j =
      ∑ k, ∑ l, g₂ (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l)
    (hL₂ : IntegrableAtFilter (linearizedScalarCurvature g₂) (cobounded _))
    (hm : Tendsto (normalizedCoordinateFlux g₂) atTop (𝓝 m)) :
    Tendsto (normalizedCoordinateFlux g₁) atTop (𝓝 m) := by
  by_cases hn : n < 2
  · exact hm.congr fun r ↦ by
      rw [normalizedCoordinateFlux_eq_zero_of_lt_two _ hn,
        normalizedCoordinateFlux_eq_zero_of_lt_two _ hn]
  have hE : 1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨A, hA⟩ := exists_isSymbolAtInfinity_sub_of_pullback hE ht
    (isSymbolAtInfinity_toEuclideanCLM_sub_one hg₁) (isSymbolAtInfinity_toEuclideanCLM_sub_one hg₂)
    (hg₂s.mono fun y hy ↦ isSelfAdjoint_toEuclideanCLM hy) hψ hψx
    (hpull.mono fun x hx u v ↦ inner_toEuclideanCLM_eq_of_pullback hx u v)
  set ε : ℝ := min (t / 2) ((2 * t + 2 - n) / 3)
  obtain ⟨c, hc⟩ := hA ε (lt_min (by linarith) (by linarith))
  let g_A : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun y i j ↦
    ∑ k, ∑ l, g₂ (A y + c) k l * A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) l
  have hgc_sym (i j : Fin n) := (hg₂ i j).comp_add_right c
  have hgA_sym (i j : Fin n) :=
    isSymbolAtInfinity_pullback_linearIsometryEquiv_sub_one A hgc_sym i j
  have hmc : Tendsto (normalizedCoordinateFlux fun y ↦ g₂ (y + c)) atTop (𝓝 m) :=
    (tendsto_normalizedCoordinateFlux_comp_add_iff c
      (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg₂ i j).eventually_contDiffAt_of_sub)
      hL₂).2 hm
  have hmA : Tendsto (normalizedCoordinateFlux g_A) atTop (𝓝 m) := by
    have hlimA : Tendsto A (cobounded _) (cobounded _) :=
      tendsto_norm_atTop_iff_cobounded.1 (by simpa [A.norm_map] using tendsto_norm_cobounded_atTop)
    obtain ⟨R₁, -, hR₁⟩ :=
      (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
        (hlimA.eventually (eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
          (hgc_sym k l).eventually_contDiffAt_of_sub.mono fun _ hx ↦
            hx.differentiableAt two_ne_zero))
    refine hmc.congr' ((eventually_gt_atTop R₁).mono fun r hr ↦ ?_)
    exact (normalizedCoordinateFlux_pullback_linearIsometryEquiv A fun x hx ↦
      hR₁ (by rw [mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hx, not_le]
              exact hr)).symm
  have hpert := tendsto_normalizedCoordinateFlux_pullback_id_add_sub ht
    (by linarith [min_le_left (t / 2) ((2 * t + 2 - n) / 3)])
    (by linarith [min_le_right (t / 2) ((2 * t + 2 - n) / 3)])
    (by linarith [min_le_right (t / 2) ((2 * t + 2 - n) / 3)]) hgA_sym
    (hc.continuousLinearMap_comp A.symm.toContinuousLinearMap)
  have hgp_eq := (hpull.and hψ).mono fun x ⟨hpx, hψx'⟩ ↦
    pullback_eq_pullback_id_add_of_rigid A c (hψx'.differentiableAt two_ne_zero) hpx
  obtain ⟨R₂, -, hR₂⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1 hgp_eq
  have hsum := (hpert.add hmA).congr fun r ↦ sub_add_cancel _ _
  rw [zero_add] at hsum
  exact hsum.congr'
    (normalizedCoordinateFlux_eventuallyEq_of_eqOn fun x hx ↦ hR₂ (by simpa using hx)).symm

/-- **Coordinate invariance of the ADM mass.** Under the hypotheses of
`TauCeti.tendsto_normalizedCoordinateFlux_of_pullback`, the pulled-back metric coefficients `g₁`
and `g₂` have the same ADM mass. -/
theorem tendsto_normalizedCoordinateFlux_iff_of_pullback {t m : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (ht : 0 < t)
    (htn : (n : ℝ) < 2 * t + 2)
    (hg₁ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂ : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g₂ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hg₂s : ∀ᶠ y in cobounded _, ∀ i j, g₂ y i j = g₂ y j i)
    (hψ : ∀ᶠ x in cobounded _, ContDiffAt ℝ 2 ψ x)
    (hψx : (fun x ↦ x) =O[cobounded _] ψ)
    (hpull : ∀ᶠ x in cobounded _, ∀ i j, g₁ x i j =
      ∑ k, ∑ l, g₂ (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l)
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
      φ₂ (ψ x) = φ₁ x := hsub.mono fun x hx ↦ by
    have hmem' : φ₁ x ∈ h₂.toPartialDiffeomorph.target := by simpa using hx
    exact ⟨by simpa [ψ] using h₂.toPartialDiffeomorph.map_target hmem',
      by simpa [ψ] using h₂.toPartialDiffeomorph.right_inv hmem'⟩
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

omit [FiniteDimensional ℝ E] in
/-- The transition map `ψ = φ₂⁻¹ ∘ φ₁` pulls back the metric coefficients of `φ₂` to those of
`φ₁` near infinity. -/
private lemma transition_pullbackMetricCoeff {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M}
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (ht : 0 < t)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    let ψ := h₂.toPartialDiffeomorph.symm ∘ φ₁
    ∀ᶠ x in cobounded _, ∀ i j, pullbackMetricCoeff I φ₁ x i j =
      ∑ k, ∑ l, pullbackMetricCoeff I φ₂ (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l := by
  intro ψ
  have hmem : ∀ᶠ x in cobounded _, ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ ∧
      φ₂ (ψ x) = φ₁ x := hsub.mono fun x hx ↦ by
    have hmem' : φ₁ x ∈ h₂.toPartialDiffeomorph.target := by simpa using hx
    exact ⟨by simpa [ψ] using h₂.toPartialDiffeomorph.map_target hmem',
      by simpa [ψ] using h₂.toPartialDiffeomorph.right_inv hmem'⟩
  obtain ⟨hψsmooth, _⟩ := transition_contDiffAt_and_isBigO h₁ h₂ ht hsub
  filter_upwards [Metric.eventually_cobounded_eventually_nhds.2 hmem, hψsmooth] with x hnhds hψ2 i j
  have hcomp : φ₂ ∘ ψ =ᶠ[𝓝 x] φ₁ := hnhds.mono fun y hy ↦ hy.2
  have hxR₂ : ψ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ := hnhds.self_of_nhds.1
  have hfx : φ₂ (ψ x) = φ₁ x := hnhds.self_of_nhds.2
  have hmd : ∀ v : EuclideanSpace ℝ (Fin n),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₁ x v =
        tangentSpaceCast I (φ₂ (ψ x)) (φ₁ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₂ (ψ x) (fderiv ℝ ψ x v)) := fun v ↦ by
    have h1 := mfderiv_comp x (h₂.mdifferentiableAt hxR₂)
      (hψ2.differentiableAt two_ne_zero).mdifferentiableAt
    have h2 := hcomp.symm.mfderiv_eq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := I)
    rw [h2, h1, mfderiv_eq_fderiv]
    rfl
  have hvec (p : Fin n) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₁ x (EuclideanSpace.basisFun (Fin n) ℝ p) =
        ∑ k, (fderiv ℝ ψ x (EuclideanSpace.single p 1) k) •
          tangentSpaceCast I (φ₂ (ψ x)) (φ₁ x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₂ (ψ x)
              (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
    have hrepr : fderiv ℝ ψ x (EuclideanSpace.single p 1) =
        ∑ k, fderiv ℝ ψ x (EuclideanSpace.single p 1) k • EuclideanSpace.basisFun (Fin n) ℝ k :=
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr _).symm
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (φ₁ x) :=
      (tangentSpaceCast I (φ₂ (ψ x)) (φ₁ x) : _ →L[ℝ] _) ∘L
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ₂ (ψ x)
    rw [hmd, EuclideanSpace.basisFun_apply]
    change L (fderiv ℝ ψ x (EuclideanSpace.single p 1)) = _
    conv_lhs => rw [hrepr, _root_.map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
  have hcast : ∀ {y₁ y₂ : M} (_ : y₁ = y₂) (u v : TangentSpace I y₁),
      inner ℝ (tangentSpaceCast I y₁ y₂ u) (tangentSpaceCast I y₁ y₂ v) = inner ℝ u v := by
    rintro y _ rfl u v; rfl
  rw [pullbackMetricCoeff_apply, hvec i, hvec j, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hcast hfx, ← pullbackMetricCoeff_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- **Coordinate rigidity between two parametrizations of an end** (Lee–Parker, Theorem 9.5).
Let `φ₁` and `φ₂` be two asymptotically Euclidean ends of order `t > 0` in dimension `n ≥ 2` such
that `φ₁ x` eventually lies in the image of `φ₂`. Then the transition map `φ₂⁻¹ ∘ φ₁` differs from
a Euclidean rigid motion `x ↦ A x + c` by a symbol of order `1 - t + ε` and regularity `2` at
infinity for every `ε > 0`. -/
theorem exists_isSymbolAtInfinity_sub_comp_symm {t R₁ R₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → M} (hn : 1 < n) (ht : 0 < t)
    (h₁ : IsAsymptoticallyEuclideanEnd I t R₁ φ₁) (h₂ : IsAsymptoticallyEuclideanEnd I t R₂ φ₂)
    (hsub : ∀ᶠ x in cobounded _, φ₁ x ∈ φ₂ '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ ε > 0,
      ∃ c : EuclideanSpace ℝ (Fin n), IsSymbolAtInfinity 2 (1 - t + ε) fun x ↦
        h₂.toPartialDiffeomorph.symm (φ₁ x) - A x - c := by
  obtain ⟨hψ, hψx⟩ := transition_contDiffAt_and_isBigO h₁ h₂ ht hsub
  have hpull := transition_pullbackMetricCoeff h₁ h₂ ht hsub
  have hE : 1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [finrank_euclideanSpace_fin]; exact hn
  exact exists_isSymbolAtInfinity_sub_of_pullback hE ht
    (isSymbolAtInfinity_toEuclideanCLM_sub_one h₁.isSymbolAtInfinity_pullbackMetricCoeff_sub_one)
    (isSymbolAtInfinity_toEuclideanCLM_sub_one h₂.isSymbolAtInfinity_pullbackMetricCoeff_sub_one)
    (Eventually.of_forall fun y ↦ isSelfAdjoint_toEuclideanCLM fun i j ↦ by
      rw [pullbackMetricCoeff_apply, pullbackMetricCoeff_apply, real_inner_comm])
    hψ hψx (hpull.mono fun x hx u v ↦ inner_toEuclideanCLM_eq_of_pullback hx u v)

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
  have hpull := transition_pullbackMetricCoeff h₁' h₂' ht hsub
  have hL₂ : IntegrableAtFilter (linearizedScalarCurvature (pullbackMetricCoeff I φ₂))
      (cobounded _) := by
    have hS₂ := h₂'.integrableAtFilter_coordinateScalarCurvature ht hint
    have hrem := integrableAtFilter_coordinateScalarCurvature_sub_linearizedScalarCurvature ht htn
      h₂'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    exact (hS₂.sub hrem).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  exact tendsto_normalizedCoordinateFlux_iff_of_pullback ht htn
    h₁'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    h₂'.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    (Eventually.of_forall fun y i j ↦ by
      rw [pullbackMetricCoeff_apply, pullbackMetricCoeff_apply, real_inner_comm])
    hψ hψx hpull hL₂

end IsAsymptoticallyEuclideanEnd

end TauCeti
