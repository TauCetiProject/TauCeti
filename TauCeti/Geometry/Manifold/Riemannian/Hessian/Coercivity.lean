/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Bilinear
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Riemannian.Comparison
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Coercivity of the Hessian near the kernel of the differential

Let `N` be a Riemannian manifold and `x : N → ℝ` a function that is `C²` at `q` such that
`Hess x_q` is positive on the nonzero vectors of `ker dx_q`. By Finsler's lemma,
`Hess x_q + K dx_q ⊗ dx_q` is then positive definite for a large `K`, and since
`Hess x + K dx ⊗ dx` is a continuous field of bilinear forms, it is uniformly coercive near `q`
(`TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq`). Consequently `Hess x` is
uniformly positive near `q` on the vectors that `dx` almost annihilates
(`TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian`).

## Main results

* `TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq`: Finsler's lemma near `q`,
  `c ‖v‖² ≤ Hess x(v, v) + K (dx v)²` for tangent vectors at points near `q`.
* `TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian`: `|dx v| ≤ δ ‖v‖` implies
  `C₀ ‖v‖² ≤ Hess x(v, v)` near `q`.
* `TauCeti.exists_eventually_abs_hessian_le_and_sq_mvfderiv_le`: near a point where `φ` is `C²`,
  `|Hess φ(v, v)| ≤ A ‖v‖²` and `(dφ v)² ≤ B ‖v‖²`.

## References

* P. Finsler, *Über das Vorkommen definiter und semidefiniter Formen in Scharen quadratischer
  Formen*, Comment. Math. Helv. 9 (1937).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {x φ : N → ℝ} {q : N}

/-- The square `dx ⊗ dx = ⟪grad x, ·⟫ ⟪grad x, ·⟫` of the differential of a function that is `C²`
at `q` is a field of bilinear forms continuous at `q`. -/
private theorem continuousAt_mgradient_smulRight (hx : ContMDiffAt J 𝓘(ℝ) 2 x q) :
    ContinuousAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) y
        ((innerSL ℝ (mgradient J x y)).smulRight (innerSL ℝ (mgradient J x y)))) q := by
  have : IsManifold J (0 + 1) N := .of_le (n := 2) (by norm_num)
  have hG := contMDiffAt_mgradient (n := 0) (hx.of_le (by norm_num))
  have hGG := ContMDiffAt.innerSL_smulRight_bundle (F := F) (V := fun y : N ↦ TangentSpace J y)
    (σ := mgradient J x) (τ := mgradient J x) hG hG
  exact hGG.continuousAt

omit [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The diagonal of `⟪grad x, ·⟫ ⟪grad x, ·⟫` is `(dx v)²`. -/
private theorem innerSL_mgradient_smulRight_apply_self (y : N) (v : TangentSpace J y) :
    (innerSL ℝ (mgradient J x y)).smulRight (innerSL ℝ (mgradient J x y)) v v =
      mvfderiv J x y v ^ 2 := by
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    inner_mgradient, smul_eq_mul, sq]

/-- **Finsler's lemma at a point.** If `Hess x_q` is positive on the nonzero vectors of
`ker dx_q`, then `Hess x_q + K dx_q ⊗ dx_q` is positive definite for some `K ≥ 0`. -/
private theorem exists_nonneg_forall_pos_hessian_add_mul_sq
    (hpos : ∀ v : TangentSpace J q, v ≠ 0 → mvfderiv J x q v = 0 → 0 < hessian J x q v v) :
    ∃ K ≥ 0, ∀ v : TangentSpace J q, v ≠ 0 → 0 < hessian J x q v v + K * mvfderiv J x q v ^ 2 := by
  obtain ⟨K, ⟨c, hc, hle⟩, hK⟩ := (IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add
    (isCompact_singleton (x := ())) (E := TangentSpace J q)
    (a := fun _ ↦ (innerSL ℝ (mgradient J x q)).smulRight (innerSL ℝ (mgradient J x q)))
    (b := fun _ ↦ J.hessianForm x q) continuousOn_const continuousOn_const
    (fun _ _ v ↦ by rw [innerSL_mgradient_smulRight_apply_self]; exact sq_nonneg _)
    (fun _ _ v hv h0 ↦ by
      rw [innerSL_mgradient_smulRight_apply_self, sq_eq_zero_iff] at h0
      simpa only [ModelWithCorners.hessianForm_apply] using hpos v hv h0)).and
      (eventually_ge_atTop 0) |>.exists
  refine ⟨K, hK, fun v hv ↦ ?_⟩
  have := hle () rfl v
  rw [innerSL_mgradient_smulRight_apply_self, ModelWithCorners.hessianForm_apply] at this
  linarith [mul_pos hc (pow_pos (norm_pos_iff.2 hv) 2)]

/-- **Finsler's lemma near a point.** If `x` is `C²` at `q` and `Hess x_q` is positive on the
nonzero vectors of `ker dx_q`, then there are `c > 0` and `K ≥ 0` with
`c ‖v‖² ≤ Hess x(v, v) + K (dx v)²` for every tangent vector `v` at every point near `q`. -/
theorem exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq (hx : ContMDiffAt J 𝓘(ℝ) 2 x q)
    (hpos : ∀ v : TangentSpace J q, v ≠ 0 → mvfderiv J x q v = 0 → 0 < hessian J x q v v) :
    ∃ c > 0, ∃ K ≥ 0, ∀ᶠ y in 𝓝 q, ∀ v : TangentSpace J y,
      c * ‖v‖ ^ 2 ≤ hessian J x y v v + K * mvfderiv J x y v ^ 2 := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  obtain ⟨K, hK, hKpos⟩ := exists_nonneg_forall_pos_hessian_add_mul_sq hpos
  -- The field `Hess x + K dx ⊗ dx` is continuous at `q` and positive definite there.
  have hlin (y : N) (v : TangentSpace J y) :
      (J.hessianForm x y + K • (innerSL ℝ (mgradient J x y)).smulRight
        (innerSL ℝ (mgradient J x y))) v v = hessian J x y v v + K * mvfderiv J x y v ^ 2 := by
    rw [add_apply, add_apply, smul_apply, smul_apply, innerSL_mgradient_smulRight_apply_self,
      ModelWithCorners.hessianForm_apply, smul_eq_mul]
  obtain ⟨c, hc, hev⟩ := ContinuousWithinAt.exists_pos_eventually_mul_norm_sq_le_bundle
    (b := fun y ↦ y) (s := univ) (φ := fun y ↦ J.hessianForm x y +
      K • (innerSL ℝ (mgradient J x y)).smulRight (innerSL ℝ (mgradient J x y)))
    (ContinuousAt.add_totalSpace ℝ (continuousAt_hessianForm hx)
      ((TauCeti.VectorBundle.continuous_smul ℝ (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)).continuousAt.comp
          (continuousAt_const.prodMk (continuousAt_mgradient_smulRight hx)))).continuousWithinAt
    (fun v hv ↦ by rw [hlin]; exact hKpos v hv)
  rw [nhdsWithin_univ] at hev
  exact ⟨c, hc, K, hK, hev.mono fun y hy v ↦ hlin y v ▸ hy v⟩

/-- **Uniform positivity of the Hessian near the kernel of the differential.** If `x` is `C²` at
`q` and `Hess x_q` is positive on the nonzero vectors of `ker dx_q`, there are `C₀, δ > 0` with
`C₀ ‖v‖² ≤ Hess x(v, v)` for every tangent vector `v` at every point near `q` with
`|dx v| ≤ δ ‖v‖`. -/
theorem exists_pos_eventually_mul_norm_sq_le_hessian (hx : ContMDiffAt J 𝓘(ℝ) 2 x q)
    (hpos : ∀ v : TangentSpace J q, v ≠ 0 → mvfderiv J x q v = 0 → 0 < hessian J x q v v) :
    ∃ C₀ > 0, ∃ δ > 0, ∀ᶠ y in 𝓝 q, ∀ v : TangentSpace J y,
      |mvfderiv J x y v| ≤ δ * ‖v‖ → C₀ * ‖v‖ ^ 2 ≤ hessian J x y v v := by
  obtain ⟨c, hc, K, hK, hev⟩ := exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq hx hpos
  set δ := min 1 (c / (2 * (K + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hKδ : K * δ ^ 2 ≤ c / 2 := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ * (K + 1) ≤ c / 2 := by
      have := min_le_right 1 (c / (2 * (K + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    nlinarith
  refine ⟨c / 2, half_pos hc, δ, hδ, hev.mono fun y hy v hv ↦ ?_⟩
  have hsq : mvfderiv J x y v ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  nlinarith [hy v, mul_le_mul_of_nonneg_left hsq hK, sq_nonneg ‖v‖]


/-- Near a point where `φ` is `C²`, its Hessian and differential are bounded:
`|Hess φ(v, v)| ≤ A ‖v‖²` and `(dφ v)² ≤ B ‖v‖²` with `A, B ≥ 0`. -/
theorem exists_eventually_abs_hessian_le_and_sq_mvfderiv_le
    (hφ : ContMDiffAt J 𝓘(ℝ) 2 φ q) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ᶠ y in 𝓝 q, ∀ v : TangentSpace J y,
      |hessian J φ y v v| ≤ A * ‖v‖ ^ 2 ∧ mvfderiv J φ y v ^ 2 ≤ B * ‖v‖ ^ 2 := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  -- Continuous fields of bilinear forms have locally bounded operator norm.
  obtain ⟨A, hA⟩ := ContinuousWithinAt.exists_eventually_norm_le_bilinear_bundle (b := id)
    (s := univ) (continuousAt_hessianForm hφ).continuousWithinAt
  obtain ⟨B, hB⟩ := ContinuousWithinAt.exists_eventually_norm_le_bilinear_bundle (b := id)
    (s := univ) (continuousAt_mgradient_smulRight hφ).continuousWithinAt
  rw [nhdsWithin_univ] at hA hB
  refine ⟨max A 0, le_max_right _ _, max B 0, le_max_right _ _, ?_⟩
  filter_upwards [hA, hB] with y hAy hBy v
  -- The bounds are applied through `le_of_opNorm₂_le_of_le` with the bilinear map left implicit,
  -- so that the fibre norms are those of `hAy` and `hBy`.
  refine ⟨?_, ?_⟩
  · calc |hessian J φ y v v| = ‖J.hessianForm φ y v v‖ := by
          rw [Real.norm_eq_abs, ModelWithCorners.hessianForm_apply]
      _ ≤ max A 0 * ‖v‖ * ‖v‖ :=
          le_of_opNorm₂_le_of_le _ (hAy.trans (le_max_left A 0)) (x := v) (y := v) le_rfl le_rfl
      _ = max A 0 * ‖v‖ ^ 2 := by ring
  · calc mvfderiv J φ y v ^ 2
        = (innerSL ℝ (mgradient J φ y)).smulRight (innerSL ℝ (mgradient J φ y)) v v :=
          (innerSL_mgradient_smulRight_apply_self y v).symm
      _ ≤ ‖(innerSL ℝ (mgradient J φ y)).smulRight (innerSL ℝ (mgradient J φ y)) v v‖ :=
          Real.le_norm_self _
      _ ≤ max B 0 * ‖v‖ * ‖v‖ :=
          le_of_opNorm₂_le_of_le _ (hBy.trans (le_max_left B 0)) (x := v) (y := v) le_rfl le_rfl
      _ = max B 0 * ‖v‖ ^ 2 := by ring

end TauCeti
