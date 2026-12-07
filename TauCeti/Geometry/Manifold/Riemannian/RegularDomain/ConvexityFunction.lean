/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Bilinear
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Riemannian.Comparison
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.Smul

/-!
# Convexity functions near a strictly convex boundary point

Let `N` be a Riemannian manifold and `x : N → ℝ` a function whose level set through `q` is
strictly concave from the superlevel sets (`TauCeti.IsStrictlyConcaveLevelSetAt`): `dx_q ≠ 0` and
`Hess x_q` is positive definite on `ker dx_q`. This file shows that this is a robust condition near
`q`, and uses it to build the convexity functions of Uhlmann and Vasy at a strictly convex boundary
point of a regular domain `{ρ ≥ 0}`.

The robustness comes from Finsler's lemma: positivity of `Hess x_q` on `ker dx_q` makes
`Hess x + K dx ⊗ dx` positive definite at `q` for a large `K`, and since this is a continuous field
of bilinear forms, it is uniformly coercive near `q`
(`TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq`). Consequently `Hess x` is
uniformly positive near `q` on the vectors that `dx` almost annihilates
(`TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian`), and the condition survives `C²`-small
perturbations `x + ε φ` uniformly near `q`
(`TauCeti.IsStrictlyConcaveLevelSetAt.exists_pos_eventually_add_mul`); in particular it is an open
condition (`TauCeti.IsStrictlyConcaveLevelSetAt.eventually`).

For a smooth `ρ` vanishing at `q` such that the level set of `-ρ` through `q` is strictly concave
from the superlevel sets, the perturbation `x = -ρ - ε |z|²`, with `z` the chart coordinates
centred at `q` measured in a Euclidean norm, is a convexity function at `q`
(`TauCeti.exists_convexityFunction`): it is smooth on an open `U ∋ q`, vanishes at `q` with
`dx_q = -dρ_q`, has level sets strictly concave from the superlevel sets on `U`, and the pieces
`{y ∈ U : x y ≥ -c, ρ y ≥ 0}` are compact for small `c ≥ 0`. The term `-ε |z|²` is what makes
them compact: for the parabola epigraph `{(s, t) : t ≥ s²}` of the Euclidean plane, `-ρ` itself has
noncompact pieces on every neighbourhood of the vertex.

## Main results

* `TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq`: Finsler's lemma near `q`,
  `c ‖v‖² ≤ Hess x(v, v) + K (dx v)²` for tangent vectors at points near `q`.
* `TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian`: `|dx v| ≤ δ ‖v‖` implies
  `C₀ ‖v‖² ≤ Hess x(v, v)` near `q`.
* `TauCeti.IsStrictlyConcaveLevelSetAt.exists_pos_eventually_add_mul`: stability under `C²`
  perturbations.
* `TauCeti.IsStrictlyConcaveLevelSetAt.eventually`: strict concavity of level sets from the
  superlevel sets is an open condition.
* `TauCeti.exists_convexityFunction`: existence of a convexity function at a point where the level
  set of `-ρ` is strictly concave from the superlevel sets.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), Section 3.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), Section 1.
* P. Finsler, *Über das Vorkommen definiter und semidefiniter Formen in Scharen quadratischer
  Formen*, Comment. Math. Helv. 9 (1937).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

section Stability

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

/-- At a point where `x` and `φ` are `C²`, the differential and the Hessian of `x + ε φ` are
`dx + ε dφ` and `Hess x + ε Hess φ`. -/
private theorem mvfderiv_hessian_add_mul {y : N} (hxy : ContMDiffAt J 𝓘(ℝ) 2 x y)
    (hφy : ContMDiffAt J 𝓘(ℝ) 2 φ y) (ε : ℝ) (v : TangentSpace J y) :
    mvfderiv J (fun z ↦ x z + ε * φ z) y v = mvfderiv J x y v + ε * mvfderiv J φ y v ∧
      hessian J (fun z ↦ x z + ε * φ z) y v v = hessian J x y v v + ε * hessian J φ y v v := by
  have hfun : (fun z ↦ x z + ε * φ z) = x + ε • φ := by
    funext z
    simp
  have hεφ : ContMDiffAt J 𝓘(ℝ) 2 (ε • φ) y := hφy.const_smul ε
  have hev (f : N → ℝ) (hf : ContMDiffAt J 𝓘(ℝ) 2 f y) : ∀ᶠ z in 𝓝 y, MDiffAt f z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun _ hz ↦
      hz.mdifferentiableAt two_ne_zero
  rw [hfun, mvfderiv_add (hxy.mdifferentiableAt two_ne_zero) (hεφ.mdifferentiableAt two_ne_zero),
    mvfderiv_const_smul_field, J.hessian_add_of_mdifferentiableAt_mgradient (hev x hxy)
      (hev _ hεφ) (mdifferentiableAt_mgradient hxy) (mdifferentiableAt_mgradient hεφ),
    J.hessian_smul_of_mdifferentiableAt_mgradient ε (mdifferentiableAt_mgradient hφy)]
  exact ⟨rfl, rfl⟩

/-- The pointwise step of the perturbation argument: strict concavity of the level set of
`x + ε φ` through `y` from explicit bounds at `y`, namely Finsler's inequality for `x` with
constants `c` and `K`, the bounds `|Hess φ(v, v)| ≤ A ‖v‖²` and `(dφ v)² ≤ B ‖v‖²`, and the lower
bound `‖grad x_y‖² > m`, provided `ε` is small against these constants. -/
private theorem isStrictlyConcaveLevelSetAt_add_mul_of_bounds {y : N}
    (hxy : ContMDiffAt J 𝓘(ℝ) 2 x y) (hφy : ContMDiffAt J 𝓘(ℝ) 2 φ y) {c K A B m ε : ℝ}
    (hK : 0 ≤ K) (hm : 0 < m)
    (hc : ∀ v : TangentSpace J y, c * ‖v‖ ^ 2 ≤ hessian J x y v v + K * mvfderiv J x y v ^ 2)
    (hA : ∀ v : TangentSpace J y, |hessian J φ y v v| ≤ A * ‖v‖ ^ 2)
    (hB : ∀ v : TangentSpace J y, mvfderiv J φ y v ^ 2 ≤ B * ‖v‖ ^ 2)
    (hG : m < ‖mgradient J x y‖ ^ 2) (hεB : ε ^ 2 * B ≤ m)
    (hεc : K * (ε ^ 2 * B) + |ε| * A < c) :
    IsStrictlyConcaveLevelSetAt J (fun z ↦ x z + ε * φ z) y := by
  have hd (v : TangentSpace J y) := (mvfderiv_hessian_add_mul hxy hφy ε v).1
  refine isStrictlyConcaveLevelSetAt_iff.2 ⟨fun h0 ↦ ?_, fun v hv0 hv ↦ ?_⟩
  · -- Testing `dx + ε dφ = 0` on `grad x` gives `‖grad x‖⁴ ≤ ε² B ‖grad x‖²`.
    set G := mgradient J x y
    have h := hd G
    rw [h0, zero_apply, ← inner_mgradient, real_inner_self_eq_norm_sq] at h
    have hsq : (‖G‖ ^ 2) ^ 2 ≤ ε ^ 2 * B * ‖G‖ ^ 2 := by
      have h1 : (‖G‖ ^ 2) ^ 2 = ε ^ 2 * mvfderiv J φ y G ^ 2 := by
        rw [show ‖G‖ ^ 2 = -(ε * mvfderiv J φ y G) by linarith]
        ring
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB G) (sq_nonneg ε)
    have hG0 : 0 < ‖G‖ ^ 2 := hm.trans hG
    nlinarith [mul_le_mul_of_nonneg_right hεB hG0.le, mul_lt_mul_of_pos_right hG hG0]
  · -- On `ker (dx + ε dφ)`, `(dx v)² = ε² (dφ v)²` is small and `Hess x(v, v)` dominates.
    rw [(mvfderiv_hessian_add_mul hxy hφy ε v).2]
    have hdx : mvfderiv J x y v = -(ε * mvfderiv J φ y v) := by linarith [hd v]
    have hdx2 : K * mvfderiv J x y v ^ 2 ≤ K * (ε ^ 2 * B) * ‖v‖ ^ 2 := by
      rw [hdx, neg_sq, mul_pow, mul_assoc K, mul_assoc (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB v) (sq_nonneg ε)) hK
    have hεA : -(|ε| * A * ‖v‖ ^ 2) ≤ ε * hessian J φ y v v := by
      have := abs_le.1 (hA v)
      rw [mul_assoc]
      rcases le_total 0 ε with hε | hε
      · rw [abs_of_nonneg hε]
        nlinarith
      · rw [abs_of_nonpos hε]
        nlinarith
    have hv2 : 0 < ‖v‖ ^ 2 := by positivity
    nlinarith [hc v]

/-- Near a point where `φ` is `C²`, its Hessian and differential are bounded:
`|Hess φ(v, v)| ≤ A ‖v‖²` and `(dφ v)² ≤ B ‖v‖²` with `A, B ≥ 0`. -/
private theorem exists_eventually_abs_hessian_le_and_sq_mvfderiv_le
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

/-- If `dx_q ≠ 0` for a function `x` that is `C²` at `q`, then `‖grad x‖²` stays above a positive
constant near `q`. -/
private theorem exists_pos_eventually_lt_norm_mgradient_sq (hx : ContMDiffAt J 𝓘(ℝ) 2 x q)
    (h : mvfderiv J x q ≠ 0) : ∃ m > 0, ∀ᶠ y in 𝓝 q, m < ‖mgradient J x y‖ ^ 2 := by
  have hG0 : 0 < ‖mgradient J x q‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h0 ↦ h ?_) 2
    ext v
    rw [← inner_mgradient, h0, inner_zero_left, zero_apply]
  have : IsManifold J (0 + 1) N := .of_le (n := 2) (by norm_num)
  have hGc := contMDiffAt_mgradient (n := 0) (hx.of_le (by norm_num))
  have hGG := ContMDiffAt.inner_bundle (IB := J) (F := F)
    (E := fun y : N ↦ TangentSpace J y) (b := id) hGc hGc
  have hcont := hGG.continuousAt
  simp only [real_inner_self_eq_norm_sq] at hcont
  exact ⟨_, half_pos hG0, hcont.eventually (lt_mem_nhds (half_lt_self hG0))⟩

/-- **Stability under `C²` perturbations.** If the level set of `x` through `q` is strictly concave
from the superlevel sets and `x`, `φ` are `C²` at `q`, then there is `ε₀ > 0` such that for every
`|ε| < ε₀` the level set of `x + ε φ` through every point near `q` is strictly concave from the
superlevel sets; the neighbourhood does not depend on `ε`. -/
theorem IsStrictlyConcaveLevelSetAt.exists_pos_eventually_add_mul
    (h : IsStrictlyConcaveLevelSetAt J x q) (hx : ContMDiffAt J 𝓘(ℝ) 2 x q)
    (hφ : ContMDiffAt J 𝓘(ℝ) 2 φ q) :
    ∃ ε₀ > 0, ∀ᶠ y in 𝓝 q, ∀ ε : ℝ, |ε| < ε₀ →
      IsStrictlyConcaveLevelSetAt J (fun z ↦ x z + ε * φ z) y := by
  obtain ⟨c, hc, K, hK, hcK⟩ :=
    exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq hx fun v hv0 hv ↦ h.hessian_pos hv0 hv
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_eventually_abs_hessian_le_and_sq_mvfderiv_le hφ
  obtain ⟨m, hm, hG⟩ := exists_pos_eventually_lt_norm_mgradient_sq hx h.mvfderiv_ne_zero
  -- `ε₀ ≤ 1` makes `ε² ≤ |ε|`, and then `ε₀` controls `ε² B` and `K ε² B + |ε| A` linearly.
  set ε₀ := min 1 (min (m / (B + 1)) (c / (K * B + A + 1)))
  refine ⟨ε₀, lt_min one_pos (lt_min (by positivity) (by positivity)), ?_⟩
  filter_upwards [hcK, hAB, hG, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hx,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ] with y hcy hABy hGy hxy hφy ε hε
  have hεm : |ε| * (B + 1) < m := by
    have := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ (by positivity)] at this
  have hεc : |ε| * (K * B + A + 1) < c := by
    have := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ (by positivity)] at this
  have hε2 : ε ^ 2 ≤ |ε| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ε, hε.le.trans (min_le_left 1 _)]
  have hεB : ε ^ 2 * B ≤ |ε| * B := mul_le_mul_of_nonneg_right hε2 hB
  exact isStrictlyConcaveLevelSetAt_add_mul_of_bounds hxy hφy hK hm hcy (fun v ↦ (hABy v).1)
    (fun v ↦ (hABy v).2) hGy (by linarith [abs_nonneg ε])
    (by linarith [mul_le_mul_of_nonneg_left hεB hK, abs_nonneg ε])

/-- **Strict concavity of level sets from the superlevel sets is an open condition.** If `x` is
`C²` at `q` and its level set through `q` is strictly concave from the superlevel sets, then so is
its level set through every point near `q`. -/
theorem IsStrictlyConcaveLevelSetAt.eventually (h : IsStrictlyConcaveLevelSetAt J x q)
    (hx : ContMDiffAt J 𝓘(ℝ) 2 x q) : ∀ᶠ y in 𝓝 q, IsStrictlyConcaveLevelSetAt J x y := by
  obtain ⟨ε₀, hε₀, hev⟩ := h.exists_pos_eventually_add_mul hx (contMDiffAt_const (c := (0 : ℝ)))
  exact hev.mono fun y hy ↦ by simpa using hy 0 (by simpa using hε₀)

end Stability

section ConvexityFunction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Chart coordinates centred at `q`, read in a Euclidean space: a map `f`, smooth on the chart
domain at `q` and vanishing at `q`, with a left inverse `g` there, such that `g` maps every small
enough ball about `0` continuously into a given neighbourhood of `q`, inside the chart domain, as a
right inverse of `f`. -/
private theorem exists_euclideanChart (q : N) :
    ∃ (f : N → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
      (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → N),
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞ f
        (chartAt F q).source ∧ f q = 0 ∧ (∀ y ∈ (chartAt F q).source, g (f y) = y) ∧
      ∀ W ∈ 𝓝 q, ∃ r > 0, ContinuousOn g (Metric.ball 0 r) ∧
        ∀ w, ‖w‖ < r → g w ∈ W ∧ g w ∈ (chartAt F q).source ∧ f (g w) = w := by
  set e := chartAt F q
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → F := fun w ↦ toEuclidean.symm w + e q
  have hψ : Continuous ψ := toEuclidean.symm.continuous.add continuous_const
  refine ⟨fun y ↦ toEuclidean (e y - e q), fun w ↦ e.symm (ψ w),
    (toEuclidean.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      contMDiffOn_chart, by simp, fun y hy ↦ by simp [ψ, e.left_inv hy], fun W hW ↦ ?_⟩
  -- The points of the chart target whose inverse image lies in `W` form a neighbourhood of `e q`.
  have hT : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (ψ 0) := by
    rw [show ψ 0 = e q by simp [ψ]]
    exact inter_mem (e.open_target.mem_nhds (mem_chart_target F q))
      ((e.continuousAt_symm (mem_chart_target F q)).preimage_mem_nhds (by rwa [e.left_inv
        (mem_chart_source F q)]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hψ.continuousAt.preimage_mem_nhds hT)
  have hmem {w} (hw : ‖w‖ < r) : ψ w ∈ e.target ∩ e.symm ⁻¹' W := hball (by simpa using hw)
  refine ⟨r, hr, e.continuousOn_symm.comp hψ.continuousOn fun w hw ↦
    (hmem (mem_ball_zero_iff.1 hw)).1, fun w hw ↦ ⟨(hmem hw).2, e.map_target (hmem hw).1, ?_⟩⟩
  simp [e.right_inv (hmem hw).1, ψ]

/-- The pieces `{y ∈ U | x y ≥ -c, ρ y ≥ 0}` of `x = -ρ - a ‖f‖²` are compact for
`0 ≤ c ≤ a (r / 2)²`, where `U` is the set of points of `V` with `‖f y‖ < r` and `g` is a
continuous right inverse of `f` on the ball of radius `r`, with values in `V`. -/
private theorem isCompact_convexityFunction_piece {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ρ : N → ℝ} (hρ : Continuous ρ) {V : Set N}
    {f : N → E} {g : E → N} (hgf : ∀ y ∈ V, g (f y) = y) {r : ℝ}
    (hg : ContinuousOn g (Metric.ball 0 r))
    (hgV : ∀ w, ‖w‖ < r → g w ∈ V ∧ f (g w) = w) {a c : ℝ}
    (hx : ContinuousOn (fun z ↦ -ρ z + -a * ‖f z‖ ^ 2) V) (ha : 0 < a)
    (hr : 0 < r) (hc : c ∈ Icc 0 (a * (r / 2) ^ 2)) :
    IsCompact {y ∈ V ∩ f ⁻¹' Metric.ball 0 r | -c ≤ -ρ y + -a * ‖f y‖ ^ 2 ∧ 0 ≤ ρ y} := by
  set B := Metric.closedBall (0 : E) (r / 2)
  have hBr {w} (hw : w ∈ B) : ‖w‖ < r := by
    rw [mem_closedBall_zero_iff] at hw
    linarith
  have hgU {w} (hw : w ∈ B) : g w ∈ V ∩ f ⁻¹' Metric.ball 0 r :=
    ⟨(hgV w (hBr hw)).1, by simpa [(hgV w (hBr hw)).2] using hBr hw⟩
  have hgB : ContinuousOn g B := hg.mono fun w hw ↦ mem_ball_zero_iff.2 (hBr hw)
  -- The piece is the image under `g` of a closed subset of the closed ball of radius `r / 2`.
  set S := {w ∈ B | -c ≤ -ρ (g w) + -a * ‖f (g w)‖ ^ 2 ∧ 0 ≤ ρ (g w)}
  have hS : IsCompact S := by
    refine (isCompact_closedBall 0 (r / 2)).of_isClosed_subset ?_ fun w hw ↦ hw.1
    have h1 := (hx.comp hgB fun w hw ↦ (hgU hw).1).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall (isClosed_Ici (a := -c))
    have h2 := (hρ.comp_continuousOn hgB).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall (isClosed_Ici (a := (0 : ℝ)))
    convert h1.inter h2 using 1
    ext w
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, Function.comp_apply]
    tauto
  convert hS.image_of_continuousOn (hgB.mono fun w hw ↦ hw.1) using 1
  ext y
  constructor
  · rintro ⟨hyU, hxy, hρy⟩
    -- On the piece, `a ‖f y‖² ≤ c - ρ y ≤ a (r / 2)²`.
    have hfy : ‖f y‖ ≤ r / 2 := by
      have h : a * ‖f y‖ ^ 2 ≤ a * (r / 2) ^ 2 := by linarith [hc.2]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_left h ha)
    refine ⟨f y, ⟨mem_closedBall_zero_iff.2 hfy, ?_⟩, hgf y hyU.1⟩
    rw [hgf y hyU.1]
    exact ⟨hxy, hρy⟩
  · rintro ⟨w, ⟨hw, hxw, hρw⟩, rfl⟩
    exact ⟨hgU hw, hxw, hρw⟩

variable [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y)]

/-- **Convexity functions near a strictly convex boundary point.** Let `ρ` be smooth on a
boundaryless Riemannian manifold `N` and `q` a zero of `ρ` at which the level set of `-ρ` is
strictly concave from the superlevel sets; for the regular domain `{ρ ≥ 0}` this is strict
convexity of its boundary at `q`. Then there is a convexity function at `q` for `ρ`: an open
`U ∋ q` and a function `x`, smooth on `U`, with `x q = 0`, `dx_q = -dρ_q`, level sets strictly
concave from the superlevel sets on `U`, and `{y ∈ U | x y ≥ -c, ρ y ≥ 0}` compact for every
`c ∈ [0, c₀]`, for some `c₀ > 0`. -/
theorem exists_convexityFunction {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ρ) {q : N}
    (hq : ρ q = 0) (hconv : IsStrictlyConcaveLevelSetAt 𝓘(ℝ, F) (fun y ↦ -ρ y) q) :
    ∃ U : Set N, IsOpen U ∧ q ∈ U ∧ ∃ x : N → ℝ, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ x U ∧ x q = 0 ∧
      mvfderiv 𝓘(ℝ, F) x q = -mvfderiv 𝓘(ℝ, F) ρ q ∧
      IsStrictlyConcaveLevelSetOn 𝓘(ℝ, F) x U ∧
      ∃ c₀ > 0, ∀ c ∈ Icc 0 c₀, IsCompact {y ∈ U | -c ≤ x y ∧ 0 ≤ ρ y} := by
  obtain ⟨f, g, hf, hf0, hgf, hloc⟩ := exists_euclideanChart (F := F) q
  set V := (chartAt F q).source
  have hV : V ∈ 𝓝 q := chart_source_mem_nhds F q
  -- `x = -ρ - a ‖f‖²` for `a` small enough that `x` stays a perturbation of `-ρ` near `q`.
  have hφs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y ↦ ‖f y‖ ^ 2) V :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hf
  have hφq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 (fun y ↦ ‖f y‖ ^ 2) q :=
    (hφs.contMDiffAt hV).of_le (by simp)
  have hρq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 (fun y ↦ -ρ y) q := (hρ.neg q).of_le (by simp)
  obtain ⟨ε₀, hε₀, hev⟩ := hconv.exists_pos_eventually_add_mul hρq hφq
  obtain ⟨W, hW, hWev⟩ := hev.exists_mem
  obtain ⟨r, hr, hg, hgW⟩ := hloc W hW
  set a := ε₀ / 2
  have ha : 0 < a := half_pos hε₀
  set x : N → ℝ := fun z ↦ -ρ z + -a * ‖f z‖ ^ 2
  have hxs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ x V := hρ.neg.contMDiffOn.add (contMDiffOn_const.mul hφs)
  set U := V ∩ f ⁻¹' Metric.ball 0 r
  have hUV : U ⊆ V := inter_subset_left
  have hUW {y} (hy : y ∈ U) : y ∈ W := by
    simpa [hgf y hy.1] using (hgW (f y) (mem_ball_zero_iff.1 hy.2)).1
  refine ⟨U, hf.continuousOn.isOpen_inter_preimage (chartAt F q).open_source Metric.isOpen_ball,
    ⟨mem_chart_source F q, by simp [hf0, hr]⟩, x, hxs.mono hUV, by simp [x, hq, hf0],
    ?_, isStrictlyConcaveLevelSetOn_iff.2 fun y hy ↦
      hWev y (hUW hy) (-a) (by rw [abs_neg, abs_of_pos ha]; exact half_lt_self hε₀),
    a * (r / 2) ^ 2, by positivity, fun c hc ↦ ?_⟩
  · -- `d‖f‖²_q = 0`, since `f q = 0`.
    have hdφ : mvfderiv 𝓘(ℝ, F) (fun y ↦ ‖f y‖ ^ 2) q = 0 :=
      mvfderiv_norm_sq_comp_eq_zero_of_eq_zero
        ((hf.contMDiffAt hV).mdifferentiableAt (by simp)) hf0
    ext v
    have := (mvfderiv_hessian_add_mul hρq hφq (-a) v).1
    rw [hdφ, zero_apply, mul_zero, add_zero] at this
    simpa [x, mvfderiv_fun_neg] using this
  · exact isCompact_convexityFunction_piece hρ.continuous hgf hg (fun w hw ↦ (hgW w hw).2)
      hxs.continuousOn ha hr hc
end ConvexityFunction

end TauCeti
