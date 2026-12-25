/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Coercivity
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Bilinear

/-!
# Stability of level sets concave from the superlevel sets

Let `N` be a Riemannian manifold and `x : N → ℝ` a function whose level set through `q` is
strictly concave from the superlevel sets (`TauCeti.IsStrictlyConcaveLevelSetAt`): `dx_q ≠ 0` and
`Hess x_q` is positive definite on `ker dx_q`. This file shows that this is a robust condition near
`q`. By the uniform positivity of `Hess x` near `q` on the vectors that `dx` almost annihilates
(`TauCeti.exists_pos_eventually_mul_norm_sq_le_hessian_add_mul_sq`), the condition survives
`C²`-small perturbations `x + ε φ` uniformly near `q`; in particular it is an open condition.

## Main results

* `TauCeti.IsStrictlyConcaveLevelSetAt.exists_pos_eventually_add_mul`: stability under `C²`
  perturbations.
* `TauCeti.IsStrictlyConcaveLevelSetAt.eventually`: strict concavity of level sets from the
  superlevel sets is an open condition.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), Section 3.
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


end TauCeti
