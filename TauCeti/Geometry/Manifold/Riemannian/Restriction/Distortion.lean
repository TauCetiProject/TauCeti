/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# Intrinsic distance comparison on coordinate domains

A differential bound compares the infima of path lengths on the source and target of a
partial diffeomorphism. The distances use the restricted metrics on the open domains;
paths that leave either domain are not included. A positive lower bound on the differential
gives an upper bound for the inverse differential and hence the reverse distance inequality.

Adapted from [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal TauCeti

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A diffeomorphism with uniform lower and positive upper differential bounds satisfies
the same bounds on the ratio of Riemannian distances. The inequalities also apply when the
distances are infinite. -/
theorem Diffeomorph.riemannianEDist_bounds
    (e : M ≃ₘ^1⟮I, J⟯ N) {a b : ℝ≥0} (hb : b ≠ 0)
    (hl : ∀ x (v : TangentSpace I x), (a : ℝ) * ‖v‖ ≤ ‖mfderiv I J e x v‖)
    (hu : ∀ x (v : TangentSpace I x), ‖mfderiv I J e x v‖ ≤ (b : ℝ) * ‖v‖)
    (x y : M) :
    (a : ℝ≥0∞) * riemannianEDist I x y ≤ riemannianEDist J (e x) (e y) ∧
      riemannianEDist J (e x) (e y) ≤ (b : ℝ≥0∞) * riemannianEDist I x y := by
  refine ⟨?_, TauCeti.Manifold.riemannianEDist_le_mul e.contMDiff hb hu x y⟩
  by_cases ha : a = 0
  · simp [ha]
  have hinv (z : N) (v : TangentSpace J z) :
      ‖mfderiv J I e.symm z v‖ ≤ (↑a⁻¹ : ℝ) * ‖v‖ := by
    obtain ⟨w, hw⟩ := e.surjective z
    have hz : z = e w := hw.symm
    subst z
    rw [NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)),
      mul_comm, TauCeti.norm_tangentSpace_congr (I := I) (e.symm_apply_apply w) rfl]
    have h := hl w (mfderiv J I e.symm (e w) v)
    rwa [e.mfderiv_apply_mfderiv_symm_apply one_ne_zero] at h
  have h := TauCeti.Manifold.riemannianEDist_le_mul e.symm.contMDiff (inv_ne_zero ha) hinv
    (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply, ENNReal.coe_inv ha, ← ENNReal.div_eq_inv_mul] at h
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr ha))
    (Or.inl ENNReal.coe_ne_top)).mp h

namespace PartialDiffeomorph

variable (e : PartialDiffeomorph I J M N 1)

local notation "U" => Opens.mk e.source e.open_source
local notation "V" => Opens.mk e.target e.open_target

/-- Quadratic-form bounds on a partial diffeomorphism compare intrinsic distances on its open
domains. The quadratic factors are `a²` and `b²`, and the distance factors are `a` and `b`.
The upper factor must be positive to cover infinite distances. -/
theorem riemannianEDist_sourceTarget_bounds {a b : ℝ≥0} (hb : b ≠ 0)
    (hl : ∀ x ∈ e.source, ∀ v : TangentSpace I x,
      (a : ℝ) ^ 2 * inner ℝ v v ≤
        inner ℝ (mfderiv I J e x v) (mfderiv I J e x v))
    (hu : ∀ x ∈ e.source, ∀ v : TangentSpace I x,
      inner ℝ (mfderiv I J e x v) (mfderiv I J e x v) ≤ (b : ℝ) ^ 2 * inner ℝ v v)
    (x y : U) :
    (a : ℝ≥0∞) * riemannianEDist I x y ≤
        riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y) ∧
      riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y) ≤
        (b : ℝ≥0∞) * riemannianEDist I x y := by
  have hnorm (z : U) (v : TangentSpace I z) :
      ‖mfderiv I J e.toDiffeomorphSourceTarget z v‖ = ‖mfderiv I J e (z : M) v‖ := by
    have he : (Subtype.val : V → N) ∘ e.toDiffeomorphSourceTarget = e ∘ (Subtype.val : U → M) :=
      funext e.toDiffeomorphSourceTarget_apply_coe
    rw [TauCeti.Manifold.norm_tangentSpace_open, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.norm_tangentSpace_congr (I := J) (e.toDiffeomorphSourceTarget_apply_coe z)
      (TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq (I := I) (I' := J) he v)
  have hnormBounds (z : M) (hz : z ∈ e.source) (v : TangentSpace I z) :
      (a : ℝ) * ‖v‖ ≤ ‖mfderiv I J e z v‖ ∧ ‖mfderiv I J e z v‖ ≤ (b : ℝ) * ‖v‖ := by
    constructor
    · apply (pow_le_pow_iff_left₀ (mul_nonneg a.coe_nonneg (norm_nonneg _))
        (norm_nonneg _) two_ne_zero).mp
      simpa only [mul_pow, real_inner_self_eq_norm_sq] using hl z hz v
    · apply (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg b.coe_nonneg (norm_nonneg _)) two_ne_zero).mp
      simpa only [mul_pow, real_inner_self_eq_norm_sq] using hu z hz v
  apply e.toDiffeomorphSourceTarget.riemannianEDist_bounds hb
  · intro z v
    rw [hnorm, TauCeti.Manifold.norm_tangentSpace_open U z v,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact (hnormBounds z.val z.property v).1
  · intro z v
    rw [hnorm, TauCeti.Manifold.norm_tangentSpace_open U z v,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact (hnormBounds z.val z.property v).2

end PartialDiffeomorph
