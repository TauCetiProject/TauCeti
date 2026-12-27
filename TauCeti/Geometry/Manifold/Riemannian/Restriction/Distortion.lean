/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Distance.Diffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# Intrinsic distance comparison on coordinate domains

A lower quadratic bound on the differential with factor `a ^ 2` gives the lower distance
bound `a * d_source ≤ d_target`, allowing `a = 0`. An upper quadratic bound with factor
`b ^ 2` and `b ≠ 0` gives `d_target ≤ b * d_source`. The distances use the restricted
metrics on the source and target. Restricting to these domains preserves the differential norm.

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

namespace PartialDiffeomorph

-- Use the bundled restriction before simplifying the coercions of the maps.
omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Restricting a partial diffeomorphism to its open source and target preserves the norm of
its differential. -/
@[simp↓]
theorem norm_mfderiv_toDiffeomorphSourceTarget {n : ℕ∞ω} (e : PartialDiffeomorph I J M N n)
    (z : Opens.mk e.source e.open_source) (v : TangentSpace I z) :
    ‖mfderiv I J e.toDiffeomorphSourceTarget z v‖ = ‖mfderiv I J e (z : M) v‖ := by
  have he : (Subtype.val : Opens.mk e.target e.open_target → N) ∘ e.toDiffeomorphSourceTarget =
      e ∘ (Subtype.val : Opens.mk e.source e.open_source → M) :=
    funext e.toDiffeomorphSourceTarget_apply_coe
  rw [TauCeti.Manifold.norm_tangentSpace_open, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact TauCeti.norm_tangentSpace_congr (I := J) (e.toDiffeomorphSourceTarget_apply_coe z)
    (TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq (I := I) (I' := J) he v)

variable (e : PartialDiffeomorph I J M N 1)

local notation "U" => Opens.mk e.source e.open_source

/-- A lower quadratic-form bound with factor `a²` gives a lower bound with factor `a` on
the intrinsic distances of the open source and target. -/
theorem mul_riemannianEDist_le_riemannianEDist_toDiffeomorphSourceTarget {a : ℝ≥0}
    (hl : ∀ x ∈ e.source, ∀ v : TangentSpace I x,
      (a : ℝ) ^ 2 * inner ℝ v v ≤
        inner ℝ (mfderiv I J e x v) (mfderiv I J e x v))
    (x y : U) :
    (a : ℝ≥0∞) * riemannianEDist I x y ≤
      riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y) := by
  refine e.toDiffeomorphSourceTarget.mul_riemannianEDist_le (fun z v ↦ ?_) x y
  have hl' (w : TangentSpace I z.val) : (a : ℝ) * ‖w‖ ≤ ‖mfderiv I J e z.val w‖ := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg a.coe_nonneg (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp
    simpa only [mul_pow, real_inner_self_eq_norm_sq] using hl z.val z.property w
  rw [e.norm_mfderiv_toDiffeomorphSourceTarget, TauCeti.Manifold.norm_tangentSpace_open U z v,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact hl' v

/-- An upper quadratic-form bound with positive factor `b²` gives an upper bound with
factor `b` on the intrinsic distances of the open source and target. -/
theorem riemannianEDist_toDiffeomorphSourceTarget_le_mul {b : ℝ≥0} (hb : b ≠ 0)
    (hu : ∀ x ∈ e.source, ∀ v : TangentSpace I x,
      inner ℝ (mfderiv I J e x v) (mfderiv I J e x v) ≤ (b : ℝ) ^ 2 * inner ℝ v v)
    (x y : U) :
    riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y) ≤
      (b : ℝ≥0∞) * riemannianEDist I x y := by
  refine TauCeti.Manifold.riemannianEDist_le_mul e.toDiffeomorphSourceTarget.contMDiff hb
    (fun z v ↦ ?_) x y
  have hu' (w : TangentSpace I z.val) : ‖mfderiv I J e z.val w‖ ≤ (b : ℝ) * ‖w‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg b.coe_nonneg (norm_nonneg _)) two_ne_zero).mp
    simpa only [mul_pow, real_inner_self_eq_norm_sq] using hu z.val z.property w
  rw [e.norm_mfderiv_toDiffeomorphSourceTarget, TauCeti.Manifold.norm_tangentSpace_open U z v,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact hu' v

end PartialDiffeomorph
