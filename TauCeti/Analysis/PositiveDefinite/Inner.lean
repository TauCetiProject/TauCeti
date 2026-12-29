/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Stationary inner products

When inner products depend only on the lag, their lag matrices are Gram matrices,
even for irregularly spaced indices. See Brockwell and Davis, *Time Series: Theory and
Methods*, Theorem 4.1.1. All observations have the same norm
(`TauCeti.IsInnerStationary.norm_apply_eq`), and the distance between two observations depends
only on the lag (`TauCeti.IsInnerStationary.norm_sub_eq`), so a stationary family indexed by a
group with separately continuous addition is continuous as soon as it is continuous at `0`
(`TauCeti.IsInnerStationary.continuous_of_continuousAt_zero`). The orbit of a vector under the
powers of a linear isometric equivalence is stationary
(`LinearIsometryEquiv.isInnerStationary_zpow_apply`).
-/

public section

open Filter
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

namespace TauCeti

variable {G : Type*} [AddGroup G]

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {X : G → H}

/-- The inner product of two observations depends only on the difference of their indices. -/
def IsInnerStationary (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (X : G → H) : Prop :=
  ∀ s t, ⟪X s, X t⟫_𝕜 = ⟪X 0, X (t - s)⟫_𝕜

theorem isInnerStationary_iff :
    IsInnerStationary 𝕜 X ↔ ∀ s t, ⟪X s, X t⟫_𝕜 = ⟪X 0, X (t - s)⟫_𝕜 :=
  Iff.rfl

/-- Reversing the lag conjugates the stationary inner product. -/
theorem IsInnerStationary.inner_neg (h : IsInnerStationary 𝕜 X) (t : G) :
    ⟪X 0, X (-t)⟫_𝕜 = conj ⟪X 0, X t⟫_𝕜 := by
  simpa only [inner_conj_symm, zero_sub] using (h t 0).symm

/-- The lag matrix of a stationary family is positive semidefinite on any set of indices. -/
theorem IsInnerStationary.posSemidef (h : IsInnerStationary 𝕜 X) {ι : Type*} (t : ι → G) :
    (Matrix.of fun i j ↦ ⟪X 0, X (t j - t i)⟫_𝕜).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ ⟪X 0, X (t j - t i)⟫_𝕜) = Matrix.gram 𝕜 (X ∘ t) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.gram_apply, Function.comp_apply]
    exact (h (t i) (t j)).symm
  rw [heq]
  exact Matrix.posSemidef_gram _ _

/-- The orbit `t ↦ Uᵗ x` of a vector under a linear isometric equivalence `U` is
inner-stationary. -/
theorem _root_.LinearIsometryEquiv.isInnerStationary_zpow_apply (U : H ≃ₗᵢ[𝕜] H) (x : H) :
    IsInnerStationary 𝕜 fun t : ℤ ↦ (U ^ t) x :=
  isInnerStationary_iff.mpr fun s t ↦ by
    have hst : U ^ t = U ^ s * U ^ (t - s) := by rw [← zpow_add, add_sub_cancel]
    simp [hst, LinearIsometryEquiv.inner_map_map]

/-- The complex lag function of a stationary family is positive definite. -/
theorem IsInnerStationary.isPositiveDefiniteSub {G : Type*} [AddCommGroup G]
    [InnerProductSpace ℂ H] {X : G → H}
    (h : IsInnerStationary ℂ X) : IsPositiveDefiniteSub (fun t ↦ ⟪X 0, X t⟫_ℂ) := by
  -- The subtraction convention for positive definiteness reverses the two Gram indices.
  have heq : (Matrix.of fun i j : G ↦ ⟪X 0, X (id j - id i)⟫_ℂ).transpose =
      fun a b : G ↦ ⟪X 0, X (a - b)⟫_ℂ := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, id_eq]
  apply isPositiveDefiniteSub_iff_posSemidef.mpr
  rw [← heq]
  exact (h.posSemidef id).transpose

/-- All observations of a stationary family have the same norm. -/
theorem IsInnerStationary.norm_apply_eq (h : IsInnerStationary 𝕜 X) (t : G) : ‖X t‖ = ‖X 0‖ := by
  rw [@norm_eq_sqrt_re_inner 𝕜, h t t, sub_self, ← @norm_eq_sqrt_re_inner 𝕜]

/-- In a stationary family the distance between two observations depends only on the
difference of their indices. -/
theorem IsInnerStationary.norm_sub_eq (h : IsInnerStationary 𝕜 X) (s t : G) :
    ‖X t - X s‖ = ‖X (t - s) - X 0‖ := by
  rw [norm_sub_rev, norm_sub_rev (X (t - s))]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [@norm_sub_sq 𝕜, @norm_sub_sq 𝕜, h s t, h.norm_apply_eq s, h.norm_apply_eq t,
    h.norm_apply_eq (t - s)]

/-- A stationary family indexed by a group with separately continuous addition that is
continuous at `0` is continuous everywhere: this is how mean-square continuity at the origin
propagates. Only continuity of the right translations is used. -/
theorem IsInnerStationary.continuous_of_continuousAt_zero [TopologicalSpace G]
    [SeparatelyContinuousAdd G] (h : IsInnerStationary 𝕜 X) (hc : ContinuousAt X 0) :
    Continuous X := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [h.norm_sub_eq t]
  have h0 : Tendsto (fun u => ‖X u - X 0‖) (𝓝 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hc
  have ht : Tendsto (fun u => u - t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using (continuous_add_const (-t)).tendsto t
  exact h0.comp ht

end TauCeti
