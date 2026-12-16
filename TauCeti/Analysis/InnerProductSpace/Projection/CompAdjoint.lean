/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Splitting `B B†` along a subspace

Let `A` and `B` be linear maps between finite-dimensional inner product spaces that agree on a
subspace `L`, and let `P_L` be the orthogonal projection onto `L`. Then `B = A P_L + C` with
`C = B - A P_L`, and `C` vanishes on `L`, so the cross terms of `B B†` vanish:
`B B† = (A P_L) (A P_L)† + C C†`. The second summand is zero exactly when `C = 0`, that is when
`B = A P_L`.

In statistics, `B B†` is the covariance operator of `B ε` for white noise `ε` of unit variance,
and this splitting is the operator form of the Gauss–Markov theorem
(`TauCeti.IsCenteredWithCovariance.comp_of_eqOn`).

## Main results

* `Set.EqOn.comp_adjoint_eq_add`: the splitting of `B B†`.
* `Set.EqOn.comp_adjoint_eq_iff`: `B B† = (A P_L) (A P_L)†` exactly when `B = A P_L`.
-/

public section

namespace Set.EqOn

variable {𝕜 F G : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

open LinearMap

/-- If the linear maps `A` and `B` agree on the subspace `L`, then
`B B† = (A P_L) (A P_L)† + (B - A P_L) (B - A P_L)†`. -/
theorem comp_adjoint_eq_add {A B : F →ₗ[𝕜] G} {L : Submodule 𝕜 F} (hAB : Set.EqOn B A L) :
    B ∘ₗ B.adjoint =
      (A ∘ₗ L.starProjection.toLinearMap) ∘ₗ (A ∘ₗ L.starProjection.toLinearMap).adjoint +
        (B - A ∘ₗ L.starProjection.toLinearMap) ∘ₗ
          (B - A ∘ₗ L.starProjection.toLinearMap).adjoint := by
  set p : F →ₗ[𝕜] F := L.starProjection.toLinearMap
  have hpp : p ∘ₗ p = p := L.starProjection_toLinearMap_comp_self
  have hpa : p.adjoint = p := L.starProjection_isSymmetric.adjoint_eq
  have hBp : B ∘ₗ p = A ∘ₗ p :=
    LinearMap.ext fun x ↦ hAB (L.starProjection_apply_mem x)
  -- The cross terms vanish: `B p B† = A p A† = A p B† = B p A†`.
  have hpB : p ∘ₗ B.adjoint = p ∘ₗ A.adjoint := by
    simpa only [adjoint_comp, hpa] using congrArg LinearMap.adjoint hBp
  have h₁ : A ∘ₗ p ∘ₗ p ∘ₗ A.adjoint = A ∘ₗ p ∘ₗ A.adjoint := by
    rw [← comp_assoc A.adjoint p p, hpp]
  have h₂ : B ∘ₗ p ∘ₗ A.adjoint = A ∘ₗ p ∘ₗ A.adjoint := by
    rw [← comp_assoc, hBp, comp_assoc]
  simp only [map_sub, adjoint_comp, hpa, comp_sub, sub_comp, comp_assoc, hpB, h₁, h₂]
  abel

/-- If the linear maps `A` and `B` agree on the subspace `L`, then `B B† = (A P_L) (A P_L)†`
exactly when `B = A P_L`. -/
theorem comp_adjoint_eq_iff {A B : F →ₗ[𝕜] G} {L : Submodule 𝕜 F} (hAB : Set.EqOn B A L) :
    B ∘ₗ B.adjoint =
        (A ∘ₗ L.starProjection.toLinearMap) ∘ₗ (A ∘ₗ L.starProjection.toLinearMap).adjoint ↔
      B = A ∘ₗ L.starProjection.toLinearMap := by
  rw [hAB.comp_adjoint_eq_add, add_eq_left, ← sub_eq_zero (a := B)]
  set C := B - A ∘ₗ L.starProjection.toLinearMap
  refine ⟨fun hC ↦ ?_, fun hC ↦ by rw [hC, zero_comp]⟩
  -- `C C† = 0` forces `‖C† x‖² = ⟪x, C C† x⟫ = 0`, so `C† = 0` and `C = 0`.
  have hC' : C.adjoint = 0 := LinearMap.ext fun x ↦ inner_self_eq_zero.1 <| by
    rw [adjoint_inner_left, ← comp_apply, hC, LinearMap.zero_apply, inner_zero_right]
  rw [← adjoint_adjoint C, hC', map_zero]

end Set.EqOn
