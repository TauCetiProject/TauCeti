/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

/-!
# The exponential of a quotient of a vector space by a discrete subgroup

Let `L` be a discrete subgroup of a real normed space `E`. The quotient `E / L` is an additive Lie
group modelled on `E` (`AddSubgroup.instLieAddGroupDiscreteQuotient`), and the projection
`E → E / L` has the identity as derivative (`AddSubgroup.hasMFDerivAt_quotientMk`). Written
multiplicatively, `Multiplicative (E / L)` is a Lie group whose Lie algebra, its tangent space at
the identity, is `E`. For a full lattice `L` this is a torus, for instance the torus `V / 2π i(N)`
acting on a symplectic toric manifold.

This file computes its exponential: `exp ξ = [ξ]` (`AddSubgroup.mulInvariantExp_quotient`). Every
left translation has the identity as derivative (`AddSubgroup.mfderiv_mul_left_quotient_apply`),
so the left-invariant vector field of `ξ` is the constant field `ξ`, and `t ↦ [t ξ]` is its integral
curve through the identity. In particular the kernel of the exponential is `L` itself.
-/

public section

open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace AddSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : AddSubgroup E)
  [DiscreteTopology L]

/-- **Left translations of `E / L` have the identity as derivative.** The derivative at the
identity of left translation by any `g ∈ E / L` is the identity of `E`. -/
theorem mfderiv_mul_left_quotient_apply (g : Multiplicative (E ⧸ L)) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1 v = v := by
  -- On the cover `E`, left translation by `[a]` is the translation `v ↦ a + v`, and the
  -- projection `E → E / L` has the identity as derivative.
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective g.toAdd
  set q : E → Multiplicative (E ⧸ L) := fun v ↦ Multiplicative.ofAdd (v : E ⧸ L)
  have hq (x : E) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) q x (ContinuousLinearMap.id ℝ E) :=
    L.hasMFDerivAt_quotientMk x
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp)
  -- On the cover, left translation by `g = [a]` is the translation by `a`.
  have hcomp : (g * ·) ∘ q = q ∘ (a + ·) := funext fun v ↦ by
    simp only [Function.comp_apply, q]
    rw [← ofAdd_toAdd g, ← ha, ← ofAdd_add, QuotientAddGroup.mk_add]
  have h₁ := mfderiv_comp_of_eq (x := (0 : E)) hL (hq 0).mdifferentiableAt (by simp [q])
  have h₂ := (hq (a + 0)).comp (0 : E) ((hasFDerivAt_id (0 : E)).const_add a).hasMFDerivAt
  rw [hcomp, h₂.mfderiv, (hq 0).mfderiv] at h₁
  exact (congrArg (fun T : E →L[ℝ] E ↦ T v) h₁).symm

variable [CompleteSpace E]

/-- **The exponential of `E / L` is the projection.** The exponential of the Lie group
`Multiplicative (E / L)`, whose Lie algebra is `E`, sends `ξ` to its class `[ξ]`. -/
@[simp]
theorem mulInvariantExp_quotient (ξ : E) :
    mulInvariantExp (I := 𝓘(ℝ, E)) (G := Multiplicative (E ⧸ L)) ξ =
      Multiplicative.ofAdd (ξ : E ⧸ L) := by
  set γ : ℝ → Multiplicative (E ⧸ L) := fun t ↦ Multiplicative.ofAdd ((t • ξ : E) : E ⧸ L)
  -- The curve `t ↦ [t ξ]` has constant velocity `ξ`, the left-invariant field of `ξ`.
  have hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) ξ) := fun t ↦ by
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ ↦ s • ξ) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight ξ) := by
      have h := ((hasDerivAt_id' t).smul_const ξ).hasFDerivAt.hasMFDerivAt
      rwa [one_smul, ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at h
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((QuotientAddGroup.mk : E → E ⧸ L) ∘ fun s : ℝ ↦ s • ξ)
        t ((ContinuousLinearMap.id ℝ E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight ξ)) :=
      (L.hasMFDerivAt_quotientMk (t • ξ)).comp t hd
    -- Both derivatives send `1` to `1 • ξ`: the left-invariant field of `ξ` at `γ t` is the
    -- derivative of left translation by `γ t` applied to `ξ`, which is `ξ`.
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact congrArg ((1 : ℝ) • ·) (L.mfderiv_mul_left_quotient_apply (γ t) ξ).symm
  have h := (existsUnique_isMIntegralCurve_mulInvariantVectorField (I := 𝓘(ℝ, E)) ξ 1).unique
    ⟨by simp [γ], hγ⟩ ⟨mulInvariantIntegralCurve_zero ξ 1,
      isMIntegralCurve_mulInvariantIntegralCurve ξ 1⟩
  refine (mulInvariantExp_eq_mulInvariantIntegralCurve (I := 𝓘(ℝ, E))
    (G := Multiplicative (E ⧸ L)) ξ).trans ?_
  rw [← h]
  simp [γ]

end AddSubgroup
