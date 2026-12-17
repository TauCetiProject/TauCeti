/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Normed.Lp.PiLp.Expansion

/-!
# Coordinate pullback of metric coefficients

`TauCeti.coordinatePullback` contracts a coefficient field with two copies of the derivative.
It respects composition at points of differentiability (`TauCeti.coordinatePullback_comp`).
-/

public noncomputable section

namespace TauCeti

variable {n : ℕ}

/-- **Coordinate pullback of metric coefficients.** Pulling back coordinate metric coefficients
`g` along a map `ψ : ℝⁿ → ℝⁿ` produces
`(ψ^* g)_ij(x) = Σ_{k, l} g_{kl}(ψ x) (Dψ(x) eᵢ)_k (Dψ(x) eⱼ)_l`. -/
def coordinatePullback (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  ∑ k, ∑ l, g (ψ x) k l *
    fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
    fderiv ℝ ψ x (EuclideanSpace.single j 1) l

/-- Unfolding lemma for `TauCeti.coordinatePullback`. -/
theorem coordinatePullback_apply (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    coordinatePullback ψ g x i j =
      ∑ k, ∑ l, g (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l :=
  (rfl)

/-- Pulling back metric coefficients along the identity map leaves them unchanged. -/
@[simp]
theorem coordinatePullback_id (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) :
    coordinatePullback id g = g := by
  ext x i j
  simp [coordinatePullback_apply, fderiv_id, PiLp.single_apply, eq_comm]

/-- Pulling back metric coefficients along a translation `y ↦ y + c` translates their argument. -/
@[simp]
theorem _root_.EuclideanSpace.coordinatePullback_add_right (c : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordinatePullback (fun y ↦ y + c) g x = g (x + c) := by
  ext i j
  have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y + c) x =
      ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id x).add_const c).fderiv
  simp [coordinatePullback_apply, hd, PiLp.single_apply, eq_comm]

/-- Pulling back metric coefficients along a continuous linear map `L` evaluates `g` at `L x`
and contracts with `L (eᵢ)` and `L (eⱼ)`. -/
theorem _root_.ContinuousLinearMap.coordinatePullback_apply
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    coordinatePullback L g x i j =
      ∑ k, ∑ l, g (L x) k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l := by
  simp [TauCeti.coordinatePullback_apply, ContinuousLinearMap.fderiv]

/-- Pulling back metric coefficients along a linear isometric equivalence `A` evaluates `g` at
`A x` and contracts with `A (eᵢ)` and `A (eⱼ)`. -/
theorem _root_.LinearIsometryEquiv.coordinatePullback_apply
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    coordinatePullback A g x i j =
      ∑ k, ∑ l, g (A x) k l * A (EuclideanSpace.single i 1) k *
        A (EuclideanSpace.single j 1) l :=
  A.toContinuousLinearMap.coordinatePullback_apply g x i j

/-- **Functoriality of coordinate pullback.** At any point `x` where `ψ₁` is differentiable and
`ψ₂` is differentiable at `ψ₁ x`, pulling back along `ψ₂ ∘ ψ₁` equals pulling back first along
`ψ₂` and then along `ψ₁`. -/
theorem coordinatePullback_comp
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ (ψ₁ x)) :
    coordinatePullback (ψ₂ ∘ ψ₁) g x = coordinatePullback ψ₁ (coordinatePullback ψ₂ g) x := by
  ext i j
  simp only [coordinatePullback_apply, Function.comp_apply, fderiv_comp x hψ₂ hψ₁,
    ContinuousLinearMap.comp_apply]
  exact (fderiv ℝ ψ₂ (ψ₁ x)).toLinearMap.sum_mul_apply_mul_apply (g (ψ₂ (ψ₁ x)))
    (fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)) (fderiv ℝ ψ₁ x (EuclideanSpace.single j 1))

end TauCeti
