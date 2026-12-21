/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Normed.Lp.PiLp.Expansion

/-!
# Coordinate pullback of metric coefficients

For a map `ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` and a coordinate field of bilinear forms
`g : EuclideanSpace ℝ κ → κ → κ → ℝ` (for instance the matrix of Riemannian metric coefficients),
`TauCeti.coordinatePullback ψ g` is the pulled-back coefficient field
`(ψ^* g)_ij(x) = Σ_{k, l} g_{kl}(ψ x) (Dψ(x) eᵢ)_k (Dψ(x) eⱼ)_l`.

## Main definitions

* `TauCeti.coordinatePullback`: the coordinate pullback of metric coefficients along a map
  between Euclidean spaces.

## Main results

* `TauCeti.coordinatePullback_apply`: entrywise unfolding formula.
* `TauCeti.coordinatePullback_id`: pulling back along the identity leaves coefficients unchanged.
* `TauCeti.coordinatePullback_comp`: functoriality at points of differentiability.
* `ContinuousLinearMap.coordinatePullback_apply`: pullback along a continuous linear map.
* `TauCeti.coordinatePullback_zero`, `TauCeti.coordinatePullback_add`,
  `TauCeti.coordinatePullback_smul`: linearity in the coefficient field.

The `coordinatePullback` core is adapted from https://github.com/TauCetiProject/TauCeti/pull/59837
(generalized here to non-square `ι → κ` without `[Fintype ι]` or `[DecidableEq κ]`).
-/

public noncomputable section

namespace TauCeti

variable {ι κ μ : Type*} [DecidableEq ι] [Fintype κ]

/-- **Coordinate pullback of metric coefficients.** Pulling back coordinate metric coefficients
`g` along a map `ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` produces
`(ψ^* g)_ij(x) = Σ_{k, l} g_{kl}(ψ x) (Dψ(x) eᵢ)_k (Dψ(x) eⱼ)_l`. -/
def coordinatePullback (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → κ → κ → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  ∑ k, ∑ l, g (ψ x) k l *
    fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
    fderiv ℝ ψ x (EuclideanSpace.single j 1) l

/-- Unfolding lemma for `TauCeti.coordinatePullback`. -/
theorem coordinatePullback_apply (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → κ → κ → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    coordinatePullback ψ g x i j =
      ∑ k, ∑ l, g (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l :=
  (rfl)

omit [Fintype κ] in
/-- Pulling back metric coefficients along the identity map leaves them unchanged. -/
@[simp]
theorem coordinatePullback_id [Fintype ι] (g : EuclideanSpace ℝ ι → ι → ι → ℝ) :
    coordinatePullback id g = g := by
  ext x i j
  simp [coordinatePullback_apply, fderiv_id, PiLp.single_apply, eq_comm]

/-- Pulling back metric coefficients along a continuous linear map `L` evaluates `g` at `L x`
and contracts with `L (eᵢ)` and `L (eⱼ)`. -/
theorem _root_.ContinuousLinearMap.coordinatePullback_apply [Finite ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → κ → κ → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    coordinatePullback L g x i j =
      ∑ k, ∑ l, g (L x) k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l := by
  have := Fintype.ofFinite ι
  simp [TauCeti.coordinatePullback_apply, ContinuousLinearMap.fderiv]

/-- **Functoriality of coordinate pullback.** At any point `x` where `ψ₁` is differentiable and
`ψ₂` is differentiable at `ψ₁ x`, pulling back along `ψ₂ ∘ ψ₁` equals pulling back first along
`ψ₂` and then along `ψ₁`. -/
theorem coordinatePullback_comp [Finite ι] [DecidableEq κ] [Fintype μ]
    {ψ₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {ψ₂ : EuclideanSpace ℝ κ → EuclideanSpace ℝ μ}
    (g : EuclideanSpace ℝ μ → μ → μ → ℝ) {x : EuclideanSpace ℝ ι}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ (ψ₁ x)) :
    coordinatePullback (ψ₂ ∘ ψ₁) g x = coordinatePullback ψ₁ (coordinatePullback ψ₂ g) x := by
  have := Fintype.ofFinite ι
  ext i j
  simp only [coordinatePullback_apply, Function.comp_apply, fderiv_comp x hψ₂ hψ₁,
    ContinuousLinearMap.comp_apply]
  exact (fderiv ℝ ψ₂ (ψ₁ x)).toLinearMap.sum_mul_apply_mul_apply (g (ψ₂ (ψ₁ x)))
    (fderiv ℝ ψ₁ x (EuclideanSpace.single i 1)) (fderiv ℝ ψ₁ x (EuclideanSpace.single j 1))

section

variable (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
  (g h : EuclideanSpace ℝ κ → κ → κ → ℝ)

/-- Pullback preserves the zero field. -/
@[simp]
theorem coordinatePullback_zero : coordinatePullback ψ 0 = 0 := by
  ext x i j
  simp [coordinatePullback_apply]

/-- Pullback distributes over addition of coefficient fields. -/
@[simp]
theorem coordinatePullback_add :
    coordinatePullback ψ (g + h) = coordinatePullback ψ g + coordinatePullback ψ h := by
  ext x i j
  simp [coordinatePullback_apply, add_mul, Finset.sum_add_distrib]

/-- Pullback commutes with constant scalar multiplication. -/
@[simp]
theorem coordinatePullback_smul (a : ℝ) :
    coordinatePullback ψ (a • g) = a • coordinatePullback ψ g := by
  ext x i j
  simp [coordinatePullback_apply, mul_assoc, Finset.mul_sum]

end

end TauCeti
