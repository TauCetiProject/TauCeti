/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Solvability
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Exponential weights with a linear exponent, and the excluded quadratic exponent

On `ℝⁿ = EuclideanSpace ℝ ι`, the weighted parabolic theory
(`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_mul`) solves `P u = F`, `u(·, 0) = G` in the
class `u / w ∈ C_b^{2+α,1+α/2}` for a weight `w = exp ℓ` whose logarithm `ℓ` may be unbounded
but has bounded `α`-Hölder first and second derivatives. Writing `u = w v` turns
`P u = ∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u` into the operator `P_w` with the same principal
coefficients `aⁱʲ` and the lower-order coefficients

* `b_wⁱ = bⁱ + ∑ⱼ (aⁱʲ + aʲⁱ) ∂ⱼℓ`,
* `c_w = c + ∑ᵢⱼ aⁱʲ (∂ᵢ∂ⱼℓ + ∂ᵢℓ ∂ⱼℓ) + ∑ᵢ bⁱ ∂ᵢℓ`.

This file treats a linear and a quadratic exponent: the first is admissible and reduces to the
unweighted theory, the second is not.

**A linear exponent.** For `ℓ(x) = ⟪ν, x⟫` the first derivatives are the constants `νⱼ` and the
second derivatives vanish, so the weight `exp ⟪ν, x⟫`, which grows exponentially in the direction
`ν`, is admissible. Conjugation adds a constant multiple of `ν` to the drift and a constant to the
potential. A parabolic operator with constant coefficients `A`, `B`, `C` conjugates to the one with
constant coefficients `A`, `B + (A + Aᵀ) ν` and `C + νᵀ A ν + ⟪B, ν⟫`
(`TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff_const`,
`TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff_const`). On the line with
`ν = 1`, that is for `w = eˣ`, the drift becomes `b + 2a` and the potential `c + a + b`; for the
heat operator `∂ₜ - Δ` the conjugated operator is `∂ₜ - Δ - 2 ν · ∇ - ‖ν‖²`. So the Cauchy problem
with data growing like `exp ⟪ν, x⟫` is solved by the unweighted theory for the conjugated
operator: `u = exp ⟪ν, x⟫ v` solves it exactly when `v` is given by the inverse of the initial-data
isomorphism of the conjugated operator
(`TauCeti.ParabolicC2HolderSpace.eq_euclideanInitialDataCLE_symm_iff_exp_inner_mul`). The Cauchy
problem and the terminal-value problem each have exactly one solution in the weighted class
(`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_inner_mul`,
`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_inner_mul_backward`).

**A quadratic exponent is excluded.** For `ℓ(x) = ‖x‖²`, so `w = exp ‖x‖²`, the first derivatives
`∂ᵢℓ = 2 xᵢ` are unbounded, so no bounded Hölder fields represent them
(`TauCeti.ParabolicC2HolderSpace.not_exists_fderiv_norm_sq_eq`) and the weighted theory does not
apply. This is not an artefact of the hypotheses: the conjugated potential would be

`c_w = c + 2 ∑ᵢ aⁱⁱ + 4 ⟪x, a x⟫ + 2 ⟪b, x⟫ ≥ 4 λ ‖x‖² - 2 ‖b‖ ‖x‖ - ‖c‖`,

which is unbounded above for uniformly elliptic `a` and bounded `b`, `c`
(`TauCeti.ParabolicC2HolderSpace.not_bddAbove_range_add_sum_mul_fderiv_norm_sq`). So `P_w` has no
zeroth-order coefficient in `C_b^{α,α/2}`, and the estimates of the weighted theory, whose
constants depend on a bound for it, do not transport.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Chapter 2 (the substitution
  `u = w v` by a positive weight).
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime Real
open scoped NNReal InnerProductSpace

variable {α : ℝ≥0} {T : ℝ≥0} {ι : Type*} [Fintype ι]

/-! ### A linear exponent -/

section Linear

variable {t₀ t₁ : ℝ}

/-- **Conjugating constant coefficients by `exp ⟪ν, x⟫`: the drift.** For constant coefficients
`aⁱʲ = A i j`, `bⁱ = B i` and the linear exponent with gradient `ν`, the conjugated first-order
coefficient is the constant `bⁱ + ∑ⱼ (aⁱʲ + aʲⁱ) νⱼ`. On the line with `ν = 1` it is `b + 2a`. -/
@[simp]
theorem euclideanWeightedFirstOrderCoeff_const (A : Matrix ι ι ℝ) (B ν : EuclideanSpace ℝ ι)
    (i : ι) :
    euclideanWeightedFirstOrderCoeff (α := α) (t₀ := t₀) (t₁ := t₁)
        (fun i j ↦ HolderSpace.const (A i j))
        (fun i ↦ HolderSpace.const (B i)) (fun j ↦ HolderSpace.const (ν j)) i =
      HolderSpace.const (B i + ∑ j, (A i j + A j i) * ν j) :=
  HolderSpace.ext fun p ↦ by simp

/-- **Conjugating constant coefficients by `exp ⟪ν, x⟫`: the potential.** For constant
coefficients `aⁱʲ = A i j`, `bⁱ = B i`, `c = C` and the linear exponent with gradient `ν`, whose
second derivatives vanish, the conjugated zeroth-order coefficient is the constant
`c + ∑ᵢⱼ aⁱʲ νᵢ νⱼ + ∑ᵢ bⁱ νᵢ`. On the line with `ν = 1` it is `c + a + b`. -/
@[simp]
theorem euclideanWeightedZerothOrderCoeff_const (A : Matrix ι ι ℝ) (B ν : EuclideanSpace ℝ ι)
    (C : ℝ) :
    euclideanWeightedZerothOrderCoeff (α := α) (t₀ := t₀) (t₁ := t₁)
        (fun i j ↦ HolderSpace.const (A i j))
        (fun i ↦ HolderSpace.const (B i)) (HolderSpace.const C) (fun j ↦ HolderSpace.const (ν j))
        0 =
      HolderSpace.const (C + ∑ i, ∑ j, A i j * (ν i * ν j) + ∑ i, B i * ν i) :=
  HolderSpace.ext fun p ↦ by simp

variable [DecidableEq ι]

/-- The partial derivatives `∂ᵢ ⟪ν, x⟫ = νᵢ` of the linear exponent, as constant Hölder
fields. -/
private theorem fderiv_inner_apply_single_eq_const (ν : EuclideanSpace ℝ ι) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ ⟪ν, y⟫_ℝ) x (EuclideanSpace.single i 1) =
      HolderSpace.const (α := α) (ν i) x := by
  rw [show (fun y ↦ ⟪ν, y⟫_ℝ) = ⇑(innerSL ℝ ν) from rfl, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- The second partial derivatives of the linear exponent vanish. -/
private theorem fderiv_fderiv_inner_apply_single_eq_zero (ν : EuclideanSpace ℝ ι) (i j : ι)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ fun y ↦ ⟪ν, y⟫_ℝ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = (0 : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ) i j x := by
  have h : fderiv ℝ (fun y ↦ ⟪ν, y⟫_ℝ) = fun _ ↦ innerSL ℝ ν :=
    funext fun _ ↦ (innerSL ℝ ν).fderiv
  simp [h]

/-- **The Cauchy problem with the weight `exp ⟪ν, x⟫`.** Let `v ∈ C_b^{2+α,1+α/2}` and
`u = exp ⟪ν, x⟫ v`, and let `f ∈ C_b^{α,α/2}` and `g ∈ C_b^{2,α}`. Then `u` is a classical solution
of `P u = exp ⟪ν, x⟫ f`, `u(·, 0) = exp ⟪ν, x⟫ g` if and only if `v` is the solution of the
Cauchy problem with data `(f, g)` for the operator with the same principal coefficients `aⁱʲ`,
the drift `bⁱ + ∑ⱼ (aⁱʲ + aʲⁱ) νⱼ` and the potential `c + ∑ᵢⱼ aⁱʲ νᵢ νⱼ + ∑ᵢ bⁱ νᵢ`. -/
theorem eq_euclideanInitialDataCLE_symm_iff_exp_inner_mul (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : (0 : ℝ) < T) {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ν : EuclideanSpace ℝ ι) (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT)
    {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu : ∀ y (s : Icc (0 : ℝ) T), u y s = exp ⟪ν, y⟫_ℝ * v (slabMk y s))
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    v = (euclideanInitialDataCLE hα₀ hα₁ hT a
        (euclideanWeightedFirstOrderCoeff a b fun j ↦ HolderSpace.const (ν j))
        (euclideanWeightedZerothOrderCoeff a b c (fun j ↦ HolderSpace.const (ν j)) 0) ha).symm
        (f, g) ↔
      (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
        (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
          c (slabMk x t) * u x t) = exp ⟪ν, x⟫_ℝ * f (slabMk x t)) ∧
        ∀ x, u x 0 = exp ⟪ν, x⟫_ℝ * g x :=
  eq_euclideanInitialDataCLE_symm_iff_exp_mul (ℓ := fun y ↦ ⟪ν, y⟫_ℝ) hα₀ hα₁ hT b c ha
    ((innerSL ℝ ν).contDiff.of_le le_top) (fderiv_inner_apply_single_eq_const ν)
    (fderiv_fderiv_inner_apply_single_eq_zero ν) v hu f g

/-- **Unique solvability of the Cauchy problem with the weight `exp ⟪ν, x⟫`.** For uniformly
elliptic `a` and data `f ∈ C_b^{α,α/2}`, `g ∈ C_b^{2,α}`, there is exactly one
`v ∈ C_b^{2+α,1+α/2}` such that `u = exp ⟪ν, x⟫ v` is a classical solution of
`P u = exp ⟪ν, x⟫ f`, `u(·, 0) = exp ⟪ν, x⟫ g`. The solution and the data may grow like
`exp ⟪ν, x⟫` in the direction `ν`. -/
theorem existsUnique_exp_inner_mul (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ν : EuclideanSpace ℝ ι) (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    ∃! v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ u : EuclideanSpace ℝ ι → ℝ → ℝ,
        (∀ y (s : Icc (0 : ℝ) T), u y s = exp ⟪ν, y⟫_ℝ * v (slabMk y s)) →
        (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t -
          (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
            c (slabMk x t) * u x t) = exp ⟪ν, x⟫_ℝ * f (slabMk x t)) ∧
          ∀ x, u x 0 = exp ⟪ν, x⟫_ℝ * g x :=
  existsUnique_exp_mul (ℓ := fun y ↦ ⟪ν, y⟫_ℝ) hα₀ hα₁ hT b c ha
    ((innerSL ℝ ν).contDiff.of_le le_top) (fderiv_inner_apply_single_eq_const ν)
    (fderiv_fderiv_inner_apply_single_eq_zero ν) f g

/-- **Unique solvability of the terminal-value problem with the weight `exp ⟪ν, x⟫`.** For
uniformly elliptic `a` and data `f ∈ C_b^{α,α/2}`, `g ∈ C_b^{2,α}`, there is exactly one
`v ∈ C_b^{2+α,1+α/2}` such that `u = exp ⟪ν, x⟫ v` is a classical solution of
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = exp ⟪ν, x⟫ f`, `u(·, T) = exp ⟪ν, x⟫ g`. -/
theorem existsUnique_exp_inner_mul_backward (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ν : EuclideanSpace ℝ ι) (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    ∃! v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ u : EuclideanSpace ℝ ι → ℝ → ℝ,
        (∀ y (s : Icc (0 : ℝ) T), u y s = exp ⟪ν, y⟫_ℝ * v (slabMk y s)) →
        (∀ (x : EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) T), derivWithin (u x) (Icc 0 T) t +
          (∑ i, ∑ j, a i j (slabMk x t) * fderiv ℝ (fderiv ℝ fun y ↦ u y t) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            ∑ i, b i (slabMk x t) * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) +
            c (slabMk x t) * u x t) = exp ⟪ν, x⟫_ℝ * f (slabMk x t)) ∧
          ∀ x, u x T = exp ⟪ν, x⟫_ℝ * g x :=
  existsUnique_exp_mul_backward (ℓ := fun y ↦ ⟪ν, y⟫_ℝ) hα₀ hα₁ hT b c ha
    ((innerSL ℝ ν).contDiff.of_le le_top) (fderiv_inner_apply_single_eq_const ν)
    (fderiv_fderiv_inner_apply_single_eq_zero ν) f g

end Linear

/-! ### The quadratic exponent is excluded -/

section Quadratic

variable [DecidableEq ι] [Nonempty ι]

/-- **The quadratic exponent has unbounded derivatives.** No bounded `α`-Hölder fields represent
the partial derivatives `2 xᵢ` of `x ↦ ‖x‖²`, so the weight `exp ‖x‖²` is not admissible in the
weighted theory (`TauCeti.ParabolicC2HolderSpace.existsUnique_exp_mul`). -/
theorem not_exists_fderiv_norm_sq_eq :
    ¬∃ dℓ : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ, ∀ i x,
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x (EuclideanSpace.single i 1) = dℓ i x := by
  rintro ⟨dℓ, h⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hle := HolderSpace.abs_apply_le_norm (dℓ i) (EuclideanSpace.single i (‖dℓ i‖ + 1))
  rw [← h, fderiv_norm_sq_apply] at hle
  simp [EuclideanSpace.inner_single_right] at hle
  linarith [norm_nonneg (dℓ i), le_abs_self (2 * ‖dℓ i‖ + 2)]

/-- **The quadratic exponent would give an unbounded potential.** For `ℓ(x) = ‖x‖²`, uniformly
elliptic `a` and bounded `b`, `c`, the conjugated zeroth-order coefficient
`c + ∑ᵢⱼ aⁱʲ (∂ᵢ∂ⱼℓ + ∂ᵢℓ ∂ⱼℓ) + ∑ᵢ bⁱ ∂ᵢℓ = c + 2 ∑ᵢ aⁱⁱ + 4 ⟪x, a x⟫ + 2 ⟪b, x⟫` of the operator
conjugated by `exp ‖x‖²` is unbounded above on every slab: it grows like `4 λ ‖x‖²`. -/
theorem not_bddAbove_range_add_sum_mul_fderiv_norm_sq {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ¬BddAbove (range fun p : slab (E := EuclideanSpace ℝ ι) t₀ t₁ ↦
      c p + ∑ i, ∑ j, a i j p *
          (fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (p : ParabolicSpaceTime _).space
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (p : ParabolicSpaceTime _).space
                (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (p : ParabolicSpaceTime _).space
                (EuclideanSpace.single j 1)) +
        ∑ i, b i p * fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
          (p : ParabolicSpaceTime _).space (EuclideanSpace.single i 1)) := by
  rintro ⟨M, hM⟩
  obtain ⟨lam, hlam, ha⟩ := ha
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set B := ‖b i₀‖
  set s : ℝ := max 1 ((|M| + ‖c‖ + 2 * B + 1) / (4 * lam))
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs : |M| + ‖c‖ + 2 * B + 1 ≤ 4 * lam * s := by
    rw [← div_le_iff₀' (by positivity)]
    exact le_max_right _ _
  obtain ⟨p, hp⟩ : ∃ p : slab (E := EuclideanSpace ℝ ι) t₀ t₁,
      (p : ParabolicSpaceTime _).space = EuclideanSpace.single i₀ s :=
    ⟨slabMk _ ⟨t₀, left_mem_Icc.2 ht⟩, space_slabMk _ _⟩
  -- At `x = s eᵢ₀` the coefficient is `c + 2 ∑ᵢ aⁱⁱ + 4 s² aⁱ⁰ⁱ⁰ + 2 s bⁱ⁰`.
  have hval := hM (mem_range_self p)
  simp only [hp, TauCeti.fderiv_fderiv_norm_sq_apply, EuclideanSpace.inner_single_right,
    PiLp.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero,
    fderiv_norm_sq_apply, _root_.smul_apply, coe_innerSL_apply, conj_trivial, one_mul, smul_ite,
    nsmul_eq_mul, Nat.cast_ofNat, ite_mul, zero_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  -- The diagonal entries of `a` are at least `λ`.
  have hle (i : ι) : lam ≤ a i i p := by
    simpa [Matrix.toQuadraticForm'_single] using ha p (EuclideanSpace.single i 1)
  have hdiag : 0 ≤ ∑ i, a i i p * 2 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hlam.le.trans (hle i)) zero_le_two
  have ha₀ : lam * (2 * s * (2 * s)) ≤ a i₀ i₀ p * (2 * s * (2 * s)) :=
    mul_le_mul_of_nonneg_right (hle i₀) (by positivity)
  have hb : -B * (2 * s) ≤ b i₀ p * (2 * s) :=
    mul_le_mul_of_nonneg_right (neg_le_of_abs_le (HolderSpace.abs_apply_le_norm _ _))
      (by positivity)
  have hc : -‖c‖ ≤ c p := neg_le_of_abs_le (HolderSpace.abs_apply_le_norm _ _)
  -- `4 λ s² ≥ s (|M| + ‖c‖ + 2 B + 1) ≥ |M| + ‖c‖ + 1 + 2 B s`, since `s ≥ 1`.
  have h₁ : s * (|M| + ‖c‖ + 2 * B + 1) ≤ s * (4 * lam * s) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h₂ : |M| + ‖c‖ + 1 ≤ s * (|M| + ‖c‖ + 1) := le_mul_of_one_le_left (by positivity) hs1
  linarith [le_abs_self M]

end Quadratic

end TauCeti.ParabolicC2HolderSpace
