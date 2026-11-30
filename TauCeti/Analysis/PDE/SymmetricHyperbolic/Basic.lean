/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linear first-order systems, symmetric hyperbolicity and classical solutions

A linear first-order system on `ℝ × ℝⁿ` for an unknown `u` with values in `ℝᴺ` is given by
matrix-valued coefficients `A⁰`, `A¹, …, Aⁿ` and `B`; its left-hand side is

    L u = A⁰ ∂ₜu + ∑ⱼ Aʲ ∂ⱼu + B u,

with `∂ₜu (t, x) = deriv (fun s ↦ u s x) t` and `∂ⱼu (t, x) = fderiv ℝ (u t) x eⱼ`. Space is
`EuclideanSpace ℝ (Fin n)`, the unknown takes values in `Fin N → ℝ`, and matrices act by
`Matrix.mulVec`. The system is *symmetric hyperbolic with constant `λ > 0`* when `A⁰` and every
`Aʲ` are symmetric at every point and `λ |ξ|² ≤ ξ ⬝ᵥ A⁰ ξ`. A *classical solution* of `L u = F` on
`[0, T]` is a function `u` such that `uncurry u` is `C¹` on the closed slab `[0, T] × ℝⁿ` and the
equation holds on the open slab `(0, T) × ℝⁿ`; the initial value is not part of the predicate.

Mathlib has no default norm on matrices, so a matrix-valued function is differentiated entrywise,
through `Matrix.of.symm`: `matDt` and `matDx` are its entrywise time and space derivatives.

## Main definitions

* `TauCeti.SymmetricHyperbolic.matDt`, `TauCeti.SymmetricHyperbolic.matDx`: entrywise partial
  derivatives of a matrix-valued function on `ℝ × ℝⁿ`.
* `TauCeti.SymmetricHyperbolic.LinearSystem`: the coefficients `A0`, `A`, `B`.
* `TauCeti.SymmetricHyperbolic.LinearSystem.apply`: the left-hand side `L u`.
* `TauCeti.SymmetricHyperbolic.LinearSystem.IsSymmetricHyperbolic`: symmetric hyperbolicity with
  a constant `lam`.
* `TauCeti.SymmetricHyperbolic.LinearSystem.IsClassicalSolution`: classical solutions on
  `[0, T]`.

## Main results

* `LinearSystem.apply_add`, `LinearSystem.apply_sub` and `LinearSystem.apply_smul`: `L` is
  additive among functions differentiable in each variable, and homogeneous.
* `LinearSystem.IsClassicalSolution.sub`: the difference of two classical solutions with the same
  source is a classical solution with source `0`.
* `deriv_eq_fderiv_uncurry` and `fderiv_apply_eq_fderiv_uncurry`: where `uncurry u` is
  differentiable, `∂ₜu` and `∂ⱼu` are its derivative applied to `(1, 0)` and `(0, eⱼ)`.
* `LinearSystem.IsClassicalSolution.mono`: restriction to `[0, T']` for `T' ≤ T`.
* `LinearSystem.IsSymmetricHyperbolic.speed_bound`: bounds `|ξ ⬝ᵥ Aʲ ξ| ≤ M |ξ|²` give the
  propagation speed `√n M / λ`.

## References

* K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*, Comm. Pure Appl. Math.
  **7** (1954), 345--392, p. 348.
* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (a), p. 163.
-/

@[expose] public section

open Set Function Matrix

namespace TauCeti.SymmetricHyperbolic

variable {n N : ℕ}

/-- The entrywise time derivative of a matrix-valued function on `ℝ × ℝⁿ`. -/
noncomputable def matDt (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (deriv (fun s ↦ Matrix.of.symm (M s x)) t)

/-- The entrywise partial derivative in `xⱼ` of a matrix-valued function on `ℝ × ℝⁿ`. -/
noncomputable def matDx (M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (j : Fin n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (fderiv ℝ (fun y ↦ Matrix.of.symm (M t y)) x (EuclideanSpace.single j 1))

/-- A linear first-order system `A⁰ ∂ₜu + ∑ⱼ Aʲ ∂ⱼu + B u` on `ℝ × ℝⁿ` for an unknown in `ℝᴺ`.
The source term and the initial value are not part of the system. -/
structure LinearSystem (n N : ℕ) where
  /-- The coefficient of `∂ₜu`. -/
  A0 : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ
  /-- The coefficient of `∂ⱼu`. -/
  A : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ
  /-- The zeroth-order coefficient. -/
  B : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ

namespace LinearSystem

/-- The left-hand side `A⁰ ∂ₜu + ∑ⱼ Aʲ ∂ⱼu + B u` at `(t, x)`, with
`∂ₜu (t, x) = deriv (fun s ↦ u s x) t` and `∂ⱼu (t, x) = fderiv ℝ (u t) x eⱼ`. -/
noncomputable def apply (S : LinearSystem n N) (u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin N → ℝ :=
  S.A0 t x *ᵥ deriv (fun s ↦ u s x) t +
    (∑ j, S.A j t x *ᵥ fderiv ℝ (u t) x (EuclideanSpace.single j 1)) + S.B t x *ᵥ u t x

/-- **Symmetric hyperbolic with constant `lam`**: `lam > 0` and, at every point, `A⁰` and every
`Aʲ` are symmetric and `lam |ξ|² ≤ ξ ⬝ᵥ A⁰ ξ`. -/
def IsSymmetricHyperbolic (S : LinearSystem n N) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ t x, (S.A0 t x).IsSymm ∧ (∀ j, (S.A j t x).IsSymm) ∧
    ∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)

/-- **Classical solution on `[0, T]`**: `u` is `C¹` on the closed slab `[0, T] × ℝⁿ` and satisfies
`L u = F` on the open slab. The initial condition is stated separately. -/
def IsClassicalSolution (S : LinearSystem n N) (F : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ) : Prop :=
  ContDiffOn ℝ 1 (uncurry u) (Icc 0 T ×ˢ univ) ∧ ∀ t ∈ Ioo 0 T, ∀ x, S.apply u t x = F t x

variable {S : LinearSystem n N} {u v F G : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
  {t T : ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- The left-hand side is additive among functions differentiable in each variable. -/
theorem apply_add (hu₁ : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu₂ : DifferentiableAt ℝ (u t) x) (hv₁ : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hv₂ : DifferentiableAt ℝ (v t) x) :
    S.apply (u + v) t x = S.apply u t x + S.apply v t x := by
  have h₁ : deriv (fun s ↦ u s x + v s x) t = deriv (fun s ↦ u s x) t + deriv (fun s ↦ v s x) t :=
    deriv_add hu₁ hv₁
  have h₂ : fderiv ℝ (u t + v t) x = fderiv ℝ (u t) x + fderiv ℝ (v t) x := fderiv_add hu₂ hv₂
  simp only [apply, Pi.add_apply, h₁, h₂, _root_.add_apply, mulVec_add,
    Finset.sum_add_distrib]
  abel

/-- The left-hand side is homogeneous. -/
theorem apply_smul (c : ℝ) : S.apply (c • u) t x = c • S.apply u t x := by
  have h₁ : deriv (fun s ↦ c • u s x) t = c • deriv (fun s ↦ u s x) t :=
    deriv_const_smul_field c _
  have h₂ : fderiv ℝ (c • u t) x = c • fderiv ℝ (u t) x := by
    rw [fderiv_const_smul_field]
    rfl
  simp only [apply, Pi.smul_apply, h₁, h₂, _root_.smul_apply, mulVec_smul, Finset.smul_sum,
    smul_add]

/-- The left-hand side is additive on differences of functions differentiable in each variable. -/
theorem apply_sub (hu₁ : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu₂ : DifferentiableAt ℝ (u t) x) (hv₁ : DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hv₂ : DifferentiableAt ℝ (v t) x) :
    S.apply (u - v) t x = S.apply u t x - S.apply v t x := by
  have hneg : S.apply (-v) t x = -S.apply v t x := by
    simpa using apply_smul (S := S) (u := v) (t := t) (x := x) (-1)
  rw [sub_eq_add_neg, apply_add hu₁ hu₂ (by simpa using hv₁.neg) (by simpa using hv₂.neg), hneg,
    sub_eq_add_neg]

/-- Where `uncurry u` is differentiable, the time derivative `∂ₜu` is its derivative applied to
`(1, 0)`. -/
theorem deriv_eq_fderiv_uncurry (h : DifferentiableAt ℝ (uncurry u) (t, x)) :
    deriv (fun s ↦ u s x) t = fderiv ℝ (uncurry u) (t, x) (1, 0) := by
  have := (h.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  rw [show (fun s ↦ u s x) = uncurry u ∘ fun e ↦ (e, x) from rfl, this.deriv]
  simp

/-- Where `uncurry u` is differentiable, the spatial derivative `fderiv ℝ (u t) x w` is its
derivative applied to `(0, w)`. -/
theorem fderiv_apply_eq_fderiv_uncurry (h : DifferentiableAt ℝ (uncurry u) (t, x))
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (u t) x w = fderiv ℝ (uncurry u) (t, x) (0, w) := by
  have := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  rw [show u t = uncurry u ∘ fun y ↦ (t, y) from rfl, this.fderiv]
  simp

namespace IsClassicalSolution

/-- At a point of the open slab, a classical solution is differentiable in `(t, x)`. -/
theorem differentiableAt_uncurry (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (uncurry u) (t, x) :=
  (hu.1.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem)).differentiableAt
    one_ne_zero

/-- At a point of the open slab, a classical solution is differentiable in time. -/
theorem differentiableAt_time (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (fun s ↦ u s x) t :=
  show DifferentiableAt ℝ (uncurry u ∘ fun s ↦ (s, x)) t from
    (hu.differentiableAt_uncurry ht x).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))

/-- At a point of the open slab, a classical solution is differentiable in space. -/
theorem differentiableAt_space (hu : S.IsClassicalSolution F T u) (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (u t) x :=
  (hu.differentiableAt_uncurry ht x).comp x ((differentiableAt_const t).prodMk differentiableAt_id)

/-- The sum of classical solutions is a classical solution for the sum of the sources. -/
theorem add (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution G T v) :
    S.IsClassicalSolution (F + G) T (u + v) := by
  refine ⟨hu.1.add hv.1, fun t ht x ↦ ?_⟩
  rw [apply_add (hu.differentiableAt_time ht x) (hu.differentiableAt_space ht x)
    (hv.differentiableAt_time ht x) (hv.differentiableAt_space ht x), hu.2 t ht x, hv.2 t ht x]
  rfl

/-- The difference of classical solutions is a classical solution for the difference of the
sources. -/
theorem sub' (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution G T v) :
    S.IsClassicalSolution (F - G) T (u - v) := by
  refine ⟨hu.1.sub hv.1, fun t ht x ↦ ?_⟩
  rw [apply_sub (hu.differentiableAt_time ht x) (hu.differentiableAt_space ht x)
    (hv.differentiableAt_time ht x) (hv.differentiableAt_space ht x), hu.2 t ht x, hv.2 t ht x]
  rfl

/-- The difference of two classical solutions with the same source is a classical solution with
source `0`. -/
theorem sub (hu : S.IsClassicalSolution F T u) (hv : S.IsClassicalSolution F T v) :
    S.IsClassicalSolution 0 T (u - v) := by
  simpa using hu.sub' hv

/-- A multiple of a classical solution is a classical solution for the multiple of the source. -/
theorem smul (hu : S.IsClassicalSolution F T u) (c : ℝ) :
    S.IsClassicalSolution (c • F) T (c • u) := by
  refine ⟨hu.1.const_smul c, fun t ht x ↦ ?_⟩
  rw [apply_smul, hu.2 t ht x]
  rfl

/-- **Restriction.** A classical solution on `[0, T]` is one on `[0, T']` for `T' ≤ T`. -/
theorem mono (hu : S.IsClassicalSolution F T u) {T' : ℝ} (hT : T' ≤ T) :
    S.IsClassicalSolution F T' u :=
  ⟨hu.1.mono (prod_mono (Icc_subset_Icc_right hT) subset_rfl),
    fun t ht ↦ hu.2 t ⟨ht.1, ht.2.trans_le hT⟩⟩

end IsClassicalSolution

private theorem sum_abs_le_sqrt_card {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) :
    ∑ j, |w j| ≤ √n := by
  have hsq : (∑ j, |w j|) ^ 2 ≤ n * ∑ j, |w j| ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ |w j|)
  have hnorm : ∑ j, |w j| ^ 2 ≤ 1 := by
    have := EuclideanSpace.norm_eq w
    have h1 : √(∑ j, ‖w j‖ ^ 2) ≤ 1 := this ▸ hw
    rw [Real.sqrt_le_one] at h1
    simpa using h1
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **A propagation speed.** If the spatial coefficients satisfy `|ξ ⬝ᵥ Aʲ ξ| ≤ M |ξ|²`, a
symmetric hyperbolic system with constant `lam` has the speed `√n M / lam`: for every `ω` with
`‖ω‖ ≤ 1`, `|ξ ⬝ᵥ (∑ⱼ ωⱼ Aʲ) ξ| ≤ (√n M / lam) (ξ ⬝ᵥ A⁰ ξ)`. -/
theorem IsSymmetricHyperbolic.speed_bound {lam M : ℝ} (hS : S.IsSymmetricHyperbolic lam)
    (hM : ∀ j t x (ξ : Fin N → ℝ), |ξ ⬝ᵥ (S.A j t x *ᵥ ξ)| ≤ M * (ξ ⬝ᵥ ξ)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1)
    (ξ : Fin N → ℝ) :
    |ξ ⬝ᵥ ((∑ j, w j • S.A j t x) *ᵥ ξ)| ≤ √n * M / lam * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) := by
  obtain ⟨hlam, hS⟩ := hS
  have hA0 := (hS t x).2.2 ξ
  have hξξ : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
  have hexp : ξ ⬝ᵥ ((∑ j, w j • S.A j t x) *ᵥ ξ) = ∑ j, w j * (ξ ⬝ᵥ (S.A j t x *ᵥ ξ)) := by
    simp [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]
  have hsum : |ξ ⬝ᵥ ((∑ j, w j • S.A j t x) *ᵥ ξ)| ≤ (∑ j, |w j|) * (M * (ξ ⬝ᵥ ξ)) := by
    rw [hexp, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM j t x ξ) (abs_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hMξ : 0 ≤ M * (ξ ⬝ᵥ ξ) := (abs_nonneg _).trans (hM ⟨0, hn⟩ t x ξ)
  have hsqrt : ∑ j, |w j| ≤ √n := sum_abs_le_sqrt_card hw
  have hkey : M * (ξ ⬝ᵥ ξ) ≤ M / lam * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) := by
    rcases le_or_gt 0 M with hM0 | hM0
    · rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      nlinarith
    · have : ξ ⬝ᵥ ξ = 0 := le_antisymm (by nlinarith) hξξ
      have hξ : ξ = 0 := by simpa using this
      simp [hξ]
  calc |ξ ⬝ᵥ ((∑ j, w j • S.A j t x) *ᵥ ξ)| ≤ (∑ j, |w j|) * (M * (ξ ⬝ᵥ ξ)) := hsum
    _ ≤ √n * (M * (ξ ⬝ᵥ ξ)) := mul_le_mul_of_nonneg_right hsqrt hMξ
    _ ≤ √n * (M / lam * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ))) :=
      mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
    _ = √n * M / lam * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) := by ring

end LinearSystem

end TauCeti.SymmetricHyperbolic
