/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Classical solutions of the Helmholtz equation

`IsHelmholtzOn k u U` expresses the equation `Δu + k²u = 0` using the ambient Laplacian.
On open sets the solutions are closed under complex linear combinations.
-/

public section

open scoped Laplacian

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {k : ℝ} {u v : V → ℂ} {U : Set V}

/-- A classical solution of the Helmholtz equation `Δu + k²u = 0` on `U`. -/
structure IsHelmholtzOn (k : ℝ) (u : V → ℂ) (U : Set V) : Prop where
  /-- Twice continuous differentiability on the domain. -/
  contDiffOn : ContDiffOn ℝ 2 u U
  /-- The Helmholtz equation at each point of the domain. -/
  laplacian : ∀ x ∈ U, Δ u x = -((k : ℂ) ^ 2 * u x)

/-- A Helmholtz solution restricts to every subset of its domain. -/
theorem IsHelmholtzOn.mono {W : Set V} (hu : IsHelmholtzOn k u U) (h : W ⊆ U) :
    IsHelmholtzOn k u W :=
  ⟨hu.contDiffOn.mono h, fun x hx ↦ hu.laplacian x (h hx)⟩

/-- On an open domain a classical solution is twice continuously differentiable at each point. -/
theorem IsHelmholtzOn.contDiffAt (hu : IsHelmholtzOn k u U) (hU : IsOpen U) {x : V}
    (hx : x ∈ U) : ContDiffAt ℝ 2 u x :=
  hu.contDiffOn.contDiffAt (hU.mem_nhds hx)

/-- The zero field solves the Helmholtz equation on every set. -/
@[simp] theorem IsHelmholtzOn.zero : IsHelmholtzOn k (0 : V → ℂ) U := by
  refine ⟨contDiffOn_const, fun x _ ↦ ?_⟩
  simp [Pi.zero_def]

/-- The sum of two solutions on an open set solves the same equation. -/
theorem IsHelmholtzOn.add (hu : IsHelmholtzOn k u U) (hv : IsHelmholtzOn k v U)
    (hU : IsOpen U) : IsHelmholtzOn k (u + v) U := by
  refine ⟨hu.contDiffOn.add hv.contDiffOn, fun x hx ↦ ?_⟩
  rw [(hu.contDiffAt hU hx).laplacian_add (hv.contDiffAt hU hx)]
  simp only [hu.laplacian x hx, hv.laplacian x hx, Pi.add_apply, mul_add, neg_add]

/-- Negating a solution preserves the Helmholtz equation. -/
theorem IsHelmholtzOn.neg (hu : IsHelmholtzOn k u U) : IsHelmholtzOn k (-u) U := by
  refine ⟨hu.contDiffOn.neg, fun x hx ↦ ?_⟩
  simp [InnerProductSpace.laplacian_neg, hu.laplacian x hx]

/-- The difference of two solutions on an open set solves the same equation. -/
theorem IsHelmholtzOn.sub (hu : IsHelmholtzOn k u U) (hv : IsHelmholtzOn k v U)
    (hU : IsOpen U) : IsHelmholtzOn k (u - v) U := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg hU

/-- Multiplication by a complex constant preserves the Helmholtz equation. -/
theorem IsHelmholtzOn.const_smul (hu : IsHelmholtzOn k u U) (c : ℂ) :
    IsHelmholtzOn k (c • u) U := by
  by_cases hc : c = 0
  · simp [hc]
  refine ⟨hu.contDiffOn.const_smul c, fun x hx ↦ ?_⟩
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he : c • u = e ∘ u := by funext x; simp [e]
  rw [he, InnerProductSpace.laplacian_CLE_comp_left, Function.comp_apply, hu.laplacian x hx]
  simp [e, mul_left_comm]

end TauCeti
