/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Normed.Group.BallSphere

/-!
# Classical solutions of the Helmholtz equation

`IsHelmholtzOn k u U` expresses the equation `Δu + k²u = 0` using the ambient Laplacian.
On open sets the solutions are closed under complex linear combinations. Since the wave number `k`
is real, they are also closed under complex conjugation (`TauCeti.IsHelmholtzOn.conj`).
-/

public section

open Metric
open scoped Laplacian

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {k : ℝ} {u v : V → ℂ} {U : Set V}

/-- A classical solution of the Helmholtz equation `Δu + k²u = 0` on `U`. It is meant for open `U`,
where the ambient Laplacian is that of the restriction of `u`. -/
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

/-- The complex conjugate of a solution solves the same equation, since the wave number is real. -/
theorem IsHelmholtzOn.conj (hu : IsHelmholtzOn k u U) :
    IsHelmholtzOn k (Complex.conjCLE ∘ u) U := by
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hu.contDiffOn, fun x hx ↦ ?_⟩
  rw [InnerProductSpace.laplacian_CLE_comp_left]
  simp [hu.laplacian x hx]

variable {R₀ r : ℝ}

/-- The restriction of a classical exterior solution to a sphere is continuous. -/
theorem IsHelmholtzOn.continuousOn_sphere (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖})
    (hr : R₀ < r) : ContinuousOn u (sphere 0 r) :=
  hu.contDiffOn.continuousOn.mono (sphere_subset_setOf_lt_norm hr)

/-- The radial derivative of a classical exterior solution is continuous on each sphere.
At radius zero the sphere is a singleton. -/
theorem IsHelmholtzOn.continuousOn_sphere_radialDeriv
    (hu : IsHelmholtzOn k u {x | R₀ < ‖x‖}) (hr : R₀ < r) :
    ContinuousOn (fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x)) (sphere 0 r) := by
  have hd := hu.contDiffOn.continuousOn_fderiv_of_isOpen
    (isOpen_lt continuous_const continuous_norm) (by simp)
  refine ((hd.mono (sphere_subset_setOf_lt_norm hr)).clm_apply
    ((continuousOn_const (c := r⁻¹)).smul continuousOn_id)).congr ?_
  intro x hx
  simp [mem_sphere_zero_iff_norm.1 hx]

end TauCeti
