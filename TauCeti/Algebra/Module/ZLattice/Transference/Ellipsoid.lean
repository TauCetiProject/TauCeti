/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Algebra.Module.ZLattice.Transference.Euclidean

/-!
# Transference along a linear surjection

Let `A : U → F` be a linear surjection from a finite-dimensional real inner product space onto a
real vector space of dimension `m`, `L` an additive subgroup of `F`, `x ∈ F` and `H > 0`. The
image under `A` of the closed ball of radius `r` in `U` is an ellipsoid in `F`, and a linear form
`f` on `F` has `‖f ∘ A‖ ≤ H` exactly when `|f (A u)| ≤ H ‖u‖` for every `u`. If `f x` lies within
`1 / 8` of an integer for every linear form `f` on `F` that is integral on `L` and has
`‖f ∘ A‖ ≤ H`, then `x` lies in `L` plus the ellipsoid `A (closedBall 0 (m² / H))`
(`ZLattice.exists_mem_sub_eq_apply_norm_le_of_forall_dual`). For `A` the identity of a Euclidean
space this is `ZLattice.exists_mem_norm_sub_le_of_forall_dual`.

The space `F` carries no inner product. The map `A` identifies the orthogonal complement `V` of
its kernel with `F`, through the quotient `U ⧸ ker A`, and a dual vector `y` of the preimage of `L`
in `V` gives the linear form `A u ↦ ⟪y, u⟫` on `F`, of norm `‖y‖` along `A`. So transference in the
Euclidean space `V` applies, and its approximation is the required vector of `U`.
-/

public section

open Module Submodule
open scoped RealInnerProductSpace

namespace ZLattice

variable {U F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup F] [Module ℝ F] {A : U →ₗ[ℝ] F} {H : ℝ}

variable (L : Submodule ℤ F) (x : F) in
/-- **Transference along a linear surjection.** Let `A : U → F` be a linear surjection from a
finite-dimensional real inner product space onto a real vector space of dimension `m`, `L` an
additive subgroup of `F`, `x ∈ F` and `H > 0`. Suppose that `f x` lies within `1 / 8` of an
integer for every linear form `f` on `F` that takes integer values on `L` and has
`|f (A u)| ≤ H ‖u‖` for every `u`, that is `‖f ∘ A‖ ≤ H`. Then `x - z = A u` for some `z ∈ L` and
some `u ∈ U` with `‖u‖ ≤ m² / H`. -/
theorem exists_mem_sub_eq_apply_norm_le_of_forall_dual (hA : Function.Surjective A)
    (hH : 0 < H)
    (htest : ∀ f : Dual ℝ F, (∀ z ∈ L, ∃ k : ℤ, f z = k) → (∀ u, |f (A u)| ≤ H * ‖u‖) →
      ∃ k : ℤ, |f x - k| ≤ 1 / 8) :
    ∃ z ∈ L, ∃ u : U, x - z = A u ∧ ‖u‖ ≤ (finrank ℝ F : ℝ) ^ 2 / H := by
  -- `A` identifies the orthogonal complement `V` of its kernel with `F`, through the quotient.
  set V := (LinearMap.ker A)ᗮ
  let e := (LinearMap.ker A).quotientEquivOrthogonal
  let B : V ≃ₗ[ℝ] F := e.symm.toLinearEquiv.trans (A.quotKerEquivOfSurjective hA)
  have hB (v : V) : B v = A v := by
    have he : e.symm v = Submodule.Quotient.mk (v : U) :=
      quotientEquivOrthogonal_symm_eq_mk _ _ v.property
    rw [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv, he,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hBsymm (u : U) : ‖B.symm (A u)‖ ≤ ‖u‖ := by
    have : B.symm (A u) = e (Submodule.Quotient.mk u) := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rw [this, LinearIsometryEquiv.norm_map]
    exact Submodule.Quotient.norm_mk_le _ _
  let M : Submodule ℤ V := L.comap (B.toLinearMap.restrictScalars ℤ)
  have hM {v : V} : v ∈ M ↔ B v ∈ L := by simp [M]
  -- A dual vector `y` of `M` gives the linear form `⟪y, B⁻¹ ·⟫` on `F`.
  obtain ⟨z, hz, hxz⟩ := exists_mem_norm_sub_le_of_forall_dual M (B.symm x) hH
    fun y hy hyH ↦ by
      simpa using htest (innerₗ V y ∘ₗ B.symm.toLinearMap)
        (fun z hz ↦ by simpa using mem_dual.mp hy (B.symm z) (hM.mpr (by simpa using hz)))
        (fun u ↦ by
          simpa using (abs_real_inner_le_norm _ _).trans <|
            mul_le_mul hyH (hBsymm u) (norm_nonneg _) hH.le)
  refine ⟨B z, hM.mp hz, (B.symm x - z : V), ?_, ?_⟩
  · rw [← hB, map_sub, LinearEquiv.apply_symm_apply]
  · rw [norm_coe, ← B.finrank_eq]
    exact hxz

end ZLattice
