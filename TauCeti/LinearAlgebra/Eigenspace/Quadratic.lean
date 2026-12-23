/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-!
# Endomorphisms annihilated by a split quadratic

In an algebra `A` over a commutative ring `R`, the product `(a - ρ₁ • 1) * (a - ρ₂ • 1)` expands
to `a * a - (ρ₁ + ρ₂) • a + (ρ₁ * ρ₂) • 1`, so it vanishes exactly when
`a * a = (ρ₁ + ρ₂) • a - (ρ₁ * ρ₂) • 1`.

An endomorphism `f` of an `R`-module with `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` has `ρ₁` as an
eigenvalue unless `f = ρ₂ • 1`: otherwise `f - ρ₁ • 1` would be injective and force
`f - ρ₂ • 1 = 0`. Over a domain, acting on a torsion-free module, every eigenvalue of such an `f`
is `ρ₁` or `ρ₂`. So when `f` is neither `ρ₁ • 1` nor `ρ₂ • 1`, its eigenvalues are exactly `ρ₁`
and `ρ₂`.

## Main results

* `TauCeti.sub_smul_one_mul_sub_smul_one`: the expansion of `(a - ρ₁ • 1) * (a - ρ₂ • 1)`.
* `TauCeti.sub_smul_one_mul_sub_smul_one_eq_smul_add`: changing the first root,
  `(a - t • 1) * (a - d • 1) = (c - t) • (a - d • 1) + (a - c • 1) * (a - d • 1)`.
* `TauCeti.sub_smul_one_mul_sub_smul_one_eq_zero_iff`: `(a - ρ₁ • 1) * (a - ρ₂ • 1) = 0` exactly
  when `a * a = (ρ₁ + ρ₂) • a - (ρ₁ * ρ₂) • 1`.
* `Module.End.hasEigenvalue_of_sub_smul_one_mul_eq_zero`: `ρ₁` is an eigenvalue of `f` when
  `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` and `f ≠ ρ₂ • 1`.
* `Module.End.HasEigenvalue.eq_or_eq_of_sub_smul_one_mul_eq_zero`: over a domain, every eigenvalue
  of such an `f` is `ρ₁` or `ρ₂`.
* `Module.End.hasEigenvalue_iff_of_sub_smul_one_mul_eq_zero`: if moreover `f` is neither `ρ₁ • 1`
  nor `ρ₂ • 1`, its eigenvalues are exactly `ρ₁` and `ρ₂`.
* `Module.End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero`: if moreover `ρ₁ - ρ₂` is a unit,
  the `ρ₁`- and `ρ₂`-eigenspaces of `f` are complementary.
* `Module.End.exists_eigenvector_of_apply_apply_eq_sq_smul`: if `f (f v) = c ^ 2 • v` for a
  nonzero `v`, then any submodule containing `v` and `f v` contains a nonzero eigenvector of `f`
  for `c` or `-c`.
-/

public section

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Expansion of `(a - ρ₁ • 1) * (a - ρ₂ • 1)` in an `R`-algebra. -/
theorem sub_smul_one_mul_sub_smul_one (a : A) (ρ₁ ρ₂ : R) :
    (a - ρ₁ • 1) * (a - ρ₂ • 1) = a * a - (ρ₁ + ρ₂) • a + (ρ₁ * ρ₂) • 1 := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- Changing the first root of `(a - t • 1) * (a - d • 1)` to `c` in an `R`-algebra costs the
multiple `(c - t) • (a - d • 1)`. -/
theorem sub_smul_one_mul_sub_smul_one_eq_smul_add (a : A) (c d t : R) :
    (a - t • 1) * (a - d • 1) = (c - t) • (a - d • 1) + (a - c • 1) * (a - d • 1) := by
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

/-- An element `a` of an `R`-algebra is annihilated by `(a - ρ₁ • 1) * (a - ρ₂ • 1)` exactly when
`a * a = (ρ₁ + ρ₂) • a - (ρ₁ * ρ₂) • 1`. -/
theorem sub_smul_one_mul_sub_smul_one_eq_zero_iff {a : A} {ρ₁ ρ₂ : R} :
    (a - ρ₁ • 1) * (a - ρ₂ • 1) = 0 ↔ a * a = (ρ₁ + ρ₂) • a - (ρ₁ * ρ₂) • 1 := by
  rw [sub_smul_one_mul_sub_smul_one, sub_add, sub_eq_zero]

end TauCeti

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : End R M} {ρ₁ ρ₂ : R}

/-- If `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` and `f ≠ ρ₂ • 1`, then `ρ₁` is an eigenvalue of `f`. -/
theorem hasEigenvalue_of_sub_smul_one_mul_eq_zero (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0)
    (hf : f ≠ ρ₂ • 1) : f.HasEigenvalue ρ₁ := by
  rw [hasEigenvalue_iff, eigenspace_def, Ne, LinearMap.ker_eq_bot]
  refine fun hinj ↦ hf (sub_eq_zero.mp (LinearMap.ext fun x ↦ hinj ?_))
  rw [← mul_apply_eq_comp, h, LinearMap.zero_apply, map_zero]

/-- Over a domain, every eigenvalue of an endomorphism `f` of a torsion-free module with
`(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` is `ρ₁` or `ρ₂`. -/
theorem HasEigenvalue.eq_or_eq_of_sub_smul_one_mul_eq_zero [IsDomain R] [IsTorsionFree R M]
    {θ : R} (hθ : f.HasEigenvalue θ) (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) :
    θ = ρ₁ ∨ θ = ρ₂ := by
  obtain ⟨x, hx⟩ := hθ.exists_hasEigenvector
  have hsub (ρ : R) : (f - ρ • 1) x = (θ - ρ) • x := by
    simp [hx.apply_eq_smul, sub_smul]
  have hzero := congr($h x)
  rw [mul_apply_eq_comp, hsub, map_smul, hsub, smul_smul, LinearMap.zero_apply,
    smul_eq_zero_iff_left hx.2, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hzero
  exact hzero.symm

/-- Over a domain, the eigenvalues of an endomorphism `f` of a torsion-free module with
`(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` are exactly `ρ₁` and `ρ₂`, provided `f` is neither `ρ₁ • 1`
nor `ρ₂ • 1`. -/
theorem hasEigenvalue_iff_of_sub_smul_one_mul_eq_zero [IsDomain R] [IsTorsionFree R M]
    (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) (h₁ : f ≠ ρ₁ • 1) (h₂ : f ≠ ρ₂ • 1) {θ : R} :
    f.HasEigenvalue θ ↔ θ = ρ₁ ∨ θ = ρ₂ := by
  refine ⟨fun hθ ↦ hθ.eq_or_eq_of_sub_smul_one_mul_eq_zero h, ?_⟩
  rintro (rfl | rfl)
  · exact hasEigenvalue_of_sub_smul_one_mul_eq_zero h h₂
  · refine hasEigenvalue_of_sub_smul_one_mul_eq_zero ?_ h₁
    rw [TauCeti.sub_smul_one_mul_sub_smul_one, add_comm _ ρ₁, mul_comm _ ρ₁,
      ← TauCeti.sub_smul_one_mul_sub_smul_one, h]

/-- If `f (f v) = c ^ 2 • v` for a nonzero `v`, then `f` has an eigenvector for `c` or `-c` in any
submodule containing `v` and `f v`: either `f v = -(c • v)`, or `f v + c • v` is a nonzero
eigenvector for `c`. -/
theorem exists_eigenvector_of_apply_apply_eq_sq_smul {W : Submodule R M} {c : R} {v : M}
    (hf : f (f v) = c ^ 2 • v) (hv : v ∈ W) (hfv : f v ∈ W) (hv0 : v ≠ 0) :
    ∃ w ∈ W, w ≠ 0 ∧ (f w = c • w ∨ f w = -(c • w)) := by
  by_cases h : f v = -(c • v)
  · exact ⟨v, hv, hv0, .inr h⟩
  · refine ⟨f v + c • v, add_mem hfv (W.smul_mem c hv),
      fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0), .inl ?_⟩
    rw [map_add, hf, map_smul]
    module

/-- **The two eigenspaces of a split quadratic are complementary**: if
`(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` and `ρ₁ - ρ₂` is a unit, the module is the direct sum of the
`ρ₁`- and `ρ₂`-eigenspaces of `f`, through `(ρ₁ - ρ₂) x = (f - ρ₂ • 1) x - (f - ρ₁ • 1) x`. -/
theorem isCompl_eigenspace_of_sub_smul_one_mul_eq_zero (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0)
    (hρ : IsUnit (ρ₁ - ρ₂)) : IsCompl (f.eigenspace ρ₁) (f.eigenspace ρ₂) := by
  have h' : (f - ρ₂ • 1) * (f - ρ₁ • 1) = 0 := by
    rw [TauCeti.sub_smul_one_mul_sub_smul_one, add_comm ρ₂, mul_comm ρ₂,
      ← TauCeti.sub_smul_one_mul_sub_smul_one, h]
  -- `(f - ρ • 1) y` lies in the `ρ'`-eigenspace when `(f - ρ' • 1) * (f - ρ • 1) = 0`
  have hmem {ρ ρ' : R} (hρρ' : (f - ρ' • 1) * (f - ρ • 1) = 0) (y : M) :
      (f - ρ • 1) y ∈ f.eigenspace ρ' := by
    rw [mem_eigenspace_iff, ← sub_eq_zero]
    simpa using congr($hρρ' y)
  refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ hρ.smul_left_cancel.mp ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rw [mem_eigenspace_iff] at hx₁ hx₂
    rw [sub_smul, ← hx₁, ← hx₂, sub_self, smul_zero]
  · obtain ⟨u, hu⟩ := hρ
    have hx : x = (↑u⁻¹ : R) • (f - ρ₂ • 1) x - (↑u⁻¹ : R) • (f - ρ₁ • 1) x := by
      rw [← smul_sub]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, sub_sub_sub_cancel_left,
        ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul, one_apply_eq_self]
    rw [hx]
    exact Submodule.sub_mem_sup (Submodule.smul_mem _ _ (hmem h x))
      (Submodule.smul_mem _ _ (hmem h' x))

end Module.End
