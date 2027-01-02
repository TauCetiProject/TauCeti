/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
-- Proof-only: kernels of coprime polynomials in an endomorphism.
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# Endomorphisms annihilated by a split quadratic

In an algebra `A` over a commutative ring `R`, the product `(a - ρ₁ • 1) * (a - ρ₂ • 1)` expands
to `a * a - (ρ₁ + ρ₂) • a + (ρ₁ * ρ₂) • 1`, so it vanishes exactly when
`a * a = (ρ₁ + ρ₂) • a - (ρ₁ * ρ₂) • 1`.

An endomorphism `f` of an `R`-module with `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` has `ρ₁` as an
eigenvalue unless `f = ρ₂ • 1`: otherwise `f - ρ₁ • 1` would be injective and force
`f - ρ₂ • 1 = 0`. Over a domain, acting on a torsion-free module, every eigenvalue of such an `f`
is `ρ₁` or `ρ₂`. So when `f` is neither `ρ₁ • 1` nor `ρ₂ • 1`, its eigenvalues are exactly `ρ₁`
and `ρ₂`. Over any commutative ring, if `ρ₁ - ρ₂` is a unit, the module is the direct sum of the
`ρ₁`- and `ρ₂`-eigenspaces of `f`. Over a field in finite dimension, when `ρ₁ ≠ ρ₂`, their
dimensions sum to `dim V` and the trace of `f` is `dim (eigenspace f ρ₁) * ρ₁ +
dim (eigenspace f ρ₂) * ρ₂`.

## Main results

* `TauCeti.sub_smul_one_mul_sub_smul_one`: the expansion of `(a - ρ₁ • 1) * (a - ρ₂ • 1)`.
* `TauCeti.sub_smul_one_mul_sub_smul_one_comm`: the two factors commute.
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
* `Module.End.exists_eigenvector_of_apply_apply_eq_sq_smul`: if `f (f v) = c ^ 2 • v` for a
  nonzero `v`, then any submodule containing `v` and `f v` contains a nonzero eigenvector of `f`
  for `c` or `-c`.
* `Module.End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero`: over any commutative ring, if
  `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` and `ρ₁ - ρ₂` is a unit, the `ρ₁`- and `ρ₂`-eigenspaces of `f`
  are complementary.
* `Module.End.finrank_eigenspace_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero`: over a field
  in finite dimension, when `ρ₁ ≠ ρ₂`, their dimensions add up to the dimension of the space.
* `Module.End.trace_eq_of_sub_smul_one_mul_eq_zero`: over a field in finite dimension, when
  `ρ₁ ≠ ρ₂`, the trace of `f` is `dim (eigenspace f ρ₁) * ρ₁ + dim (eigenspace f ρ₂) * ρ₂`.
* `Module.End.eq_smul_one_of_sub_smul_one_mul_eq_zero`: over a field of characteristic zero with a
  subfield `F`, if `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` with `ρ₁ ∉ F`, `ρ₂ ∈ F`, and `trace f ∈ F`,
  then `f = ρ₂ • 1`.
-/

public section

namespace TauCeti

/-- The factors `(a - ρ₁ • 1)` and `(a - ρ₂ • 1)` commute in an `R`-algebra. -/
theorem sub_smul_one_mul_sub_smul_one_comm {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (a : A) (ρ₁ ρ₂ : R) :
    (a - ρ₁ • 1) * (a - ρ₂ • 1) = (a - ρ₂ • 1) * (a - ρ₁ • 1) := by
  exact ((Commute.refl a).sub_right ((Commute.one_right a).smul_right ρ₂)).sub_left
    ((Commute.one_left _).smul_left ρ₁)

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

section CommRing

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
    rwa [TauCeti.sub_smul_one_mul_sub_smul_one_comm]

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
`ρ₁`- and `ρ₂`-eigenspaces of `f`. -/
theorem isCompl_eigenspace_of_sub_smul_one_mul_eq_zero (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0)
    (hρ : IsUnit (ρ₁ - ρ₂)) : IsCompl (f.eigenspace ρ₁) (f.eigenspace ρ₂) := by
  have hc := Polynomial.isCoprime_X_sub_C_of_isUnit_sub hρ
  have haeval (ρ : R) : Polynomial.aeval f (Polynomial.X - Polynomial.C ρ) = f - ρ • 1 := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [eigenspace_def, eigenspace_def, ← haeval, ← haeval]
  exact isCompl_ker_aeval_of_isCoprime hc (by rw [map_mul, haeval, haeval, h])

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {f : End K V} {ρ₁ ρ₂ : K}

/-- Over a field, if an endomorphism `f` of a finite-dimensional space satisfies
`(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` with `ρ₁ ≠ ρ₂`, then the dimensions of its `ρ₁`- and
`ρ₂`-eigenspaces add up to the dimension of the space. -/
theorem finrank_eigenspace_add_finrank_eigenspace_of_sub_smul_one_mul_eq_zero
    (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    Module.finrank K (f.eigenspace ρ₁) + Module.finrank K (f.eigenspace ρ₂) =
      Module.finrank K V :=
  Submodule.finrank_add_eq_of_isCompl
    (isCompl_eigenspace_of_sub_smul_one_mul_eq_zero h (sub_ne_zero.mpr hρ).isUnit)

/-- Over a field, if an endomorphism `f` of a finite-dimensional space satisfies
`(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` with `ρ₁ ≠ ρ₂`, then its trace is
`dim (eigenspace f ρ₁) * ρ₁ + dim (eigenspace f ρ₂) * ρ₂`. -/
theorem trace_eq_of_sub_smul_one_mul_eq_zero
    (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) (hρ : ρ₁ ≠ ρ₂) :
    LinearMap.trace K V f =
      (Module.finrank K (f.eigenspace ρ₁) : K) * ρ₁ +
        (Module.finrank K (f.eigenspace ρ₂) : K) * ρ₂ := by
  rw [LinearMap.trace_eq_trace_restrict_add_trace_restrict
      (isCompl_eigenspace_of_sub_smul_one_mul_eq_zero h (sub_ne_zero.mpr hρ).isUnit) f
      (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp (eigenspace_mem_invtSubmodule f ρ₁))
      (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp (eigenspace_mem_invtSubmodule f ρ₂)),
    restrict_eigenspace, restrict_eigenspace]
  simp [mul_comm]

/-- Over a field `K` of characteristic zero with a subfield `F`, if an endomorphism `f` of a
finite-dimensional `K`-vector space satisfies `(f - ρ₁ • 1) * (f - ρ₂ • 1) = 0` with `ρ₁ ∉ F`,
`ρ₂ ∈ F`, and `LinearMap.trace K V f ∈ F`, then `f = ρ₂ • 1`. In other words, an endomorphism
annihilated by `(X - ρ₁)(X - ρ₂)` with `ρ₂ ∈ F` whose trace lies in `F` cannot have eigenvalue
`ρ₁ ∉ F`. -/
theorem eq_smul_one_of_sub_smul_one_mul_eq_zero [CharZero K] (F : Subfield K)
    (hρ₁ : ρ₁ ∉ F) (hρ₂ : ρ₂ ∈ F) (htr : LinearMap.trace K V f ∈ F)
    (h : (f - ρ₁ • 1) * (f - ρ₂ • 1) = 0) : f = ρ₂ • 1 := by
  by_contra hf
  have hρ : ρ₁ ≠ ρ₂ := fun h' ↦ hρ₁ (h' ▸ hρ₂)
  have hm0 : Module.finrank K (f.eigenspace ρ₁) ≠ 0 := by
    rw [ne_eq, Submodule.finrank_eq_zero]
    exact hasEigenvalue_of_sub_smul_one_mul_eq_zero h hf
  have hm : (Module.finrank K (f.eigenspace ρ₁) : K) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have htrace := trace_eq_of_sub_smul_one_mul_eq_zero h hρ
  have hρ₁_eq : ρ₁ = (LinearMap.trace K V f -
      (Module.finrank K (f.eigenspace ρ₂) : K) * ρ₂) /
      (Module.finrank K (f.eigenspace ρ₁) : K) := by
    rw [htrace, add_sub_cancel_right, mul_div_cancel_left₀ _ hm]
  exact hρ₁ (hρ₁_eq ▸ F.div_mem (F.sub_mem htr (F.mul_mem (natCast_mem F _) hρ₂))
    (natCast_mem F _))

end Field

end Module.End
