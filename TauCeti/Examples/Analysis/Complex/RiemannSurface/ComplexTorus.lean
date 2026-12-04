/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import TauCeti.Algebra.Module.ZLattice.Rank
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Lattices of one-dimensional complex tori

Two checks on lattices in `ℂ` and the maps of complex tori they allow:

* for `τ` in the upper half-plane, the lattice `ℤ + τℤ` of the complex torus `ℂ / (ℤ + τℤ)` is
  free of rank two over `ℤ`, isomorphic to `ℤ²`, twice the complex dimension of `ℂ`
  (`TauCeti.ZLattice.finrank_eq_two_mul_finrank_complex`), not a rank-one lattice;
* multiplication by `√2` does not preserve the Gaussian lattice `ℤ + iℤ`, so no map of the torus
  `ℂ / (ℤ + iℤ)` to itself is induced by `z ↦ √2 z + b`: such a map would identify the images of
  `0` and `1`, forcing `√2 ∈ ℤ + iℤ`. Holomorphic maps of complex tori are induced by affine maps
  whose linear part preserves the lattices (`ContMDiff.exists_apply_mk_eq_mul_add`), so `√2` is
  not the linear part of any of them.
-/

public section

open Complex

namespace TauCeti.Examples.ComplexTorusLattice

/-! ### The lattice `ℤ + τℤ` -/

-- For `τ` in the upper half-plane, `ℤ τ + ℤ` is a full lattice in `ℂ` ...
example (τ : UpperHalfPlane) : IsZLattice ℝ (UpperHalfPlane.periodPair τ).lattice :=
  inferInstance

-- ... isomorphic to `ℤ²` ...
noncomputable example (τ : UpperHalfPlane) : (UpperHalfPlane.periodPair τ).lattice ≃ₗ[ℤ] ℤ × ℤ :=
  (UpperHalfPlane.periodPair τ).latticeEquivProd

-- ... of rank two, twice the complex dimension of `ℂ`, not one.
example (τ : UpperHalfPlane) :
    Module.finrank ℤ (UpperHalfPlane.periodPair τ).lattice = 2 * Module.finrank ℂ ℂ :=
  ZLattice.finrank_eq_two_mul_finrank_complex _

example (τ : UpperHalfPlane) : Module.finrank ℤ (UpperHalfPlane.periodPair τ).lattice ≠ 1 := by
  simp

/-! ### Multiplication by `√2` on `ℂ / (ℤ + iℤ)` -/

/-- The Gaussian lattice `ℤ + iℤ ⊆ ℂ`. -/
abbrev gaussianLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ {1, I}

/-- The elements of `ℤ + iℤ` are the `m + n i` with `m n : ℤ`. -/
theorem mem_gaussianLattice {z : ℂ} : z ∈ gaussianLattice ↔ ∃ m n : ℤ, (m : ℂ) + n * I = z := by
  simp [Submodule.mem_span_pair, zsmul_eq_mul]

/-- `√2 ∉ ℤ + iℤ`: its real part `√2` is irrational. -/
theorem sqrt_two_notMem_gaussianLattice : ((√2 : ℝ) : ℂ) ∉ gaussianLattice := by
  rintro h
  obtain ⟨m, n, h⟩ := mem_gaussianLattice.1 h
  exact irrational_sqrt_two.ne_int m (by simpa using (congrArg re h).symm)

/-- **Multiplication by `√2` does not preserve `ℤ + iℤ`**: it sends `1` outside the lattice. -/
theorem not_forall_sqrt_two_mul_mem_gaussianLattice :
    ¬ ∀ l ∈ gaussianLattice, ((√2 : ℝ) : ℂ) * l ∈ gaussianLattice := fun h ↦
  sqrt_two_notMem_gaussianLattice (by
    simpa using h 1 (Submodule.subset_span (Set.mem_insert _ _)))

/-- **Multiplication by `√2` does not descend to `ℂ / (ℤ + iℤ)`**: no self-map of the torus is
induced by `z ↦ √2 z + b`, since it would send `[0] = [1]` to both `[b]` and `[√2 + b]`. -/
theorem not_exists_apply_mk_eq_sqrt_two_mul_add (b : ℂ) :
    ¬ ∃ f : AddAction.orbitRel.Quotient gaussianLattice ℂ →
        AddAction.orbitRel.Quotient gaussianLattice ℂ,
      ∀ z, f (Quotient.mk _ z) =
        Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) ((√2 : ℝ) * z + b) := by
  rintro ⟨f, hf⟩
  have h01 : Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) (1 : ℂ) = Quotient.mk _ 0 :=
    gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.2
      (by simpa using Submodule.subset_span (Set.mem_insert _ _))
  have h := (hf 1).symm.trans ((congrArg f h01).trans (hf 0))
  rw [gaussianLattice.orbitRelQuotient_mk_eq_mk_iff] at h
  exact sqrt_two_notMem_gaussianLattice (by simpa using h)

end TauCeti.Examples.ComplexTorusLattice
