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
* multiplication by `√2` does not preserve the Gaussian lattice `ℤ i + ℤ` (the lattice of
  `UpperHalfPlane.periodPair` at `i`), so no map of the torus `ℂ / (ℤ i + ℤ)` to itself is induced
  by `z ↦ √2 z + b`: such a map would identify the images of `0` and `1`, forcing
  `√2 ∈ ℤ i + ℤ`. Holomorphic maps of complex tori are induced by affine maps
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

/-! ### Multiplication by `√2` on `ℂ / (ℤ i + ℤ)` -/

/-- `√2 ∉ ℤ i + ℤ`: its real part `√2` is irrational. -/
theorem sqrt_two_notMem_lattice_periodPair_I :
    ((√2 : ℝ) : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
  rintro h
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 h
  exact irrational_sqrt_two.ne_int n (by simpa using (congrArg re h).symm)

/-- **Multiplication by `√2` does not preserve `ℤ i + ℤ`**: it sends `1` outside the lattice. -/
theorem not_forall_sqrt_two_mul_mem_lattice_periodPair_I :
    ¬ ∀ l ∈ UpperHalfPlane.I.periodPair.lattice,
      ((√2 : ℝ) : ℂ) * l ∈ UpperHalfPlane.I.periodPair.lattice := fun h ↦
  sqrt_two_notMem_lattice_periodPair_I (by
    simpa using h 1 (by simpa using UpperHalfPlane.I.periodPair.ω₂_mem_lattice))

/-- **Multiplication by `√2` does not descend to `ℂ / (ℤ i + ℤ)`**: no self-map of the torus is
induced by `z ↦ √2 z + b`, since it would send `[0] = [1]` to both `[b]` and `[√2 + b]`. -/
theorem not_exists_apply_mk_eq_sqrt_two_mul_add (b : ℂ) :
    ¬ ∃ f : AddAction.orbitRel.Quotient UpperHalfPlane.I.periodPair.lattice ℂ →
        AddAction.orbitRel.Quotient UpperHalfPlane.I.periodPair.lattice ℂ,
      ∀ z, f (Quotient.mk _ z) =
        Quotient.mk (AddAction.orbitRel UpperHalfPlane.I.periodPair.lattice ℂ)
          ((√2 : ℝ) * z + b) := by
  rintro ⟨f, hf⟩
  have h01 : Quotient.mk (AddAction.orbitRel UpperHalfPlane.I.periodPair.lattice ℂ) (1 : ℂ) =
      Quotient.mk _ 0 :=
    UpperHalfPlane.I.periodPair.lattice.orbitRelQuotient_mk_eq_mk_iff.2
      (by simpa using UpperHalfPlane.I.periodPair.ω₂_mem_lattice)
  have h := (hf 1).symm.trans ((congrArg f h01).trans (hf 0))
  rw [UpperHalfPlane.I.periodPair.lattice.orbitRelQuotient_mk_eq_mk_iff] at h
  exact sqrt_two_notMem_lattice_periodPair_I (by simpa using h)

end TauCeti.Examples.ComplexTorusLattice
