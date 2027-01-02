/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Cyclic submodules and their generators

The cyclic submodule `R ∙ m` of a module is generated, as a module, by `m` regarded as an element of
it (`Submodule.span_singleton_mk_eq_top`). This is the case of one vector of Mathlib's
`Submodule.span_span_coe_preimage`.

A linear functional `φ` with `φ u = 1` is a coordinate on the line `R ∙ u`: every `z` of the line is
`φ z • u` (`Submodule.apply_smul_eq_self_of_mem_span_singleton`). When such a functional exists, the
inverse of a linear automorphism mapping the line into itself maps the line into itself as well
(`LinearEquiv.symm_apply_mem_span_singleton`).
-/

public section

namespace Submodule

/-- The vector `m`, regarded as an element of `R ∙ m`, generates `R ∙ m`. -/
@[simp]
theorem span_singleton_mk_eq_top (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (m : M) : span R {(⟨m, mem_span_singleton_self m⟩ : span R {m})} = ⊤ := by
  rw [← span_span_coe_preimage (R := R) (s := {m})]
  exact congrArg (span R) (Set.ext fun _ => Subtype.ext_iff)

/-- If a linear functional `φ` takes the value `1` at `u`, it gives the coordinate of every vector
of the line `R ∙ u`. -/
theorem apply_smul_eq_self_of_mem_span_singleton {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (φ : M →ₗ[R] R) {u z : M} (hφ : φ u = 1) (hz : z ∈ R ∙ u) : φ z • u = z := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  simp [hφ]

end Submodule

/-- If a linear automorphism `g` maps `u` into the line `R ∙ u` and a linear functional `φ` takes
the value `1` at `u`, then `g⁻¹` maps `u` into `R ∙ u` as well: with `g u = a • u`, the scalar `a`
is inverse to `φ (g⁻¹ u)`. -/
theorem LinearEquiv.symm_apply_mem_span_singleton {R M : Type*} [Semiring R]
    [IsDedekindFiniteMonoid R] [AddCommMonoid M] [Module R M] (g : M ≃ₗ[R] M) (φ : M →ₗ[R] R)
    {u : M} (hφ : φ u = 1) (hu : g u ∈ R ∙ u) : g.symm u ∈ R ∙ u := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  have hz : a • g.symm u = u := by rw [← map_smul, ha, g.symm_apply_apply]
  have ha1 : φ (g.symm u) * a = 1 := mul_eq_one_symm (by simpa [hφ] using congrArg φ hz)
  refine Submodule.mem_span_singleton.mpr ⟨φ (g.symm u), ?_⟩
  calc φ (g.symm u) • u = φ (g.symm u) • a • g.symm u := congrArg _ hz.symm
    _ = g.symm u := by rw [smul_smul, ha1, one_smul]
