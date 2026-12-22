/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.Product

/-!
# All matrix coefficients as the range of one comodule morphism

Let `M` be a right comodule over a coalgebra `C` with a finite basis `b` indexed by `ι`. Each
coordinate functional `b.coord i` gives a matrix-coefficient morphism `M → C` to the regular
comodule. Summing them over the copies of `M` in the product comodule `M ^ ι` gives a single
comodule morphism `M ^ ι → C`, `TauCeti.Comodule.matrixCoefficientSumHom b`. Expanding a
functional in the dual basis shows that its range is exactly the span of the matrix coefficients
of `M`. Informally, `M ^ ι` plays the role of `Mᵛ ⊗ M` with `Mᵛ` carrying the trivial coaction,
whose image under the coefficient map is described by
`TauCeti.Comodule.range_matrixCoefficientTensor`.

## Main declarations

* `TauCeti.Comodule.matrixCoefficientSumHom`: the comodule morphism `M ^ ι → C`.
* `TauCeti.Comodule.range_matrixCoefficientSumHom`: its range is the span of the matrix
  coefficients of `M`.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
* P. Deligne, *Hodge cycles on abelian varieties*, §3, Proposition 3.1(b–c), pp. 22–23,
  <https://jmilne.org/math/Documents/Deligne82.pdf>, where copies of a representation are used
  to realize the functions spanned by its matrix coefficients.
-/

public section

namespace TauCeti.Comodule

variable {R C M ι : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [Fintype ι] [DecidableEq ι]

/-- For a finite basis `b` of `M`, the comodule morphism `M ^ ι → C` to the regular comodule
which sends the `i`-th copy of `M` to its matrix coefficients against the coordinate functional
`b.coord i`. Its range is the span of the matrix coefficients of `M`. -/
noncomputable def matrixCoefficientSumHom (b : Module.Basis ι R M) :
    letI := pi (R := R) (C := C) (fun _ : ι ↦ M) fun _ ↦ ‹_›
    Hom R C (ι → M) C :=
  letI := pi (R := R) (C := C) (fun _ : ι ↦ M) fun _ ↦ ‹_›
  ∑ i, (matrixCoefficientHom (C := C) (b.coord i)).comp
    (piProj (R := R) (C := C) (fun _ ↦ M) (fun _ ↦ ‹_›) i)

/-- `matrixCoefficientSumHom b` sums the matrix coefficients of the copies of `M` against the
coordinate functionals of `b`. -/
@[simp]
theorem matrixCoefficientSumHom_apply (b : Module.Basis ι R M) (f : ι → M) :
    letI := pi (R := R) (C := C) (fun _ : ι ↦ M) fun _ ↦ ‹_›
    matrixCoefficientSumHom (C := C) b f =
      ∑ i, matrixCoefficient (R := R) (C := C) (b.coord i) (f i) := by
  let := pi (R := R) (C := C) (fun _ : ι ↦ M) fun _ ↦ ‹_›
  simp [matrixCoefficientSumHom]

/-- The range of `matrixCoefficientSumHom b` is the span of the matrix coefficients of `M`: the
coefficient of `φ` and `m` is the image of the family `i ↦ φ (b i) • m`. -/
theorem range_matrixCoefficientSumHom (b : Module.Basis ι R M) :
    letI := pi (R := R) (C := C) (fun _ : ι ↦ M) fun _ ↦ ‹_›
    LinearMap.range (matrixCoefficientSumHom (C := C) b).toLinearMap =
      matrixCoefficientSubmodule (R := R) (C := C) (M := M) := by
  let := pi (R := R) (C := C) (fun _ : ι ↦ M) fun _ ↦ ‹_›
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    rw [Hom.coe_toLinearMap, matrixCoefficientSumHom_apply]
    exact Submodule.sum_mem _ fun i _ ↦ matrixCoefficient_mem_submodule _ _
  rw [matrixCoefficientSubmodule_def, Submodule.span_le]
  rintro _ ⟨⟨φ, m⟩, rfl⟩
  -- Expand `φ` in the dual basis: `c(φ, m) = ∑ i, φ (b i) • c(b.coord i, m)`.
  refine ⟨fun i ↦ φ (b i) • m, ?_⟩
  conv_rhs => rw [Function.uncurry_apply_pair, ← b.sum_dual_apply_smul_coord φ,
    ← matrixCoefficientBilinear_apply_apply, map_sum, LinearMap.sum_apply]
  simp

end TauCeti.Comodule
