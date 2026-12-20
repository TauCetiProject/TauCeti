/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The finite projective presentation of a bi-invariant coefficient function

Let `C` be a coalgebra over a commutative ring `R`, let `f : C → D` be a linear map, and let `g` and
`h` be elements of `D`. For the coordinate ring `C` of a group `H ^ n`, the restriction
`f : C → D` of functions to the diagonal copy of `H`, and `g = h = 1`, the equations
`(f ⊗ id)(Δ c) = 1 ⊗ c` and `(id ⊗ f)(Δ c) = c ⊗ 1` say that the function `c` is invariant under
the left and the right translations by `H`.

This file proves that such an element `c` is the matrix coefficient of an invariant vector and an
invariant functional on a finite projective comodule, over a Dedekind domain and for projective `C`
and flat `D`. The comodule is a subcomodule of `C`, the vector is `c` itself, and the functional is
the counit, which is the evaluation of functions at the unit. For this the comodule must consist of
elements that are invariant on the left. These elements form the subcomodule
`LinearMap.leftSemiInvariants`, because the right coaction commutes with the left translations.

Fargues and Scholze use this presentation to define the excursion operator of a function: `c` is the
coefficient of an excursion datum with `α_c = c` and `β_c` the evaluation at the unit.

## Main declarations

* `TauCeti.Comodule.exists_finite_projective_subcomodule_matrixCoefficient_eq`: the finite
  projective presentation.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.4.1.
-/

public section

open TensorProduct Coalgebra

namespace TauCeti.Comodule

variable {R C D : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] {f : C →ₗ[R] D} {h : D}

/-- **The finite presentation of a bi-invariant coefficient function.** Let `f : C →ₗ[R] D` be a
linear map from a projective coalgebra over a Dedekind domain to a flat `R`-module `D`. Let `c` be
an element of `C` with `(f ⊗ id)(Δ c) = h ⊗ c` and `(id ⊗ f)(Δ c) = c ⊗ g`. Then there is a finite
projective subcomodule `W` of the regular comodule that contains `c`, such that `c` is a
semi-invariant vector of `W`, the counit is a semi-invariant functional on `W`, and `c` is the
matrix coefficient of this vector and this functional. -/
theorem exists_finite_projective_subcomodule_matrixCoefficient_eq [IsDedekindDomain R]
    [Module.Projective R C] [Module.Flat R D] {g : D} {c : C}
    (hl : f.rTensor C (comul c) = h ⊗ₜ[R] c) (hr : f.lTensor C (comul c) = c ⊗ₜ[R] g) :
    ∃ (W : Subcomodule R C C) (m : W) (φ : Module.Dual R W),
      Module.Finite R W ∧ Module.Projective R W ∧ (m : C) = c ∧
      (∀ w : W, φ w = counit (R := R) (w : C)) ∧
      f.lTensor W (coact (R := R) (C := C) m) = m ⊗ₜ[R] g ∧
      (∀ w : W, f (matrixCoefficient (R := R) (C := C) φ w) = φ w • h) ∧
      matrixCoefficient (R := R) (C := C) φ m = c := by
  obtain ⟨W, hW, hfin, hcW⟩ :=
    Subcomodule.exists_finite_le_of_mem (LinearMap.mem_leftSemiInvariants.2 hl)
  have : Module.Finite R W := hfin
  have : Module.IsTorsionFree R W := inferInstanceAs (Module.IsTorsionFree R W.toSubmodule)
  have : Module.FinitePresentation R W := Module.finitePresentation_of_finite R W
  let φ : Module.Dual R W := (counit (R := R) (A := C)).comp (SMulMemClass.subtype W)
  have hφ (w : W) : matrixCoefficient (R := R) (C := C) φ w = w :=
    matrixCoefficient_counit_comp_subtype W w
  refine ⟨W, ⟨c, hcW⟩, φ, hfin, Module.Flat.projective_of_finitePresentation, rfl,
    fun _ ↦ rfl, ?_, fun w ↦ ?_, hφ _⟩
  · apply Module.Flat.rTensor_preserves_injective_linearMap (M := D) W.subtype.toLinearMap
      W.subtype_injective
    rw [← LinearMap.lTensor_rTensor_comm, Subcomodule.subtype_toLinearMap, W.subtype_rTensor_coact]
    simpa using hr
  · rw [hφ]
    exact TauCeti.Coalgebra.apply_eq_counit_smul_of_rTensor_comul_eq_tmul
      (LinearMap.mem_leftSemiInvariants.1 (hW w.property))

end TauCeti.Comodule
