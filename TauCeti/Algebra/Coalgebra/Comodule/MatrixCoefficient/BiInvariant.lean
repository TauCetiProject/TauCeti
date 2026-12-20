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
elements that are invariant on the left. These elements form a subcomodule, because the right
coaction commutes with the left translations.

Fargues and Scholze use this presentation to define the excursion operator of a function: `c` is the
coefficient of an excursion datum with `α_c = c` and `β_c` the evaluation at the unit.

## Main declarations

* `TauCeti.Comodule.leftSemiInvariants`: the subcomodule of the left semi-invariant elements.
* `TauCeti.Comodule.map_eq_counit_smul_of_rTensor_comul_eq`: the counit is a semi-invariant
  functional on the left semi-invariant elements.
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
  [AddCommGroup D] [Module R D] (f : C →ₗ[R] D) (h : D)

/-- The linear map `c ↦ (f ⊗ id)(Δ c) - h ⊗ c`. Its kernel is the module of left semi-invariants. -/
private noncomputable def leftDefect : C →ₗ[R] D ⊗[R] C :=
  f.rTensor C ∘ₗ comul - TensorProduct.mk R D C h

/-- The map `(f ⊗ id) ∘ Δ` on the first factor of `Δ c` is, by coassociativity, the map `id ⊗ Δ`
after `(f ⊗ id) ∘ Δ`. -/
private theorem rTensor_comp_comul_rTensor_comul (c : C) :
    (f.rTensor C ∘ₗ comul).rTensor C (comul c) =
      (TensorProduct.assoc R D C C).symm (comul.lTensor D (f.rTensor C (comul (R := R) c))) := by
  have h₁ : (f.rTensor C).rTensor C ∘ₗ (TensorProduct.assoc R C C C).symm.toLinearMap =
      (TensorProduct.assoc R D C C).symm.toLinearMap ∘ₗ f.rTensor (C ⊗[R] C) := by
    ext x y z
    simp
  have h₂ := LinearMap.congr_fun h₁ (comul.lTensor C (comul c))
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← Coalgebra.coassoc_symm_apply]
  exact h₂.trans (congrArg (TensorProduct.assoc R D C C).symm (LinearMap.congr_fun
    ((LinearMap.rTensor_comp_lTensor ..).trans (LinearMap.lTensor_comp_rTensor ..).symm) _))

private theorem rTensor_leftDefect_comul {c : C} (hc : leftDefect f h c = 0) :
    (leftDefect f h).rTensor C (comul c) = 0 := by
  have hc' : f.rTensor C (comul c) = h ⊗ₜ[R] c := sub_eq_zero.1 hc
  have hmk : (TensorProduct.mk R D C h).rTensor C =
      (TensorProduct.assoc R D C C).symm.toLinearMap ∘ₗ TensorProduct.mk R D (C ⊗[R] C) h := by
    ext x y
    simp
  rw [leftDefect, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero,
    rTensor_comp_comul_rTensor_comul, hc', hmk]
  simp

/-- The elements `c` of `C` with `(f ⊗ id)(Δ c) = h ⊗ c` form a subcomodule of the regular
comodule. For a function on a group this says that the function is semi-invariant under the left
translations by a subgroup, and the coaction is the right translation. -/
noncomputable def leftSemiInvariants [Module.Flat R C] : Subcomodule R C C :=
  .ofSubmodule (LinearMap.ker (leftDefect f h)) fun _ hc ↦
    (Module.Flat.rTensor_exact C (LinearMap.exact_subtype_ker_map (leftDefect f h)) _).1
      (rTensor_leftDefect_comul f h hc)

variable {f h}

@[simp]
theorem mem_leftSemiInvariants [Module.Flat R C] {c : C} :
    c ∈ leftSemiInvariants f h ↔ f.rTensor C (comul c) = h ⊗ₜ[R] c :=
  sub_eq_zero (b := TensorProduct.mk R D C h c)

/-- The value of `f` at a left semi-invariant element `c` is `ε(c) h`, for the counit `ε`. -/
theorem map_eq_counit_smul_of_rTensor_comul_eq {c : C}
    (hc : f.rTensor C (comul c) = h ⊗ₜ[R] c) : f c = counit (R := R) c • h := by
  have h₁ := congrArg (TensorProduct.rid R D) (congrArg ((counit (R := R) (A := C)).lTensor D) hc)
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, lTensor_counit_comul] at h₁
  simpa using h₁

/-- **The finite presentation of a bi-invariant coefficient function.** Let `c` be an element of a
projective coalgebra over a Dedekind domain, with `(f ⊗ id)(Δ c) = h ⊗ c` and
`(id ⊗ f)(Δ c) = c ⊗ g`. Then there is a finite projective subcomodule `W` of the regular comodule
that contains `c`, such that `c` is a semi-invariant vector of `W`, the counit is a semi-invariant
functional on `W`, and `c` is the matrix coefficient of this vector and this functional. -/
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
    Subcomodule.exists_finite_le_of_mem (mem_leftSemiInvariants.2 hl)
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
    have h₁ := W.subtype.map_coact_apply ⟨c, hcW⟩
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply]
    refine (congrArg (f.lTensor C) h₁).trans ?_
    simpa using hr
  · rw [hφ]
    exact map_eq_counit_smul_of_rTensor_comul_eq (mem_leftSemiInvariants.1 (hW w.property))

end TauCeti.Comodule
