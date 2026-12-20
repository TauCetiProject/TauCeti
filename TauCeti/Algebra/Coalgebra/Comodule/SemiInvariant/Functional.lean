/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism

/-!
# Semi-invariant functionals on a comodule

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `h`
be an element of `D`. A functional `φ` on a comodule `V` is semi-invariant when
`f (c(φ, v)) = φ v • h` for each `v`, where `c(φ, v)` is the matrix coefficient.

## Main declarations

* `LinearMap.semiInvariantFunctionals`: the submodule of the semi-invariant functionals.
* `TauCeti.Comodule.Hom.comp_mem_semiInvariantFunctionals`: the pullback along a morphism of
  comodules preserves semi-invariant functionals.
* `LinearMap.counit_mem_semiInvariantFunctionals`: for flat `C` and a semi-invariant functional `φ`,
  the counit is semi-invariant on the range of the matrix coefficient morphism of `φ`.
-/

public section

namespace LinearMap

open TauCeti TauCeti.Comodule

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D]

section

variable (f : C →ₗ[R] D) (h : D) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The semi-invariant functionals on a comodule `V`: the functionals `φ` for which the matrix
coefficient satisfies `f (c(φ, v)) = φ v • h` for each `v`. -/
def semiInvariantFunctionals : Submodule R (Module.Dual R V) :=
  eqLocus (f.compRight R ∘ₗ matrixCoefficientBilinear (R := R) (C := C) (M := V))
    (smulRightₗ.flip h)

end

variable {f : C →ₗ[R] D} {h : D} {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

@[simp]
theorem mem_semiInvariantFunctionals {φ : Module.Dual R V} :
    φ ∈ f.semiInvariantFunctionals h V ↔
      ∀ v : V, f (matrixCoefficient (R := R) (C := C) φ v) = φ v • h := by
  simp [semiInvariantFunctionals, LinearMap.ext_iff]

/-- The counit is a semi-invariant functional on the range of the matrix coefficient morphism of a
semi-invariant functional. -/
theorem counit_mem_semiInvariantFunctionals [Module.Flat R C] {φ : Module.Dual R V}
    (hφ : φ ∈ f.semiInvariantFunctionals h V) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ
        (Hom.range (matrixCoefficientHom (C := C) φ)).subtype.toLinearMap ∈
      f.semiInvariantFunctionals h (Hom.range (matrixCoefficientHom (C := C) φ)) := by
  rw [mem_semiInvariantFunctionals] at hφ ⊢
  rintro ⟨c, hc⟩
  obtain ⟨v, hv⟩ := Hom.mem_range.1 hc
  have hcv : c = matrixCoefficient (R := R) (C := C) φ v :=
    hv.symm.trans (matrixCoefficientHom_apply φ v)
  have hcounit : Coalgebra.counit (R := R) (A := C)
      ((Hom.range (matrixCoefficientHom (C := C) φ)).subtype ⟨c, hc⟩) = φ v := by
    rw [Subcomodule.subtype_apply, ← counit_matrixCoefficient (C := C) φ v, ← hcv]
  rw [← matrixCoefficient_map, matrixCoefficient_counit_self, Subcomodule.subtype_apply]
  refine (congrArg f hcv).trans ((hφ v).trans ?_)
  exact congrArg (· • h) hcounit.symm

end LinearMap

namespace TauCeti.Comodule.Hom

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] {f : C →ₗ[R] D} {h : D} {V W : Type*} [AddCommMonoid V]
  [Module R V] [Comodule R C V] [AddCommMonoid W] [Module R W] [Comodule R C W]

/-- The pullback of a semi-invariant functional along a morphism of comodules is
semi-invariant. -/
theorem comp_mem_semiInvariantFunctionals (i : Hom R C V W) {φ : Module.Dual R W}
    (hφ : φ ∈ f.semiInvariantFunctionals h W) :
    φ ∘ₗ i.toLinearMap ∈ f.semiInvariantFunctionals h V := by
  rw [LinearMap.mem_semiInvariantFunctionals] at hφ ⊢
  intro v
  rw [← matrixCoefficient_map]
  exact hφ (i v)

end TauCeti.Comodule.Hom
