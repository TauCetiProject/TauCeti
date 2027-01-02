/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular

/-!
# Semi-invariant functionals on a comodule

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `h`
be an element of `D`. A functional `φ` on a comodule `V` is semi-invariant when
`f (c(φ, v)) = φ v • h` for each `v`, where `c(φ, v)` is the matrix coefficient.

## Main declarations

* `LinearMap.semiInvariantFunctionals`: the submodule of the semi-invariant functionals.
* `TauCeti.Comodule.Hom.comp_mem_semiInvariantFunctionals`: the pullback along a morphism of
  comodules preserves semi-invariant functionals.
* `LinearMap.coprod_mem_semiInvariantFunctionals`: the functional on a product of two comodules
  given by two semi-invariant functionals is semi-invariant.
* `LinearMap.counit_comp_subtype_range_matrixCoefficientHom_mem_semiInvariantFunctionals`:
  for flat `C` and a
  semi-invariant functional `φ`,
  the counit is semi-invariant on the range of the matrix coefficient morphism of `φ`.
* `LinearMap.lTensor_comul_matrixCoefficient` and `LinearMap.rTensor_comul_matrixCoefficient`: the
  matrix coefficient of a semi-invariant vector is semi-invariant on the right, and the matrix
  coefficient of a semi-invariant functional is semi-invariant on the left.
* `LinearMap.semiInvariantFunctionals_comp`: the semi-invariant functionals along a composite are
  the semi-invariant functionals on the corestricted comodule.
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
theorem counit_comp_subtype_range_matrixCoefficientHom_mem_semiInvariantFunctionals
    [Module.Flat R C] {φ : Module.Dual R V}
    (hφ : φ ∈ f.semiInvariantFunctionals h V) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ
        (Hom.range (matrixCoefficientHom (C := C) φ)).subtype.toLinearMap ∈
      f.semiInvariantFunctionals h (Hom.range (matrixCoefficientHom (C := C) φ)) := by
  rw [mem_semiInvariantFunctionals] at hφ ⊢
  rintro ⟨c, hc⟩
  obtain ⟨v, rfl⟩ := Hom.mem_range.1 hc
  simp only [Subcomodule.subtype_toLinearMap, matrixCoefficient_counit_comp_subtype,
    LinearMap.comp_apply, SMulMemClass.subtype_apply, matrixCoefficientHom_apply,
    counit_matrixCoefficient]
  exact hφ v

/-- The matrix coefficient `c(φ, m)` of a semi-invariant vector `m` of weight `g` satisfies
`(id ⊗ f)(Δ c) = c ⊗ g`. -/
theorem lTensor_comul_matrixCoefficient {g : D} {m : V} (hm : m ∈ f.semiInvariants g V)
    (φ : Module.Dual R V) :
    f.lTensor C (Coalgebra.comul (R := R) (matrixCoefficient (R := R) (C := C) φ m)) =
      matrixCoefficient (R := R) (C := C) φ m ⊗ₜ[R] g := by
  -- The matrix coefficient is the image of `m` in the regular comodule, with coaction `Δ`.
  rw [← matrixCoefficientHom_apply]
  exact mem_semiInvariants.mp ((matrixCoefficientHom (C := C) φ).map_mem_semiInvariants hm)

/-- The matrix coefficient `c(φ, v)` of a semi-invariant functional `φ` of weight `h` satisfies
`(f ⊗ id)(Δ c) = h ⊗ c`. -/
theorem rTensor_comul_matrixCoefficient {φ : Module.Dual R V}
    (hφ : φ ∈ f.semiInvariantFunctionals h V) (v : V) :
    f.rTensor C (Coalgebra.comul (R := R) (matrixCoefficient (R := R) (C := C) φ v)) =
      h ⊗ₜ[R] matrixCoefficient (R := R) (C := C) φ v := by
  have hf : f ∘ₗ matrixCoefficientLinear (R := R) (C := C) φ = toSpanSingleton R D h ∘ₗ φ :=
    ext fun w ↦ mem_semiInvariantFunctionals.mp hφ w
  rw [comul_matrixCoefficient, ← comp_apply, rTensor_comp_map, hf, matrixCoefficient_def]
  induction coact (R := R) (C := C) v with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul w c => simp [TensorProduct.smul_tmul]

/-- The semi-invariant functionals along `f ∘ u`, for a morphism of coalgebras `u`, are the
semi-invariant functionals along `f` on the corestriction along `u`. -/
theorem semiInvariantFunctionals_comp {B : Type*} [AddCommMonoid B] [Module R B] [Coalgebra R B]
    (u : B →ₗc[R] C) (f : C →ₗ[R] D) (h : D) (V : Type*) [AddCommMonoid V] [Module R V]
    [Comodule R B V] :
    (f ∘ₗ u.toLinearMap).semiInvariantFunctionals h V =
      letI : Comodule R C V := Corestrict u
      f.semiInvariantFunctionals h V := by
  ext φ
  simp only [mem_semiInvariantFunctionals, u.matrixCoefficient_corestrict, comp_apply,
    CoalgHom.coe_toLinearMap]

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

namespace LinearMap

open TauCeti TauCeti.Comodule

variable {R C D : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] {f : C →ₗ[R] D} {h : D} {V W : Type*} [AddCommMonoid V]
  [Module R V] [Comodule R C V] [AddCommMonoid W] [Module R W] [Comodule R C W]

-- The product comodule on `V × W` is not a global instance, as in `Comodule.Product`.
attribute [local instance] TauCeti.Comodule.Prod

/-- The functional `(v, w) ↦ φ v + ψ w` on the product of two comodules is semi-invariant if `φ`
and `ψ` are semi-invariant. -/
theorem coprod_mem_semiInvariantFunctionals {φ : Module.Dual R V} {ψ : Module.Dual R W}
    (hφ : φ ∈ f.semiInvariantFunctionals h V) (hψ : ψ ∈ f.semiInvariantFunctionals h W) :
    φ.coprod ψ ∈ f.semiInvariantFunctionals h (V × W) := by
  have hsplit : φ.coprod ψ = φ ∘ₗ (prodFst : Hom R C (V × W) V).toLinearMap +
      ψ ∘ₗ (prodSnd : Hom R C (V × W) W).toLinearMap := by
    rw [prodFst_toLinearMap, prodSnd_toLinearMap]
    exact LinearMap.ext fun x ↦ LinearMap.coprod_apply φ ψ x
  rw [hsplit]
  exact add_mem (prodFst.comp_mem_semiInvariantFunctionals hφ)
    (prodSnd.comp_mem_semiInvariantFunctionals hψ)

end LinearMap
