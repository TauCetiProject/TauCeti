/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Cons
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant pairing of a rank two comodule

Let `M` be a comodule over a commutative bialgebra `C`, free of rank two with a basis `(b₀, b₁)`,
and let the determinant of its coefficient matrix be a group-like element `d`. Then the form
`v ⊗ w ↦ v₀ w₁ - v₁ w₀` is a morphism from `M ⊗ M` to the rank one comodule
`GroupLike.line d`, and `r ↦ r • (b₁ ⊗ b₀ - b₀ ⊗ b₁)` is a morphism in the other
direction. The composite from the line to itself is `-2`.

The main example is the standard representation of `GL₂`, with `d` the determinant. The hypothesis
on the coefficient matrix is `TauCeti.GeneralLinear.det_coefficientMatrix_basisFun` in this case.
-/

public section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

attribute [local instance] Comodule.tensor

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [Bialgebra R C]
  {M : Type u} [AddCommGroup M] [Module R M] [Comodule R C M] [Module.Finite R M]
  (b : Basis (Fin 2) R M) {d : GroupLike R C}

/-- The linear map `1 ↦ b₁ ⊗ b₀ - b₀ ⊗ b₁`. -/
private noncomputable def cupLinear : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R _ (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1)

/-- The linear form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`, the determinant in the basis `b`. -/
private noncomputable def capLinear : M ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift b.det.toMultilinearMap.toBilinMap

omit [Module.Finite R M] in
private theorem cupLinear_apply (r : R) :
    cupLinear b r = r • (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) := by
  simp [cupLinear]

omit [Module.Finite R M] in
private theorem capLinear_tmul (v w : M) :
    capLinear b (v ⊗ₜ w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
  rw [capLinear, TensorProduct.lift.tmul, MultilinearMap.toBilinMap_apply]
  exact b.det_vecCons_fin_two v w

variable {b}

omit [Module.Finite R M] in
private theorem coact_cup_one (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) =
      (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) ⊗ₜ[R] (d : C) := by
  -- The transposed coefficient matrix scales the area form of two coordinate vectors by `d`.
  have hd (k l : Fin 2) : Comodule.coefficientMatrix (C := C) b k 1 *
        Comodule.coefficientMatrix (C := C) b l 0 -
      Comodule.coefficientMatrix (C := C) b k 0 * Comodule.coefficientMatrix (C := C) b l 1 =
      d * ((Pi.single l 1 : Fin 2 → C) 0 * (Pi.single k 1 : Fin 2 → C) 1 -
        (Pi.single l 1 : Fin 2 → C) 1 * (Pi.single k 1 : Fin 2 → C) 0) := by
    rw [← h, ← Matrix.det_transpose, ← Matrix.mulVec_area_fin_two]
    simp [mul_comm]
  rw [map_sub, Module.Basis.tensor_coact_basis_tmul_basis,
    Module.Basis.tensor_coact_basis_tmul_basis]
  simp only [← Finset.sum_sub_distrib, ← TensorProduct.tmul_sub, hd]
  simp [Fin.sum_univ_two, TensorProduct.sub_tmul, TensorProduct.tmul_neg, neg_add_eq_sub]

omit [Module.Finite R M] in
private theorem map_cap_coact (h : (Comodule.coefficientMatrix (C := C) b).det = d) (i j : Fin 2) :
    TensorProduct.map (capLinear b) LinearMap.id
        (Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j)) =
      capLinear b (b i ⊗ₜ b j) ⊗ₜ[R] (d : C) := by
  -- The coefficient matrix scales the area form of two coordinate vectors by `d`.
  have hd : Comodule.coefficientMatrix (C := C) b 0 i * Comodule.coefficientMatrix (C := C) b 1 j -
      Comodule.coefficientMatrix (C := C) b 1 i * Comodule.coefficientMatrix (C := C) b 0 j =
      capLinear b (b i ⊗ₜ b j) • (d : C) := by
    have hA := Matrix.mulVec_area_fin_two (Comodule.coefficientMatrix (C := C) b)
      (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hA
    rw [hA, h, capLinear_tmul]
    fin_cases i <;> fin_cases j <;> simp
  have ht : capLinear b (b i ⊗ₜ b j) ⊗ₜ[R] (d : C) =
      (1 : R) ⊗ₜ[R] (capLinear b (b i ⊗ₜ b j) • (d : C)) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [Module.Basis.tensor_coact_basis_tmul_basis, ht, ← hd]
  simp [Fin.sum_univ_two, capLinear_tmul, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    TensorProduct.neg_tmul, sub_eq_add_neg]

/-- **The determinant cup** `r ↦ r • (b₁ ⊗ b₀ - b₀ ⊗ b₁)`, from the line of the determinant `d` of a
rank two comodule `M` to `M ⊗ M`. -/
noncomputable def detLineCup (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    d.line ⟶ (of M ⊗ of M : FGComoduleCat.{u, v, u} R C) :=
  letI : Comodule R C R := Comodule.groupLike d
  ofHom { cupLinear b with
    map_coact := LinearMap.ext_ring <| by
      simpa [Comodule.groupLike_coact_apply, cupLinear_apply] using (coact_cup_one h).symm }

/-- **The determinant cap** `v ⊗ w ↦ v₀ w₁ - v₁ w₀`, from `M ⊗ M` to the line of the determinant `d`
of a rank two comodule `M`. -/
noncomputable def detLineCap (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    (of M ⊗ of M : FGComoduleCat.{u, v, u} R C) ⟶ d.line :=
  letI : Comodule R C R := Comodule.groupLike d
  ofHom { capLinear b with
    map_coact := TensorProduct.ext <| b.ext fun i ↦ b.ext fun j ↦ by
      simpa [Comodule.groupLike_coact_apply, capLinear_tmul, TensorProduct.sub_tmul] using
        map_cap_coact h i j }

-- The morphisms `detLineCup` and `detLineCap` are the maps `cupLinear b` and `capLinear b`, wrapped
-- as morphisms of finitely generated comodules. The next three proofs use this.

@[simp]
theorem detLineCup_apply (h : (Comodule.coefficientMatrix (C := C) b).det = d) (r : R) :
    detLineCup h r = r • (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) :=
  cupLinear_apply b r

@[simp]
theorem detLineCap_tmul (h : (Comodule.coefficientMatrix (C := C) b).det = d) (v w : M) :
    detLineCap h (v ⊗ₜ[R] w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 :=
  capLinear_tmul b v w

/-- **The closed circle of the determinant pairing is `-2`.** -/
@[reassoc (attr := simp)]
theorem detLineCup_comp_detLineCap (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    detLineCup h ≫ detLineCap h = (-2 : R) • 𝟙 d.line := by
  have hc : capLinear b (cupLinear b 1) = (-2 : R) • (1 : R) := by
    rw [cupLinear_apply, one_smul, map_sub, capLinear_tmul, capLinear_tmul]
    simp only [Basis.repr_self, Finsupp.single_apply]
    norm_num
  exact hom_ext_toLinearMap (LinearMap.ext_ring hc)

end TauCeti.FGComoduleCat
