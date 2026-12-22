/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import Mathlib.Tactic.LinearCombination

/-!
# The determinant pairing of a rank two comodule

Let `M` be a comodule over a commutative bialgebra `C`, free of rank two with a basis `(b₀, b₁)`,
and let the determinant of its coefficient matrix be a group-like element `d`. Then the form
`v ⊗ w ↦ v₀ w₁ - v₁ w₀` is a morphism from `M ⊗ M` to the rank one comodule
`TauCeti.FGComoduleCat.line d`, and `r ↦ r • (b₁ ⊗ b₀ - b₀ ⊗ b₁)` is a morphism in the other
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

/-- The linear form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. -/
private noncomputable def capLinear : M ⊗[R] M →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (b.coord 0) (b.coord 1) -
    LinearMap.mul' R R ∘ₗ TensorProduct.map (b.coord 1) (b.coord 0)

omit [Module.Finite R M] in
private theorem cupLinear_apply (r : R) :
    cupLinear b r = r • (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) := by
  simp [cupLinear]

omit [Module.Finite R M] in
private theorem capLinear_tmul (v w : M) :
    capLinear b (v ⊗ₜ w) = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
  simp [capLinear]

omit [Module.Finite R M] in
/-- The coaction of `M ⊗ M` on a tensor product of basis vectors, in terms of the coefficient
matrix. -/
private theorem coact_basis_tmul_basis (i j : Fin 2) :
    Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j) =
      ∑ k, ∑ l, (b k ⊗ₜ[R] b l) ⊗ₜ[R]
        (Comodule.coefficientMatrix (C := C) b k i *
          Comodule.coefficientMatrix (C := C) b l j) := by
  rw [Comodule.tensor_coact, Comodule.tensorCoact_tmul,
    Comodule.coact_basis_eq_sum_coefficientMatrix, Comodule.coact_basis_eq_sum_coefficientMatrix,
    TensorProduct.sum_tmul, map_sum]
  simp only [TensorProduct.tmul_sum, map_sum, Comodule.tensorCombine_tmul_tmul]

variable {b}

omit [Module.Finite R M] in
private theorem coact_cup_one (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b 1 ⊗ₜ b 0 - b 0 ⊗ₜ b 1) =
      (b 1 ⊗ₜ[R] b 0 - b 0 ⊗ₜ[R] b 1) ⊗ₜ[R] (d : C) := by
  rw [map_sub, coact_basis_tmul_basis, coact_basis_tmul_basis]
  rw [Matrix.det_fin_two] at h
  generalize Comodule.coefficientMatrix (C := C) b = c at h ⊢
  have h00 : c 0 1 * c 0 0 = c 0 0 * c 0 1 := mul_comm _ _
  have h01 : c 0 1 * c 1 0 = c 0 0 * c 1 1 - d := by linear_combination -h
  have h10 : c 1 1 * c 0 0 = c 1 0 * c 0 1 + d := by linear_combination h
  have h11 : c 1 1 * c 1 0 = c 1 0 * c 1 1 := mul_comm _ _
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul]
  abel

omit [Module.Finite R M] in
private theorem map_cap_coact (h : (Comodule.coefficientMatrix (C := C) b).det = d) (i j : Fin 2) :
    TensorProduct.map (capLinear b) LinearMap.id
        (Comodule.coact (R := R) (C := C) (M := M ⊗[R] M) (b i ⊗ₜ b j)) =
      capLinear b (b i ⊗ₜ b j) ⊗ₜ[R] (d : C) := by
  have h00 : capLinear b (b 0 ⊗ₜ b 0) = 0 := by simp [capLinear_tmul]
  have h01 : capLinear b (b 0 ⊗ₜ b 1) = 1 := by simp [capLinear_tmul]
  have h10 : capLinear b (b 1 ⊗ₜ b 0) = -1 := by simp [capLinear_tmul]
  have h11 : capLinear b (b 1 ⊗ₜ b 1) = 0 := by simp [capLinear_tmul]
  rw [coact_basis_tmul_basis]
  rw [Matrix.det_fin_two] at h
  generalize Comodule.coefficientMatrix (C := C) b = c at h ⊢
  simp only [Fin.sum_univ_two, map_add, TensorProduct.map_tmul, LinearMap.id_apply, h00, h01, h10,
    h11, TensorProduct.zero_tmul, zero_add, add_zero, TensorProduct.neg_tmul,
    ← TensorProduct.tmul_neg, ← TensorProduct.tmul_add, ← sub_eq_add_neg]
  revert i j
  simp only [Fin.forall_fin_two, h00, h01, h10, h11, TensorProduct.zero_tmul,
    TensorProduct.neg_tmul, ← TensorProduct.tmul_neg]
  have h0 (i : Fin 2) : c 0 i * c 1 i - c 1 i * c 0 i = 0 := by ring
  refine ⟨⟨?_, congrArg _ ?_⟩, congrArg _ ?_, ?_⟩
  · rw [h0, TensorProduct.tmul_zero]
  · linear_combination h
  · linear_combination -h
  · rw [h0, TensorProduct.tmul_zero]

/-- **The determinant cup** `r ↦ r • (b₁ ⊗ b₀ - b₀ ⊗ b₁)`, from the line of the determinant `d` of a
rank two comodule `M` to `M ⊗ M`. -/
noncomputable def detLineCup (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    line d ⟶ (of M ⊗ of M : FGComoduleCat.{u, v, u} R C) :=
  letI : Comodule R C R := Comodule.groupLike d
  ofHom { cupLinear b with
    map_coact := LinearMap.ext_ring <| by
      simpa [Comodule.groupLike_coact_apply, cupLinear_apply] using (coact_cup_one h).symm }

/-- **The determinant cap** `v ⊗ w ↦ v₀ w₁ - v₁ w₀`, from `M ⊗ M` to the line of the determinant `d`
of a rank two comodule `M`. -/
noncomputable def detLineCap (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    (of M ⊗ of M : FGComoduleCat.{u, v, u} R C) ⟶ line d :=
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
theorem detLineCup_comp_detLineCap (h : (Comodule.coefficientMatrix (C := C) b).det = d) :
    detLineCup h ≫ detLineCap h = (-2 : R) • 𝟙 (line d) := by
  have hc : capLinear b (cupLinear b 1) = (-2 : R) • (1 : R) := by
    rw [cupLinear_apply, one_smul, map_sub, capLinear_tmul, capLinear_tmul]
    simp only [Basis.repr_self, Finsupp.single_apply]
    norm_num
  exact hom_ext_toLinearMap (LinearMap.ext_ring hc)

end TauCeti.FGComoduleCat
