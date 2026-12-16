/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Biregular
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.LeftRegular

/-!
# Matrix coefficients under the two-sided regular coaction

Let `M` be a finite projective right comodule over a Hopf algebra `H`, for instance a finite
dimensional representation of an affine group `G` with coordinate algebra `H`. The matrix
coefficient `c(φ, m) = (φ ⊗ id) ρ(m)` is the function `g ↦ φ(g m)`, and the two-sided regular
action `((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G` sends it to the matrix coefficient of the
contragredient translate `a · φ = φ ∘ a⁻¹` and the translate `b m`:

```text
((a, b) · c(φ, m))(g) = φ(a⁻¹ g b m) = c(a · φ, b m)(g).
```

In coordinates, the two-sided regular coaction `TauCeti.Comodule.biregularCoact` of a matrix
coefficient is

```text
biregularCoact (c(φ, m)) = ∑ c(φ₀, m₀) ⊗ (φ₁ ⊗ m₁),
```

where `dualCoact φ = ∑ φ₀ ⊗ φ₁` and `ρ(m) = ∑ m₀ ⊗ m₁`. So the coefficient map `M* ⊗ M → H` is
a morphism of comodules over `H ⊗ H`, from the external tensor product of the dual comodule
`M*` and `M` to the two-sided regular comodule: the first factor of `G × G` acts on `M*` and the
second on `M`. The same holds for the coefficient map `⨁ᵢ Mᵢ* ⊗ Mᵢ → H` of a family of
comodules, which is the map of the algebraic Peter–Weyl theorem.

## Main declarations

* `TauCeti.Comodule.biregularCoact_matrixCoefficient`: the two-sided regular coaction of a matrix
  coefficient.
* `TauCeti.Comodule.biregularCoact_matrixCoefficient_eq_sum`: in a basis `(eⱼ)`,
  `biregularCoact (c(φ, m)) = ∑ⱼ ∑ₗ c(eⱼ*, eₗ) ⊗ (S(c(φ, eⱼ)) ⊗ c(eₗ*, m))`.
* `TauCeti.Comodule.matrixCoefficientTensorHom`: the coefficient map `M* ⊗ M → H` as a morphism
  of comodules over `H ⊗ H`.
* `TauCeti.Comodule.directSumMatrixCoefficientTensorHom`: the assembled coefficient map
  `⨁ᵢ Mᵢ* ⊗ Mᵢ → H` as a morphism of comodules over `H ⊗ H`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.3.7.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

universe u v w

noncomputable section

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

section Single

variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

/-- **Two-sided translation of matrix coefficients.** The two-sided regular coaction of a matrix
coefficient `c(φ, m)` is `∑ c(φ₀, m₀) ⊗ (φ₁ ⊗ m₁)`, where `∑ φ₀ ⊗ φ₁` is the dual coaction of `φ`
and `∑ m₀ ⊗ m₁` is the coaction of `m`: on points, `g ↦ φ(a⁻¹ g b m)` is the coefficient of
`b m` against the contragredient translate `a · φ = φ ∘ a⁻¹`. -/
theorem biregularCoact_matrixCoefficient (φ : Module.Dual R M) (m : M) :
    biregularCoact R H (matrixCoefficient (C := H) φ m) =
      (matrixCoefficientTensor (R := R) (C := H) (M := M)).rTensor (H ⊗[R] H)
        (TensorProduct.tensorTensorTensorComm R (Module.Dual R M) H M H
          (dualCoact (H := H) φ ⊗ₜ[R] coact (R := R) (C := H) m)) := by
  rw [biregularCoact_apply, comul_matrixCoefficient]
  induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul x c =>
    rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, matrixCoefficientLinear_apply,
      leftRegularCoact_matrixCoefficient, LinearMap.id_apply]
    induction dualCoact (H := H) φ using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul ψ h => simp

omit [Module.Finite R M] [Module.Projective R M] in
/-- **Two-sided translation of matrix coefficients in a basis.** For a basis `(eⱼ)` of `M`, the
two-sided regular coaction of `c(φ, m)` is `∑ⱼ ∑ₗ c(eⱼ*, eₗ) ⊗ (S(c(φ, eⱼ)) ⊗ c(eₗ*, m))`. -/
theorem biregularCoact_matrixCoefficient_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (φ : Module.Dual R M) (m : M) :
    biregularCoact R H (matrixCoefficient (C := H) φ m) =
      ∑ j, ∑ l, matrixCoefficient (C := H) (b.dualBasis j) (b l) ⊗ₜ[R]
        (HopfAlgebra.antipode R (matrixCoefficient (C := H) φ (b j)) ⊗ₜ[R]
          matrixCoefficient (C := H) (b.coord l) m) := by
  have := Module.Finite.of_basis b
  have := Module.Projective.of_basis b
  rw [Finset.sum_comm]
  simp [biregularCoact_matrixCoefficient, dualCoact_eq_sum b,
    coact_eq_sum_basis_matrixCoefficient (C := H) b m, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]

/-- The coefficient map `M* ⊗ M → H` intertwines the external coaction of the dual comodule `M*`
and `M` with the two-sided regular coaction. -/
theorem biregularCoact_matrixCoefficientTensor (z : Module.Dual R M ⊗[R] M) :
    letI := dual R H M
    biregularCoact R H (matrixCoefficientTensor (C := H) z) =
      (matrixCoefficientTensor (R := R) (C := H) (M := M)).rTensor (H ⊗[R] H)
        (externalCoact (R := R) (B := H) (C := H) z) := by
  let := dual R H M
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul φ m =>
    rw [matrixCoefficientTensor_tmul, biregularCoact_matrixCoefficient, externalCoact_tmul,
      dual_coact]

variable (R H M) in
/-- The coefficient map `M* ⊗ M → H`, `φ ⊗ m ↦ c(φ, m)`, as a morphism of comodules over
`H ⊗ H`, from the external tensor product of the dual comodule `M*` and `M` to the two-sided
regular comodule. For a representation `M` of an affine group `G`, the map
`φ ⊗ m ↦ (g ↦ φ(g m))` is equivariant for the action `((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G`,
the first factor acting on `M*` and the second on `M`. -/
def matrixCoefficientTensorHom :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := biregular R H
    Hom R (H ⊗[R] H) (Module.Dual R M ⊗[R] M) H :=
  letI := dual R H M
  letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  letI := biregular R H
  { toLinearMap := matrixCoefficientTensor
    map_coact := LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, externalTensor_coact, biregular_coact,
        biregularCoact_matrixCoefficientTensor, LinearMap.rTensor_def] }

/-- The underlying linear map of `matrixCoefficientTensorHom` is `matrixCoefficientTensor`. -/
@[simp]
theorem matrixCoefficientTensorHom_toLinearMap :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := biregular R H
    (matrixCoefficientTensorHom R H M).toLinearMap = matrixCoefficientTensor :=
  (rfl)

/-- Evaluating `matrixCoefficientTensorHom` is `matrixCoefficientTensor`. -/
@[simp]
theorem matrixCoefficientTensorHom_apply (z : Module.Dual R M ⊗[R] M) :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := biregular R H
    matrixCoefficientTensorHom R H M z = matrixCoefficientTensor (C := H) z :=
  (rfl)

end Single

section Family

variable {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, Comodule R H (M i)] [∀ i, Module.Finite R (M i)]
  [∀ i, Module.Projective R (M i)]

variable (R H) in
/-- The assembled coefficient map `⨁ᵢ Mᵢ* ⊗ Mᵢ → H` of a family of finite projective comodules,
as a morphism of comodules over `H ⊗ H`, from the direct sum of the external tensor products of
the dual comodules `Mᵢ*` and the `Mᵢ` to the two-sided regular comodule. For representations
`Mᵢ` of an affine group `G`, the map is equivariant for the action
`((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G`, the first factor acting on the `Mᵢ*` and the second on
the `Mᵢ`. -/
def directSumMatrixCoefficientTensorHom :
    letI : ∀ i, Comodule R (H ⊗[R] H) (Module.Dual R (M i) ⊗[R] M i) := fun i ↦
      letI := dual R H (M i)
      externalTensor
    letI := directSum (R := R) (C := H ⊗[R] H) fun i ↦ Module.Dual R (M i) ⊗[R] M i
    letI := biregular R H
    Hom R (H ⊗[R] H) (⨁ i, Module.Dual R (M i) ⊗[R] M i) H :=
  letI : ∀ i, Comodule R (H ⊗[R] H) (Module.Dual R (M i) ⊗[R] M i) := fun i ↦
    letI := dual R H (M i)
    externalTensor
  letI := biregular R H
  directSumDesc (fun i ↦ Module.Dual R (M i) ⊗[R] M i) fun i ↦
    matrixCoefficientTensorHom R H (M i)

/-- The underlying linear map of `directSumMatrixCoefficientTensorHom` is
`directSumMatrixCoefficientTensor`. -/
@[simp]
theorem directSumMatrixCoefficientTensorHom_toLinearMap :
    letI : ∀ i, Comodule R (H ⊗[R] H) (Module.Dual R (M i) ⊗[R] M i) := fun i ↦
      letI := dual R H (M i)
      externalTensor
    letI := directSum (R := R) (C := H ⊗[R] H) fun i ↦ Module.Dual R (M i) ⊗[R] M i
    letI := biregular R H
    (directSumMatrixCoefficientTensorHom R H M).toLinearMap =
      directSumMatrixCoefficientTensor (C := H) M := by
  let : ∀ i, Comodule R (H ⊗[R] H) (Module.Dual R (M i) ⊗[R] M i) := fun i ↦
    letI := dual R H (M i)
    externalTensor
  let := directSum (R := R) (C := H ⊗[R] H) fun i ↦ Module.Dual R (M i) ⊗[R] M i
  let := biregular R H
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun z ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, directSumMatrixCoefficientTensor_lof,
    Hom.coe_toLinearMap, directSumMatrixCoefficientTensorHom, directSumDesc_lof,
    matrixCoefficientTensorHom_apply]

/-- **Two-sided equivariance of the assembled coefficient map.** The coefficient map
`⨁ᵢ Mᵢ* ⊗ Mᵢ → H` intertwines the direct sum of the external coactions of the dual comodules
`Mᵢ*` and the `Mᵢ` with the two-sided regular coaction. -/
theorem biregularCoact_directSumMatrixCoefficientTensor
    (x : ⨁ i, Module.Dual R (M i) ⊗[R] M i) :
    letI : ∀ i, Comodule R (H ⊗[R] H) (Module.Dual R (M i) ⊗[R] M i) := fun i ↦
      letI := dual R H (M i)
      externalTensor
    biregularCoact R H (directSumMatrixCoefficientTensor (C := H) M x) =
      (directSumMatrixCoefficientTensor (C := H) M).rTensor (H ⊗[R] H)
        (directSumCoact (R := R) (C := H ⊗[R] H) (fun i ↦ Module.Dual R (M i) ⊗[R] M i) x) := by
  let : ∀ i, Comodule R (H ⊗[R] H) (Module.Dual R (M i) ⊗[R] M i) := fun i ↦
    letI := dual R H (M i)
    externalTensor
  let := directSum (R := R) (C := H ⊗[R] H) fun i ↦ Module.Dual R (M i) ⊗[R] M i
  let := biregular R H
  have h := (directSumMatrixCoefficientTensorHom R H M).map_coact_apply x
  rw [directSum_coact, biregular_coact, directSumMatrixCoefficientTensorHom_toLinearMap,
    ← Hom.coe_toLinearMap, directSumMatrixCoefficientTensorHom_toLinearMap] at h
  exact h.symm

end Family

end

end TauCeti.Comodule
