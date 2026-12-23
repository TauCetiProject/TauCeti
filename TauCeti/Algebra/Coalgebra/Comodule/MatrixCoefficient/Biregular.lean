/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Biregular
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.LeftRegular
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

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

The coefficient map does not distinguish `φ ⊗ f m` from `(φ ∘ f) ⊗ m`, for a comodule
endomorphism `f` of `M`: it factors through the tensor product `M* ⊗_E M` balanced over the ring
`E` of comodule endomorphisms of `M`. The transpose of `f` is a comodule endomorphism of `M*`, so
`G × G` preserves these balancing relations: they form a subcomodule of the external tensor
product (`TauCeti.Comodule.balancingSubcomodule`). Hence `M* ⊗_E M` is a comodule over `H ⊗ H`
(`TauCeti.Comodule.balancedDualTensor`), the first factor of `G × G` still acting on `M*` and the
second on `M`, and the coefficient map `M* ⊗_E M → H` is a morphism of comodules over `H ⊗ H`
(`TauCeti.Comodule.balancedMatrixCoefficientTensorHom`). The same holds for the coefficient map
`⨁ᵢ Mᵢ* ⊗_{Eᵢ} Mᵢ → H` of a family, which is the map of the algebraic Peter–Weyl theorem over a
field that need not be algebraically closed.

## Main declarations

* `TauCeti.Comodule.biregularCoact_matrixCoefficient`: the two-sided regular coaction of a matrix
  coefficient.
* `TauCeti.Comodule.biregularCoact_matrixCoefficient_eq_sum`: in a basis `(eⱼ)`,
  `biregularCoact (c(φ, m)) = ∑ⱼ ∑ₗ c(eⱼ*, eₗ) ⊗ (S(c(φ, eⱼ)) ⊗ c(eₗ*, m))`.
* `TauCeti.Comodule.matrixCoefficientTensorHom`: the coefficient map `M* ⊗ M → H` as a morphism
  of comodules over `H ⊗ H`.
* `TauCeti.Comodule.directSumMatrixCoefficientTensorHom`: the assembled coefficient map
  `⨁ᵢ Mᵢ* ⊗ Mᵢ → H` as a morphism of comodules over `H ⊗ H`.
* `TauCeti.Comodule.balancingSubcomodule`: the balancing relations of `M* ⊗ M`, as a subcomodule
  over `H ⊗ H`.
* `TauCeti.Comodule.balancedDualTensor`: the comodule structure over `H ⊗ H` on the tensor product
  `M* ⊗_E M` balanced over the ring `E` of comodule endomorphisms of `M`.
* `TauCeti.Comodule.balancedDualTensorMkQ`: the quotient map `M* ⊗ M → M* ⊗_E M` as a morphism of
  comodules over `H ⊗ H`.
* `TauCeti.Comodule.balancedMatrixCoefficientTensorHom`: the coefficient map `M* ⊗_E M → H` as a
  morphism of comodules over `H ⊗ H`.
* `TauCeti.Comodule.biregularCoact_balancedMatrixCoefficientTensor`: the coefficient map on
  `M* ⊗_E M` intertwines that coaction with the two-sided regular coaction.
* `TauCeti.Comodule.directSumBalancedMatrixCoefficientTensorHom`: the assembled coefficient map
  `⨁ᵢ Mᵢ* ⊗_{Eᵢ} Mᵢ → H` as a morphism of comodules over `H ⊗ H`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.3.7.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

universe u v w

noncomputable section

section CommSemiring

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

end CommSemiring

/-! ### The tensor product balanced over the comodule endomorphisms -/

section CommRing

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [HopfAlgebra R H]

section Single

variable {M : Type w} [AddCommGroup M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

/-- Modulo the balancing relations, the external coactions of `(φ ∘ f) ⊗ m` and of `φ ⊗ f m`
agree, for a comodule endomorphism `f` of `M`. -/
private theorem rTensor_mkQ_externalCoact_op_smul_tmul (f : Hom R H M M) (φ : Module.Dual R M)
    (m : M) :
    letI := dual R H M
    (BalancedTensorProduct.mkQ R (Hom R H M M)).rTensor (H ⊗[R] H)
        (externalCoact (R := R) (B := H) (C := H) ((MulOpposite.op f • φ) ⊗ₜ[R] m)) =
      (BalancedTensorProduct.mkQ R (Hom R H M M)).rTensor (H ⊗[R] H)
        (externalCoact (R := R) (B := H) (C := H) (φ ⊗ₜ[R] (f • m))) := by
  let := dual R H M
  -- The transpose of `f` on the left factor and `f` on the right factor agree modulo the
  -- balancing relations.
  have hmkQ : BalancedTensorProduct.mkQ R (Hom R H M M) ∘ₗ
        TensorProduct.map f.dualMap.toLinearMap LinearMap.id =
      BalancedTensorProduct.mkQ R (Hom R H M M) ∘ₗ
        TensorProduct.map LinearMap.id f.toLinearMap :=
    TensorProduct.ext' fun ψ n ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
        TensorProduct.map_tmul, BalancedTensorProduct.mkQ_tmul, BalancedTensorProduct.mkQ_tmul,
        Hom.coe_toLinearMap, Hom.dualMap_apply, ← Hom.op_smul_dual, LinearMap.id_apply,
        LinearMap.id_apply, Hom.coe_toLinearMap, ← Hom.smul_def, BalancedTensorProduct.balance]
  -- Both are tensor products of comodule morphisms, so they commute with the external coaction.
  have h₁ := LinearMap.congr_fun (externalCoact_natural f.dualMap (Hom.id R H M)) (φ ⊗ₜ[R] m)
  have h₂ := LinearMap.congr_fun
    (externalCoact_natural (Hom.id R H (Module.Dual R M)) f) (φ ⊗ₜ[R] m)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, Hom.id_toLinearMap,
    LinearMap.id_apply, Hom.coe_toLinearMap] at h₁ h₂
  rw [Hom.dualMap_apply, ← Hom.op_smul_dual] at h₁
  rw [← Hom.smul_def] at h₂
  rw [← h₁, ← h₂, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hmkQ]

/-- The external coaction of a combination of balancing relations is a combination of tensors of
balancing relations with elements of `H ⊗ H`. -/
private theorem externalCoact_mem_range_map_subtype_balancedTensorRelations
    {z : Module.Dual R M ⊗[R] M}
    (hz : z ∈ balancedTensorRelations R (Hom R H M M) (Module.Dual R M) M) :
    letI := dual R H M
    externalCoact (R := R) (B := H) (C := H) z ∈ LinearMap.range (TensorProduct.map
      (balancedTensorRelations R (Hom R H M M) (Module.Dual R M) M).subtype
      (LinearMap.id : H ⊗[R] H →ₗ[R] H ⊗[R] H)) := by
  let := dual R H M
  -- The coaction followed by the quotient map kills the generators of the relations.
  have hle : balancedTensorRelations R (Hom R H M M) (Module.Dual R M) M ≤
      LinearMap.ker ((BalancedTensorProduct.mkQ R (Hom R H M M)).rTensor (H ⊗[R] H) ∘ₗ
        externalCoact (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)) := by
    rw [balancedTensorRelations_def, Submodule.span_le]
    rintro _ ⟨f, φ, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply]
    exact rTensor_mkQ_externalCoact_op_smul_tmul f φ m
  have hz' := hle hz
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
    BalancedTensorProduct.mkQ_def] at hz'
  -- By right exactness of the tensor product, the kernel of the quotient map tensored with
  -- `H ⊗ H` is the image of the relations tensored with `H ⊗ H`. The additive group structure
  -- of `M* ⊗ M` is named: elaboration times out without it.
  let : AddCommGroup (Module.Dual R M ⊗[R] M) := TensorProduct.addCommGroup
  exact (rTensor_mkQ (H ⊗[R] H)
    (balancedTensorRelations R (Hom R H M M) (Module.Dual R M) M)).le hz'

variable (R H M) in
/-- The balancing relations of `M* ⊗ M`, for a finite projective comodule `M` over a Hopf algebra
`H`, as a subcomodule over `H ⊗ H` of the external tensor product of the dual comodule `M*` and
`M`. For a representation `M` of an affine group `G`, the span of the relations
`(φ ∘ f) ⊗ m - φ ⊗ f m`, for `G`-endomorphisms `f` of `M`, is stable under `G × G`, because `f`
and its transpose are equivariant.

Its underlying submodule is `TauCeti.balancedTensorRelations`, taken over the ring of comodule
endomorphisms of `M`, so that the quotient comodule has carrier `TauCeti.BalancedTensorProduct`. -/
def balancingSubcomodule :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    Subcomodule R (H ⊗[R] H) (Module.Dual R M ⊗[R] M) :=
  letI := dual R H M
  letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  Subcomodule.ofSubmodule (balancedTensorRelations R (Hom R H M M) (Module.Dual R M) M)
    fun z hz ↦ by
      rw [externalTensor_coact]
      exact externalCoact_mem_range_map_subtype_balancedTensorRelations hz

/-- The submodule underlying the subcomodule of balancing relations is the submodule of relations
of the tensor product of `M*` and `M` balanced over the ring of comodule endomorphisms of `M`. -/
@[simp]
theorem balancingSubcomodule_toSubmodule :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    (balancingSubcomodule R H M).toSubmodule =
      balancedTensorRelations R (Hom R H M M) (Module.Dual R M) M :=
  (rfl)

/-- A tensor lies in the subcomodule of balancing relations exactly when it is a combination of
the relations `φ ⊗ f m - (φ ∘ f) ⊗ m`, for comodule endomorphisms `f` of `M`. -/
@[simp]
theorem mem_balancingSubcomodule_iff {z : Module.Dual R M ⊗[R] M} :
    z ∈ balancingSubcomodule R H M ↔ z ∈ balancingSubmodule R H M := by
  let := dual R H M
  let := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  rw [← balancedTensorRelations_eq_balancingSubmodule, ← balancingSubcomodule_toSubmodule,
    Subcomodule.mem_toSubmodule]

variable (R H M) in
/-- The comodule structure over `H ⊗ H` on the tensor product `M* ⊗_E M` of `M*` and `M` balanced
over the ring `E` of comodule endomorphisms of `M`, for a finite projective comodule `M` over a
Hopf algebra `H`: the quotient of the external tensor product of the dual comodule `M*` and `M` by
the balancing relations. For a representation `M` of an affine group `G`, the group `G × G` acts
on `M* ⊗_E M`, the first factor on `M*` and the second on `M`.

Like `Comodule.dual` and `Comodule.externalTensor`, this is deliberately not a global instance. -/
@[instance_reducible]
def balancedDualTensor :
    Comodule R (H ⊗[R] H) (BalancedTensorProduct R (Hom R H M M) (Module.Dual R M) M) :=
  letI := dual R H M
  letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  -- The additive group structure of `M* ⊗ M` is named: elaboration times out without it.
  letI : AddCommGroup (Module.Dual R M ⊗[R] M) := TensorProduct.addCommGroup
  (balancingSubcomodule R H M).instComoduleQuotient

variable (R H M) in
/-- The quotient map `M* ⊗ M → M* ⊗_E M` onto the tensor product balanced over the ring `E` of
comodule endomorphisms of `M`, as a morphism of comodules over `H ⊗ H` from the external tensor
product of the dual comodule `M*` and `M`. -/
def balancedDualTensorMkQ :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := balancedDualTensor R H M
    Hom R (H ⊗[R] H) (Module.Dual R M ⊗[R] M)
      (BalancedTensorProduct R (Hom R H M M) (Module.Dual R M) M) :=
  letI := dual R H M
  letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  -- The additive group structure of `M* ⊗ M` is named: elaboration times out without it.
  letI : AddCommGroup (Module.Dual R M ⊗[R] M) := TensorProduct.addCommGroup
  (balancingSubcomodule R H M).mkQ

/-- The underlying linear map of `balancedDualTensorMkQ` is `BalancedTensorProduct.mkQ`. -/
@[simp]
theorem balancedDualTensorMkQ_toLinearMap :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := balancedDualTensor R H M
    (balancedDualTensorMkQ R H M).toLinearMap = BalancedTensorProduct.mkQ R (Hom R H M M) :=
  (BalancedTensorProduct.mkQ_def R (Hom R H M M)).symm

/-- Evaluating `balancedDualTensorMkQ` is `BalancedTensorProduct.mkQ`. -/
@[simp]
theorem balancedDualTensorMkQ_apply (z : Module.Dual R M ⊗[R] M) :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := balancedDualTensor R H M
    balancedDualTensorMkQ R H M z = BalancedTensorProduct.mkQ R (Hom R H M M) z :=
  LinearMap.congr_fun balancedDualTensorMkQ_toLinearMap z

/-- The coaction of `H ⊗ H` on the balanced tensor product `M* ⊗_E M` is induced by the external
coaction on `M* ⊗ M`. -/
@[simp]
theorem balancedDualTensor_coact_mkQ (z : Module.Dual R M ⊗[R] M) :
    letI := dual R H M
    (balancedDualTensor R H M).coact (BalancedTensorProduct.mkQ R (Hom R H M M) z) =
      (BalancedTensorProduct.mkQ R (Hom R H M M)).rTensor (H ⊗[R] H)
        (externalCoact (R := R) (B := H) (C := H) z) := by
  let := dual R H M
  let := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  let := balancedDualTensor R H M
  have h := (balancedDualTensorMkQ R H M).map_coact_apply z
  rw [balancedDualTensorMkQ_toLinearMap, balancedDualTensorMkQ_apply, externalTensor_coact] at h
  rw [LinearMap.rTensor_def, h]

/-- The coaction of `H ⊗ H` on a pure tensor `φ ⊗ m` of the balanced tensor product `M* ⊗_E M` is
`∑ (φ₀ ⊗ m₀) ⊗ (φ₁ ⊗ m₁)`, where `∑ φ₀ ⊗ φ₁` is the dual coaction of `φ` and `∑ m₀ ⊗ m₁` is the
coaction of `m`. -/
@[simp]
theorem balancedDualTensor_coact_tmul (φ : Module.Dual R M) (m : M) :
    (balancedDualTensor R H M).coact (BalancedTensorProduct.tmul R (Hom R H M M) φ m) =
      (BalancedTensorProduct.mkQ R (Hom R H M M)).rTensor (H ⊗[R] H)
        (TensorProduct.tensorTensorTensorComm R (Module.Dual R M) H M H
          (dualCoact (H := H) φ ⊗ₜ[R] coact (R := R) (C := H) m)) := by
  let := dual R H M
  rw [← BalancedTensorProduct.mkQ_tmul, balancedDualTensor_coact_mkQ, externalCoact_tmul,
    dual_coact]

variable (R H M) in
/-- The coefficient map `M* ⊗_E M → H`, `φ ⊗ m ↦ c(φ, m)`, on the tensor product balanced over
the ring `E` of comodule endomorphisms of `M`, as a morphism of comodules over `H ⊗ H` to the
two-sided regular comodule. For a representation `M` of an affine group `G`, the map
`φ ⊗ m ↦ (g ↦ φ(g m))` is equivariant for the action `((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G`,
the first factor acting on `M*` and the second on `M`. -/
def balancedMatrixCoefficientTensorHom :
    letI := balancedDualTensor R H M
    letI := biregular R H
    Hom R (H ⊗[R] H) (BalancedTensorProduct R (Hom R H M M) (Module.Dual R M) M) H :=
  letI := dual R H M
  letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  letI := biregular R H
  -- The additive group structure of `M* ⊗ M` is named: elaboration times out without it.
  letI : AddCommGroup (Module.Dual R M ⊗[R] M) := TensorProduct.addCommGroup
  (balancingSubcomodule R H M).liftQ (matrixCoefficientTensorHom R H M) (by
    rw [balancingSubcomodule_toSubmodule, balancedTensorRelations_eq_balancingSubmodule,
      matrixCoefficientTensorHom_toLinearMap]
    exact balancingSubmodule_le_ker_matrixCoefficientTensor R H M)

/-- Evaluating `balancedMatrixCoefficientTensorHom` is `balancedMatrixCoefficientTensor`. -/
@[simp]
theorem balancedMatrixCoefficientTensorHom_apply
    (x : BalancedTensorProduct R (Hom R H M M) (Module.Dual R M) M) :
    letI := balancedDualTensor R H M
    letI := biregular R H
    balancedMatrixCoefficientTensorHom R H M x = balancedMatrixCoefficientTensor R H M x := by
  let := dual R H M
  let := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  let := biregular R H
  -- The additive group structure of `M* ⊗ M` is named: elaboration times out without it.
  let : AddCommGroup (Module.Dual R M ⊗[R] M) := TensorProduct.addCommGroup
  obtain ⟨z, rfl⟩ := BalancedTensorProduct.mkQ_surjective R (Hom R H M M) x
  rw [balancedMatrixCoefficientTensor_mkQ, ← matrixCoefficientTensorHom_apply,
    BalancedTensorProduct.mkQ_def]
  exact (balancingSubcomodule R H M).liftQ_apply _ _ z

/-- The underlying linear map of `balancedMatrixCoefficientTensorHom` is
`balancedMatrixCoefficientTensor`. -/
@[simp]
theorem balancedMatrixCoefficientTensorHom_toLinearMap :
    letI := balancedDualTensor R H M
    letI := biregular R H
    (balancedMatrixCoefficientTensorHom R H M).toLinearMap =
      balancedMatrixCoefficientTensor R H M :=
  LinearMap.ext balancedMatrixCoefficientTensorHom_apply

/-- The coefficient map on `M* ⊗ M` is the quotient map to the balanced tensor product `M* ⊗_E M`
followed by the balanced coefficient map, as morphisms of comodules over `H ⊗ H`. -/
@[simp]
theorem balancedMatrixCoefficientTensorHom_comp_balancedDualTensorMkQ :
    letI := dual R H M
    letI := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
    letI := balancedDualTensor R H M
    letI := biregular R H
    (balancedMatrixCoefficientTensorHom R H M).comp (balancedDualTensorMkQ R H M) =
      matrixCoefficientTensorHom R H M := by
  let := dual R H M
  let := externalTensor (R := R) (B := H) (C := H) (M := Module.Dual R M) (N := M)
  let := balancedDualTensor R H M
  let := biregular R H
  refine Hom.ext fun z ↦ ?_
  rw [Hom.comp_apply, balancedDualTensorMkQ_apply, balancedMatrixCoefficientTensorHom_apply,
    balancedMatrixCoefficientTensor_mkQ, matrixCoefficientTensorHom_apply]

/-- **Two-sided equivariance of the balanced coefficient map.** The coefficient map
`M* ⊗_E M → H`, on the tensor product balanced over the ring `E` of comodule endomorphisms of
`M`, intertwines the coaction of `H ⊗ H` on `M* ⊗_E M` with the two-sided regular coaction. -/
theorem biregularCoact_balancedMatrixCoefficientTensor
    (x : BalancedTensorProduct R (Hom R H M M) (Module.Dual R M) M) :
    biregularCoact R H (balancedMatrixCoefficientTensor R H M x) =
      (balancedMatrixCoefficientTensor R H M).rTensor (H ⊗[R] H)
        ((balancedDualTensor R H M).coact x) := by
  let := balancedDualTensor R H M
  let := biregular R H
  have h := (balancedMatrixCoefficientTensorHom R H M).map_coact_apply x
  rw [biregular_coact, balancedMatrixCoefficientTensorHom_toLinearMap,
    balancedMatrixCoefficientTensorHom_apply] at h
  rw [LinearMap.rTensor_def, h]

end Single

section Family

variable {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, Comodule R H (M i)] [∀ i, Module.Finite R (M i)]
  [∀ i, Module.Projective R (M i)]

variable (R H) in
/-- The assembled coefficient map `⨁ᵢ Mᵢ* ⊗_{Eᵢ} Mᵢ → H` of a family of finite projective
comodules, on the direct sum of the tensor products balanced over the rings `Eᵢ` of comodule
endomorphisms of the `Mᵢ`, as a morphism of comodules over `H ⊗ H` to the two-sided regular
comodule. For representations `Mᵢ` of an affine group `G`, the map is equivariant for the action
`((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G`, the first factor acting on the `Mᵢ*` and the second on
the `Mᵢ`. -/
def directSumBalancedMatrixCoefficientTensorHom :
    letI : ∀ i, Comodule R (H ⊗[R] H)
        (BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :=
      fun i ↦ balancedDualTensor R H (M i)
    letI := directSum (R := R) (C := H ⊗[R] H) fun i ↦
      BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)
    letI := biregular R H
    Hom R (H ⊗[R] H)
      (⨁ i, BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) H :=
  letI : ∀ i, Comodule R (H ⊗[R] H)
      (BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :=
    fun i ↦ balancedDualTensor R H (M i)
  letI := biregular R H
  directSumDesc (fun i ↦ BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i))
    fun i ↦ balancedMatrixCoefficientTensorHom R H (M i)

/-- The underlying linear map of `directSumBalancedMatrixCoefficientTensorHom` is
`directSumBalancedMatrixCoefficientTensor`. -/
@[simp]
theorem directSumBalancedMatrixCoefficientTensorHom_toLinearMap :
    letI : ∀ i, Comodule R (H ⊗[R] H)
        (BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :=
      fun i ↦ balancedDualTensor R H (M i)
    letI := directSum (R := R) (C := H ⊗[R] H) fun i ↦
      BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)
    letI := biregular R H
    (directSumBalancedMatrixCoefficientTensorHom R H M).toLinearMap =
      directSumBalancedMatrixCoefficientTensor (C := H) M := by
  let : ∀ i, Comodule R (H ⊗[R] H)
      (BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :=
    fun i ↦ balancedDualTensor R H (M i)
  let := directSum (R := R) (C := H ⊗[R] H) fun i ↦
    BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)
  let := biregular R H
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, directSumBalancedMatrixCoefficientTensor_lof,
    Hom.coe_toLinearMap, directSumBalancedMatrixCoefficientTensorHom, directSumDesc_lof,
    balancedMatrixCoefficientTensorHom_apply]

/-- **Two-sided equivariance of the assembled balanced coefficient map.** The coefficient map
`⨁ᵢ Mᵢ* ⊗_{Eᵢ} Mᵢ → H`, on the direct sum of the tensor products balanced over the rings `Eᵢ` of
comodule endomorphisms of the `Mᵢ`, intertwines the direct sum of the coactions of `H ⊗ H` on the
`Mᵢ* ⊗_{Eᵢ} Mᵢ` with the two-sided regular coaction. -/
theorem biregularCoact_directSumBalancedMatrixCoefficientTensor
    (x : ⨁ i, BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :
    letI : ∀ i, Comodule R (H ⊗[R] H)
        (BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :=
      fun i ↦ balancedDualTensor R H (M i)
    biregularCoact R H (directSumBalancedMatrixCoefficientTensor (C := H) M x) =
      (directSumBalancedMatrixCoefficientTensor (C := H) M).rTensor (H ⊗[R] H)
        (directSumCoact (R := R) (C := H ⊗[R] H)
          (fun i ↦ BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i))
          x) := by
  let : ∀ i, Comodule R (H ⊗[R] H)
      (BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)) :=
    fun i ↦ balancedDualTensor R H (M i)
  let := directSum (R := R) (C := H ⊗[R] H) fun i ↦
    BalancedTensorProduct R (Hom R H (M i) (M i)) (Module.Dual R (M i)) (M i)
  let := biregular R H
  have h := (directSumBalancedMatrixCoefficientTensorHom R H M).map_coact_apply x
  rw [directSum_coact, biregular_coact, directSumBalancedMatrixCoefficientTensorHom_toLinearMap,
    ← Hom.coe_toLinearMap, directSumBalancedMatrixCoefficientTensorHom_toLinearMap] at h
  exact h.symm

end Family

end CommRing

end

end TauCeti.Comodule
