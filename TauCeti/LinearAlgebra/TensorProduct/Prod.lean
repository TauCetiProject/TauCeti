/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.Algebra.Prod

/-!
# Tensor products with binary products

Mathlib's `TensorProduct.prodRight` distributes a tensor product over a binary product. When the
second factor of the product is the base ring `R` itself, composing with the right unitor
`TensorProduct.AlgebraTensorModule.rid` gives the identification
`M₁ ⊗[R] (M₂ × R) ≃ (M₁ ⊗[R] M₂) × M₁`, `m₁ ⊗ (m₂, r) ↦ (m₁ ⊗ m₂, r • m₁)`. It is linear over
any `R`-algebra `S` acting on `M₁`. For `M₁ = S` this describes the scalar extension of `M₂ × R`
to `S`: adjoining one direction to `M₂` and then extending scalars adjoins one direction to the
scalar extension of `M₂`. Applying the right unitor to both factors identifies
`M₁ ⊗[R] (R × R)` with `M₁ × M₁`, `m₁ ⊗ (a, b) ↦ (a • m₁, b • m₁)`.

When the structure maps of two `R`-algebras `A` and `B` make `R → A × B` surjective, an
`A`-module and a `B`-module have trivial tensor product over `R`, and base change to `A` of the
product `P × Q` of an `A`-module and a `B`-module recovers `P` (and similarly for `B`). When
`R → A × B` is moreover bijective, so that `R` is the product ring `A × B`, every `R`-module is
the product of its base changes to `A` and to `B`.

## Main declarations

* `TensorProduct.prodRightRid`: the identification `M₁ ⊗[R] (M₂ × R) ≃ (M₁ ⊗[R] M₂) × M₁`.
* `TensorProduct.prodRightRid_tmul` and `TensorProduct.prodRightRid_symm_apply`: its values on
  pure tensors and its inverse.
* `TensorProduct.prodScalarRight`: the identification `M₁ ⊗[R] (R × R) ≃ M₁ × M₁`, with
  `TensorProduct.prodScalarRight_tmul` and `TensorProduct.prodScalarRight_symm_apply`.
* `TensorProduct.subsingleton_of_surjective_prod`: if `R → A × B` is surjective, then
  `P ⊗[R] Q` is trivial for an `A`-module `P` and a `B`-module `Q`.
* `TensorProduct.prodRightEquivFstOfSurjective` and
  `TensorProduct.prodRightEquivSndOfSurjective`: if `R → A × B` is surjective, then
  `A ⊗[R] (P × Q) ≃ P` and `B ⊗[R] (P × Q) ≃ Q`.
* `TensorProduct.equivProdOfBijective`: if `R → A × B` is bijective, then
  `M ≃ (A ⊗[R] M) × (B ⊗[R] M)` for every `R`-module `M`.
* `LinearEquiv.prodCongrOfBaseChange`: a product of equivalences of scalar extensions,
  transported to the scalar extensions of the coefficient products.
* `TensorProduct.prodRight_rTensor`: `TensorProduct.prodRight` commutes with `f.rTensor` for a
  linear map `f` of the left factor.
* `TensorProduct.lTensor_coprod_prodRight_symm`: `(f.coprod g).lTensor N` adds `f.lTensor N` and
  `g.lTensor N`, under `TensorProduct.prodRight`.
* `TensorProduct.prod_lTensor_injective_iff`: `f.lTensor N` and `g.lTensor N` are jointly injective
  exactly when `(f.prod g).lTensor N` is injective.
* `TensorProduct.rTensor_inl_fst_add_inr_snd`: an element of `(M₂ × M₃) ⊗[R] M₁` is the sum of its
  two components.
* `Submodule.baseChange_prodEquivOfIsCompl_comp_prodRight_symm`: for complementary submodules
  `P` and `Q` of `M`, the scalar extension of `P × Q ≃ M` is the sum of the scalar extensions of
  the inclusions of `P` and `Q`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable (R S M₁ M₂ : Type*)
variable [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M₁] [AddCommMonoid M₂]
variable [Module R M₁] [Module S M₁] [IsScalarTower R S M₁] [Module R M₂]

/-- The `S`-linear equivalence `M₁ ⊗[R] (M₂ × R) ≃ (M₁ ⊗[R] M₂) × M₁`,
`m₁ ⊗ (m₂, r) ↦ (m₁ ⊗ m₂, r • m₁)`, obtained from `TensorProduct.prodRight` and the right
unitor. -/
noncomputable def prodRightRid : M₁ ⊗[R] (M₂ × R) ≃ₗ[S] (M₁ ⊗[R] M₂) × M₁ :=
  prodRight R S M₁ M₂ R ≪≫ₗ (LinearEquiv.refl S _).prodCongr (AlgebraTensorModule.rid R S M₁)

variable {R S M₁ M₂}

/-- `TensorProduct.prodRightRid` sends `m₁ ⊗ (m₂, r)` to `(m₁ ⊗ m₂, r • m₁)`. -/
@[simp]
theorem prodRightRid_tmul (m₁ : M₁) (m : M₂ × R) :
    prodRightRid R S M₁ M₂ (m₁ ⊗ₜ m) = (m₁ ⊗ₜ m.1, m.2 • m₁) := by
  simp [prodRightRid]

/-- The inverse of `TensorProduct.prodRightRid` sends `(x, m₁)` to the image of `x` under the
inclusion `M₂ → M₂ × R`, plus `m₁ ⊗ (0, 1)`. -/
@[simp]
theorem prodRightRid_symm_apply (x : M₁ ⊗[R] M₂) (m₁ : M₁) :
    (prodRightRid R S M₁ M₂).symm (x, m₁) =
      (LinearMap.inl R M₂ R).lTensor M₁ x + m₁ ⊗ₜ (0, 1) := by
  simp [prodRightRid, prodRight]

variable (R S M₁) in
/-- The `S`-linear equivalence `M₁ ⊗[R] (R × R) ≃ M₁ × M₁`, `m₁ ⊗ (a, b) ↦ (a • m₁, b • m₁)`,
obtained from `TensorProduct.prodRight` and the right unitor on both factors. -/
noncomputable def prodScalarRight : M₁ ⊗[R] (R × R) ≃ₗ[S] M₁ × M₁ :=
  prodRight R S M₁ R R ≪≫ₗ
    (AlgebraTensorModule.rid R S M₁).prodCongr (AlgebraTensorModule.rid R S M₁)

/-- `TensorProduct.prodScalarRight` sends `m₁ ⊗ (a, b)` to `(a • m₁, b • m₁)`. -/
@[simp]
theorem prodScalarRight_tmul (m₁ : M₁) (r : R × R) :
    prodScalarRight R S M₁ (m₁ ⊗ₜ r) = (r.1 • m₁, r.2 • m₁) := by
  simp [prodScalarRight]

/-- The inverse of `TensorProduct.prodScalarRight` sends `(m, m')` to `m ⊗ (1, 0) + m' ⊗ (0, 1)`. -/
@[simp]
theorem prodScalarRight_symm_apply (m : M₁ × M₁) :
    (prodScalarRight R S M₁).symm m = m.1 ⊗ₜ (1, 0) + m.2 ⊗ₜ (0, 1) := by
  simp [prodScalarRight, prodRight]

/-! ### Tensor products over a product of rings

If the structure maps of two `R`-algebras `A` and `B` make `R → A × B` surjective, then an
`A`-module and a `B`-module have trivial tensor product over `R`. -/

/-- If `R → A × B` is surjective, an `A`-module and a `B`-module have trivial tensor product
over `R`. -/
theorem subsingleton_of_surjective_prod {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B]
    (h : Function.Surjective ((algebraMap R A).prod (algebraMap R B))) {P Q : Type*}
    [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [AddCommMonoid Q]
    [Module R Q] [Module B Q] [IsScalarTower R B Q] :
    Subsingleton (P ⊗[R] Q) := by
  obtain ⟨e, he⟩ := h (1, 0)
  have hA : algebraMap R A e = 1 := congr_arg Prod.fst he
  have hB : algebraMap R B e = 0 := congr_arg Prod.snd he
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
    rw [← one_smul A p, ← hA, algebraMap_smul, smul_tmul, ← algebraMap_smul B, hB, zero_smul,
      tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

section Surjective

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] (h : Function.Surjective ((algebraMap R A).prod (algebraMap R B)))

include h

variable (P Q : Type*) [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
  [AddCommMonoid Q] [Module R Q] [Module B Q] [IsScalarTower R B Q]

/-- If `R → A × B` is surjective, the base change to `A` of the product of an `A`-module `P` and
a `B`-module `Q` is `P`. -/
noncomputable def prodRightEquivFstOfSurjective : A ⊗[R] (P × Q) ≃ₗ[A] P :=
  haveI := subsingleton_of_surjective_prod h (P := A) (Q := Q)
  letI : Unique (A ⊗[R] Q) := uniqueOfSubsingleton 0
  haveI : CompatibleSMul R A A P :=
    .of_algebraMap_surjective _ _ (Algebra.algebraMap_surjective_fst_of_surjective_prod h)
  prodRight R A A P Q ≪≫ₗ LinearEquiv.prodUnique ≪≫ₗ lidOfCompatibleSMul R A P

@[simp]
theorem prodRightEquivFstOfSurjective_tmul (a : A) (x : P × Q) :
    prodRightEquivFstOfSurjective h P Q (a ⊗ₜ x) = a • x.1 := by
  simp [prodRightEquivFstOfSurjective, lidOfCompatibleSMul_tmul]

@[simp]
theorem prodRightEquivFstOfSurjective_symm_apply (p : P) :
    (prodRightEquivFstOfSurjective h P Q).symm p = 1 ⊗ₜ (p, 0) := by
  rw [LinearEquiv.symm_apply_eq, prodRightEquivFstOfSurjective_tmul, one_smul]

/-- If `R → A × B` is surjective, the base change to `B` of the product of an `A`-module `P` and
a `B`-module `Q` is `Q`. -/
noncomputable def prodRightEquivSndOfSurjective : B ⊗[R] (P × Q) ≃ₗ[B] Q :=
  haveI := subsingleton_of_surjective_prod h (P := P) (Q := B)
  haveI : Subsingleton (B ⊗[R] P) := (TensorProduct.comm R B P).toEquiv.subsingleton
  letI : Unique (B ⊗[R] P) := uniqueOfSubsingleton 0
  haveI : CompatibleSMul R B B Q :=
    .of_algebraMap_surjective _ _ (Algebra.algebraMap_surjective_snd_of_surjective_prod h)
  prodRight R B B P Q ≪≫ₗ LinearEquiv.uniqueProd ≪≫ₗ lidOfCompatibleSMul R B Q

@[simp]
theorem prodRightEquivSndOfSurjective_tmul (b : B) (x : P × Q) :
    prodRightEquivSndOfSurjective h P Q (b ⊗ₜ x) = b • x.2 := by
  simp [prodRightEquivSndOfSurjective, lidOfCompatibleSMul_tmul]

@[simp]
theorem prodRightEquivSndOfSurjective_symm_apply (q : Q) :
    (prodRightEquivSndOfSurjective h P Q).symm q = 1 ⊗ₜ (0, q) := by
  rw [LinearEquiv.symm_apply_eq, prodRightEquivSndOfSurjective_tmul, one_smul]

end Surjective

section Bijective

/-! ### Modules over a product of rings

If the structure maps of two `R`-algebras `A` and `B` make `R → A × B` bijective, then every
`R`-module is the product of its base changes to `A` and to `B`. -/

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] (h : Function.Bijective ((algebraMap R A).prod (algebraMap R B)))

variable (M : Type*) [AddCommMonoid M] [Module R M]

/-- If `R → A × B` is bijective, every `R`-module `M` is the product of its base changes to `A`
and to `B`, by `m ↦ (1 ⊗ m, 1 ⊗ m)`. -/
noncomputable def equivProdOfBijective : M ≃ₗ[R] (A ⊗[R] M) × (B ⊗[R] M) :=
  (TensorProduct.lid R M).symm ≪≫ₗ (Algebra.linearEquivProdOfBijective h).rTensor M
    ≪≫ₗ prodLeft R R A B M

@[simp]
theorem equivProdOfBijective_apply (m : M) :
    equivProdOfBijective h M m = (1 ⊗ₜ m, 1 ⊗ₜ m) := by
  simp [equivProdOfBijective]

end Bijective

section RTensor

variable {R S S' M₁ M₁' M₂ M₃ : Type*} [CommSemiring R] [Semiring S] [Semiring S']
  [Algebra R S] [Algebra R S'] [AddCommMonoid M₁] [AddCommMonoid M₁'] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁] [Module R M₁']
  [Module S' M₁'] [IsScalarTower R S' M₁'] [Module R M₂] [Module R M₃]

/-- **Naturality of `TensorProduct.prodRight` in the left factor.** Distributing
`M₁ ⊗[R] (M₂ × M₃)` over the product commutes with `f.rTensor` for an `R`-linear map
`f : M₁ → M₁'`. -/
theorem prodRight_rTensor (f : M₁ →ₗ[R] M₁') (x : M₁ ⊗[R] (M₂ × M₃)) :
    prodRight R S' M₁' M₂ M₃ (f.rTensor (M₂ × M₃) x) =
      Prod.map (f.rTensor M₂) (f.rTensor M₃) (prodRight R S M₁ M₂ M₃ x) := by
  induction x with
  | tmul a m => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext <;> simp

/-- An element of `(M₂ × M₃) ⊗[R] M₁` is the sum of the images of its two components. -/
theorem rTensor_inl_fst_add_inr_snd (x : (M₂ × M₃) ⊗[R] M₁) :
    (LinearMap.inl R M₂ M₃).rTensor M₁ ((LinearMap.fst R M₂ M₃).rTensor M₁ x) +
      (LinearMap.inr R M₂ M₃).rTensor M₁ ((LinearMap.snd R M₂ M₃).rTensor M₁ x) = x := by
  induction x with
  | tmul m n => simp [← add_tmul]
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]

end RTensor

section LTensor

variable {R N M₁ M₂ M₃ : Type*} [CommSemiring R] [AddCommMonoid N] [AddCommMonoid M₁]
  [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R N] [Module R M₁] [Module R M₂] [Module R M₃]

/-- Tensoring a map into a product and then distributing over the product tensors each of its
two components. -/
@[simp]
theorem prodRight_lTensor_prod (S : Type*) [Semiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (f : M₁ →ₗ[R] M₂) (g : M₁ →ₗ[R] M₃) (x : N ⊗[R] M₁) :
    prodRight R S N M₂ M₃ ((f.prod g).lTensor N x) = (f.lTensor N x, g.lTensor N x) := by
  induction x with
  | tmul n m => simp
  | add x y hx hy => simp [hx, hy]

/-- Tensoring a map out of a product, on a pair of tensors, adds the tensors of its two
components. -/
@[simp]
theorem lTensor_coprod_prodRight_symm (S : Type*) [Semiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (f : M₂ →ₗ[R] M₁) (g : M₃ →ₗ[R] M₁) (y : N ⊗[R] M₂) (z : N ⊗[R] M₃) :
    (f.coprod g).lTensor N ((prodRight R S N M₂ M₃).symm (y, z)) =
      f.lTensor N y + g.lTensor N z := by
  obtain ⟨t, ht⟩ := (prodRight R S N M₂ M₃).surjective (y, z)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ht
  rw [Prod.mk.eta, LinearEquiv.symm_apply_apply]
  clear ht
  induction t with
  | tmul n m => simp [tmul_add]
  | add t t' h h' => simp [h, h', add_add_add_comm]

/-- `f.lTensor N` and `g.lTensor N` are jointly injective if and only if `(f.prod g).lTensor N` is
injective. The version for finite families is `TensorProduct.pi_lTensor_injective_iff`. -/
theorem prod_lTensor_injective_iff (f : M₁ →ₗ[R] M₂) (g : M₁ →ₗ[R] M₃) :
    Function.Injective ((f.lTensor N).prod (g.lTensor N)) ↔
      Function.Injective ((f.prod g).lTensor N) := by
  rw [← (prodRight R R N M₂ M₃).injective.of_comp_iff]
  exact iff_of_eq (congrArg _ (funext fun x ↦ (prodRight_lTensor_prod R f g x).symm))

end LTensor

end TensorProduct

namespace LinearEquiv

variable {R S M N M' N' : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- The product of two equivalences of scalar-extended modules, regarded as an equivalence
between the scalar extensions of the coefficient products. -/
def prodCongrOfBaseChange (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (f : S ⊗[R] M' ≃ₗ[S] S ⊗[R] N') : S ⊗[R] (M × M') ≃ₗ[S] S ⊗[R] (N × N') :=
  ((TensorProduct.prodRight R S S M M').trans (e.prodCongr f)).trans
    (TensorProduct.prodRight R S S N N').symm

/-- Under tensor-product distributivity, the product comparison acts componentwise. -/
theorem prodCongrOfBaseChange_apply (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (f : S ⊗[R] M' ≃ₗ[S] S ⊗[R] N') (x : S ⊗[R] (M × M')) :
    e.prodCongrOfBaseChange f x =
      (TensorProduct.prodRight R S S N N').symm
        (Prod.map e f (TensorProduct.prodRight R S S M M' x)) := by
  simp [prodCongrOfBaseChange, LinearEquiv.prodCongr_apply, Prod.map]

/-- Distributing the target of the transported product comparison evaluates it componentwise. -/
@[simp]
theorem prodRight_prodCongrOfBaseChange_apply (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (f : S ⊗[R] M' ≃ₗ[S] S ⊗[R] N') (x : S ⊗[R] (M × M')) :
    TensorProduct.prodRight R S S N N' (e.prodCongrOfBaseChange f x) =
      Prod.map e f (TensorProduct.prodRight R S S M M' x) := by
  rw [prodCongrOfBaseChange_apply, LinearEquiv.apply_symm_apply]

/-- Scalar extension commutes with the product of linear equivalences under tensor
distributivity. -/
theorem baseChange_prodCongr (e : M ≃ₗ[R] N) (f : M' ≃ₗ[R] N') :
    (e.prodCongr f).baseChange R S _ _ =
      (e.baseChange R S _ _).prodCongrOfBaseChange (f.baseChange R S _ _) := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    apply (TensorProduct.prodRight R S S N N').injective
    simp [prodCongr_apply, Prod.map]
  | add x y hx hy => simp [hx, hy]

end LinearEquiv

namespace Submodule

variable {R S M : Type*} [CommRing R] [Ring S] [Algebra R S] [AddCommGroup M] [Module R M]

/-- For complementary submodules `P` and `Q` of `M`, the scalar extension of the splitting
`P × Q ≃ M`, precomposed with `S ⊗ P × S ⊗ Q ≃ S ⊗ (P × Q)`, is the sum of the scalar extensions
of the inclusions of `P` and `Q`. -/
theorem baseChange_prodEquivOfIsCompl_comp_prodRight_symm {P Q : Submodule R M}
    (h : IsCompl P Q) :
    ((prodEquivOfIsCompl P Q h).baseChange R S _ _).toLinearMap ∘ₗ
        (TensorProduct.prodRight R S S P Q).symm.toLinearMap =
      (P.subtype.baseChange S).coprod (Q.subtype.baseChange S) := by
  refine LinearMap.prod_ext (TensorProduct.AlgebraTensorModule.ext fun r x => ?_)
    (TensorProduct.AlgebraTensorModule.ext fun r x => ?_)
  · simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply,
      LinearEquiv.coe_toLinearMap, map_zero, add_zero]
    rw [show (TensorProduct.prodRight R S S P Q).symm (r ⊗ₜ x, 0) = r ⊗ₜ (x, 0) by
      rw [LinearEquiv.symm_apply_eq, TensorProduct.prodRight_tmul, TensorProduct.tmul_zero]]
    simp
  · simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply,
      LinearEquiv.coe_toLinearMap, map_zero, zero_add]
    rw [show (TensorProduct.prodRight R S S P Q).symm (0, r ⊗ₜ x) = r ⊗ₜ (0, x) by
      rw [LinearEquiv.symm_apply_eq, TensorProduct.prodRight_tmul, TensorProduct.tmul_zero]]
    simp

end Submodule
