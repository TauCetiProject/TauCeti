/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Linear maps with the precomposition scalar action

`TauCeti.Algebra.PrecompModuleLinearMap R B M E` is `Hom_R(M, E)` for a `B`-module `M`, carrying
the pointwise `B`-action `(b • φ) m = φ (b • m)` by precomposition on `M` while keeping `M →ₗ[R] E`
with its usual codomain action untouched (including when `M = B`). It uses Mathlib's `DomMulAct`
action, restricted along `S → B → Bᵈᵐᵃ`. Evaluation and conversion to ordinary linear maps are
`R`-linear.
-/

public section

namespace TauCeti.Algebra

/-- `R`-linear maps from an `(R, B)`-bimodule `M` to `E`, with `B` (and compatible `S`) acting by
precomposition `(b • ψ) m = ψ (b • m)`. -/
structure PrecompModuleLinearMap (R B M E : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid E] [Module R E] where
  /-- The underlying linear map. -/
  linearMap : M →ₗ[R] E

namespace PrecompModuleLinearMap

variable {R B M E : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid E] [Module R E]

/-- The equivalence forgetting the precomposition scalar action. -/
def equivFun : PrecompModuleLinearMap R B M E ≃ (M →ₗ[R] E) where
  toFun := PrecompModuleLinearMap.linearMap
  invFun := PrecompModuleLinearMap.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommMonoid (PrecompModuleLinearMap R B M E) :=
  equivFun.addCommMonoid

instance {E : Type*} [AddCommGroup E] [Module R E] :
    AddCommGroup (PrecompModuleLinearMap R B M E) :=
  equivFun.addCommGroup

instance : CoeFun (PrecompModuleLinearMap R B M E) (fun _ ↦ M → E) :=
  ⟨fun φ ↦ φ.linearMap⟩

@[ext]
lemma ext {φ ψ : PrecompModuleLinearMap R B M E} (h : ∀ m, φ m = ψ m) : φ = ψ :=
  equivFun.injective (LinearMap.ext h)

@[simp] lemma equivFun_apply (φ : PrecompModuleLinearMap R B M E) :
    equivFun φ = φ.linearMap := (rfl)
@[simp] lemma linearMap_equivFun_symm (φ : M →ₗ[R] E) :
    ((equivFun (B := B)).symm φ).linearMap = φ := (rfl)

lemma equivFun_apply_apply (φ : PrecompModuleLinearMap R B M E) (m : M) :
    equivFun φ m = φ m := (rfl)
lemma equivFun_symm_apply (φ : M →ₗ[R] E) (m : M) :
    (equivFun (B := B)).symm φ m = φ m := (rfl)

@[simp] lemma zero_apply (m : M) : (0 : PrecompModuleLinearMap R B M E) m = 0 := (rfl)
@[simp] lemma add_apply (φ ψ : PrecompModuleLinearMap R B M E) (m : M) :
    (φ + ψ) m = φ m + ψ m := (rfl)
@[simp] lemma neg_apply {E : Type*} [AddCommGroup E] [Module R E]
    (φ : PrecompModuleLinearMap R B M E) (m : M) : (-φ) m = -φ m := (rfl)
@[simp] lemma sub_apply {E : Type*} [AddCommGroup E] [Module R E]
    (φ ψ : PrecompModuleLinearMap R B M E) (m : M) : (φ - ψ) m = φ m - ψ m := (rfl)

instance {S : Type*} [CommSemiring B] [Module B M] [SMulCommClass R B M]
    [CommSemiring S] [Algebra S B] : Module S (PrecompModuleLinearMap R B M E) := by
  let f : S →+* Bᵈᵐᵃ := (RingEquiv.toOpposite B).toRingHom.comp (algebraMap S B)
  letI : Module S (M →ₗ[R] E) := Module.compHom (M →ₗ[R] E) f
  exact AddEquiv.module S { equivFun with map_add' := fun _ _ ↦ by rfl }

@[simp] lemma algebra_smul_apply {S : Type*} [CommSemiring B] [Module B M] [SMulCommClass R B M]
    [CommSemiring S] [Algebra S B] (s : S) (φ : PrecompModuleLinearMap R B M E) (m : M) :
    (s • φ) m = φ (algebraMap S B s • m) := by rfl

lemma smul_apply [CommSemiring B] [Module B M] [SMulCommClass R B M]
    (b : B) (φ : PrecompModuleLinearMap R B M E) (m : M) :
    (b • φ) m = φ (b • m) := by rfl

instance {S T : Type*} [CommSemiring B] [Module B M] [SMulCommClass R B M]
    [CommSemiring S] [CommSemiring T] [Algebra S B] [Algebra T B]
    [SMul S T] [IsScalarTower S T B] :
    IsScalarTower S T (PrecompModuleLinearMap R B M E) where
  smul_assoc s t φ := ext fun m ↦ by
    have h : algebraMap T B (s • t) = algebraMap T B t * algebraMap S B s := by
      simpa [Algebra.smul_def, mul_comm] using smul_assoc s t (1 : B)
    rw [algebra_smul_apply, algebra_smul_apply, algebra_smul_apply, h, mul_smul]

/-- Regard an ordinary `R`-linear map `M →ₗ[R] E` as an element of `PrecompModuleLinearMap`,
and forget the precomposition scalar action, as an `R`-linear equivalence. -/
def equivLinearMap (R B M E : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E] :
    PrecompModuleLinearMap R B M E ≃ₗ[R] (M →ₗ[R] E) where
  toFun := PrecompModuleLinearMap.linearMap
  invFun := PrecompModuleLinearMap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r φ := LinearMap.ext fun m ↦
    (algebra_smul_apply r φ m).trans <| by
      rw [algebraMap_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp] lemma equivLinearMap_apply {R B M E : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E]
    (φ : PrecompModuleLinearMap R B M E) (m : M) :
    equivLinearMap R B M E φ m = φ m := (rfl)

@[simp] lemma equivLinearMap_symm_apply {R B M E : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E]
    (φ : M →ₗ[R] E) (m : M) :
    (equivLinearMap R B M E).symm φ m = φ m := (rfl)

/-- Forget the precomposition scalar action as an `R`-linear map. -/
def toLinearMap {R B M E : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E] :
    PrecompModuleLinearMap R B M E →ₗ[R] (M →ₗ[R] E) :=
  (equivLinearMap R B M E).toLinearMap

@[simp] lemma toLinearMap_apply {R B M E : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E]
    (φ : PrecompModuleLinearMap R B M E) (m : M) :
    toLinearMap φ m = φ m := (rfl)

/-- Evaluation is linear over the original scalar ring. -/
def eval {R B M E : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E] (m : M) :
    PrecompModuleLinearMap R B M E →ₗ[R] E where
  toFun φ := φ m
  map_add' φ ψ := add_apply φ ψ m
  map_smul' r φ := by
    rw [algebra_smul_apply, algebraMap_smul]
    exact φ.linearMap.map_smul r m

@[simp] lemma eval_apply {R B M E : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E] (m : M) (φ : PrecompModuleLinearMap R B M E) :
    eval m φ = φ m := (rfl)

/-- Regard an ordinary linear map as a precomposition module element. -/
def ofLinearMap (φ : M →ₗ[R] E) : PrecompModuleLinearMap R B M E := ⟨φ⟩

@[simp] lemma ofLinearMap_apply (φ : M →ₗ[R] E) (m : M) :
    (ofLinearMap (B := B) φ) m = φ m := (rfl)

/-- Converting to and from ordinary linear maps cancels. -/
@[simp]
lemma toLinearMap_ofLinearMap {R B M E : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E] (φ : M →ₗ[R] E) :
    toLinearMap (ofLinearMap (B := B) φ) = φ := (rfl)

/-- Converting from and to ordinary linear maps cancels. -/
@[simp]
lemma ofLinearMap_toLinearMap {R B M E : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid E] [Module R E] (φ : PrecompModuleLinearMap R B M E) :
    ofLinearMap (toLinearMap φ) = φ := (rfl)

end PrecompModuleLinearMap
end TauCeti.Algebra
