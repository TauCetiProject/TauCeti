/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Antipode
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Tensor products with cofree and injective comodules

Let `C` be a commutative Hopf algebra over a commutative ring `R`, for example the coordinate ring
of an affine group scheme `G`. Let `M` be a `C`-comodule and let `W` be an `R`-module. The diagonal
comodule `M ⊗ (W ⊗ C)` is isomorphic to the cofree comodule `(M ⊗ W) ⊗ C`, in which the coaction
does not use the coaction of `M`. For `W = R` this says that the tensor product of a representation
with the regular representation depends only on the underlying module.

Over a field every injective comodule is a direct summand of a cofree comodule. It follows that
`M ⊗ V` is injective if `V` is injective, and that `M ⊗ V` has no cohomology in positive degree.

## Main definitions

* `TauCeti.Comodule.tensorCofreeHom`: the morphism `M ⊗ (W ⊗ C) → (M ⊗ W) ⊗ C`.
* `TauCeti.Comodule.tensorCofreeEquiv`: the same map as a linear equivalence.
* `TauCeti.ComoduleCat.tensorCofreeIso`: the isomorphism of comodules.

## Main results

* `TauCeti.Comodule.tensorCofreeHom_bijective`: the morphism is bijective.
* `TauCeti.ComoduleCat.injective_tensor`: the tensor product with an injective comodule is
  injective.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_tensor_of_injective`: it has no cohomology in
  positive degree.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.7 and I.3.10.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w y

namespace TauCeti

attribute [local instance] Comodule.cofree

namespace Comodule

noncomputable section

section Bialgebra

variable {R : Type u} [CommSemiring R] (C : Type v) [Semiring C] [Bialgebra R C]
variable (M : Type w) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable (W : Type y) [AddCommMonoid W] [Module R W]

/-- The morphism `M ⊗ (W ⊗ C) → (M ⊗ W) ⊗ C`, `m ⊗ (w ⊗ c) ↦ ∑ (m₀ ⊗ w) ⊗ m₁ c`, from the diagonal
comodule to the cofree comodule on `M ⊗ W`. -/
def tensorCofreeHom :
    letI : Comodule R C (M ⊗[R] (W ⊗[R] C)) := tensor R C M (W ⊗[R] C)
    Hom R C (M ⊗[R] (W ⊗[R] C)) ((M ⊗[R] W) ⊗[R] C) :=
  letI : Comodule R C (M ⊗[R] (W ⊗[R] C)) := tensor R C M (W ⊗[R] C)
  Hom.cofreeLift (C := C) ((cofreeCounit R C W).lTensor M)

variable {C M W}

/-- The morphism `tensorCofreeHom` on pure tensors. -/
@[simp]
theorem tensorCofreeHom_tmul (m : M) (t : W ⊗[R] C) :
    tensorCofreeHom C M W (m ⊗ₜ[R] t) =
      tensorCombine (coact (R := R) (C := C) m ⊗ₜ[R] t) := by
  let : Comodule R C (M ⊗[R] (W ⊗[R] C)) := tensor R C M (W ⊗[R] C)
  have h := LinearMap.congr_fun (tensorCombine_natural (C := C) (LinearMap.id : M →ₗ[R] M)
    (cofreeCounit R C W)) (coact (R := R) (C := C) m ⊗ₜ[R]
      coact (R := R) (C := C) (M := W ⊗[R] C) t)
  have ht := LinearMap.congr_fun
    (rTensor_cofreeCounit_comp_cofreeCoact (R := R) (C := C) (M := W)) t
  rw [tensorCofreeHom, Hom.cofreeLift_apply, tensor_coact, tensorCoact_tmul]
  refine h.trans ?_
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_id, LinearMap.id_apply]
  exact congrArg (fun y ↦ tensorCombine (coact (R := R) (C := C) m ⊗ₜ[R] y)) ht

end Bialgebra

section Hopf

variable {R : Type u} [CommSemiring R] (C : Type v) [CommSemiring C] [HopfAlgebra R C]
variable (M : Type w) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable (W : Type y) [AddCommMonoid W] [Module R W]

/-- The linear equivalence underlying `tensorCofreeHom`, built from `mulCoactEquiv`. -/
def tensorCofreeEquiv : M ⊗[R] (W ⊗[R] C) ≃ₗ[R] (M ⊗[R] W) ⊗[R] C :=
  (TensorProduct.comm R W C).lTensor M ≪≫ₗ (TensorProduct.assoc R M C W).symm ≪≫ₗ
    ((TensorProduct.comm R M C) ≪≫ₗ mulCoactEquiv R C M).rTensor W ≪≫ₗ
      TensorProduct.rightComm R M C W

/-- The equivalence `tensorCofreeEquiv` is the morphism of comodules `tensorCofreeHom`. -/
@[simp]
theorem tensorCofreeEquiv_apply (x : M ⊗[R] (W ⊗[R] C)) :
    tensorCofreeEquiv C M W x = tensorCofreeHom C M W x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m t =>
    induction t with
    | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, hs, ht]
    | tmul w c =>
      rw [tensorCofreeHom_tmul]
      simp only [tensorCofreeEquiv, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearEquiv.rTensor_tmul,
        mulCoactEquiv_apply, mulCoact_tmul]
      induction coact (R := R) (C := C) m with
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
      | tmul m c' => simp [mul_comm c c']

/-- The comparison `tensorCofreeHom` is bijective. -/
theorem tensorCofreeHom_bijective :
    Function.Bijective (tensorCofreeHom (R := R) C M W) := by
  have h : ⇑(tensorCofreeHom (R := R) C M W) = tensorCofreeEquiv C M W :=
    funext fun x ↦ (tensorCofreeEquiv_apply (R := R) (C := C) (M := M) (W := W) x).symm
  rw [h]
  exact (tensorCofreeEquiv (R := R) C M W).bijective

end Hopf

end

end Comodule

namespace ComoduleCat

noncomputable section

variable {R : Type u} [CommRing R] {C : Type v} [CommRing C] [HopfAlgebra R C]

/-- **The tensor product with a cofree comodule is cofree.** -/
def tensorCofreeIso (M : ComoduleCat.{u, v, max v w} R C) (W : ModuleCat.{max v w} R) :
    (letI := Comodule.tensor R C M (W ⊗[R] C)
     of R C (M ⊗[R] (W ⊗[R] C))) ≅ cofree R C (ModuleCat.of R (M ⊗[R] W)) := by
  letI := Comodule.tensor R C M (W ⊗[R] C)
  letI φ : of R C (M ⊗[R] (W ⊗[R] C)) ⟶ cofree R C (ModuleCat.of R (M ⊗[R] W)) :=
    ofHom (R := R) (C := C) (Comodule.tensorCofreeHom C M W)
  haveI : IsIso ((forget₂ _ (ModuleCat.{max v w} R)).map φ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Comodule.tensorCofreeHom_bijective C M W)
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget₂ _ (ModuleCat.{max v w} R))
  exact asIso φ

/-- The morphism underlying the cofree tensor isomorphism. -/
theorem tensorCofreeIso_hom (M : ComoduleCat.{u, v, max v w} R C) (W : ModuleCat.{max v w} R) :
    letI := Comodule.tensor R C M (W ⊗[R] C)
    (tensorCofreeIso M W).hom = ofHom (R := R) (C := C) (Comodule.tensorCofreeHom C M W) :=
  (rfl)

/-- The cofree tensor isomorphism acts by the comparison morphism. -/
theorem tensorCofreeIso_hom_apply (M : ComoduleCat.{u, v, max v w} R C) (W : ModuleCat.{max v w} R)
    (x : M ⊗[R] (W ⊗[R] C)) : (tensorCofreeIso M W).hom x = Comodule.tensorCofreeHom C M W x :=
  (rfl)

/-- The inverse cofree tensor isomorphism acts by the inverse linear equivalence. -/
theorem tensorCofreeIso_inv_apply (M : ComoduleCat.{u, v, max v w} R C) (W : ModuleCat.{max v w} R)
    (x : (M ⊗[R] W) ⊗[R] C) :
    (tensorCofreeIso M W).inv x = (Comodule.tensorCofreeEquiv C M W).symm x := by
  apply (Comodule.tensorCofreeHom_bijective (R := R) (C := C) (M := M) (W := W)).1
  rw [← tensorCofreeIso_hom_apply, ← ComoduleCat.comp_apply, Iso.inv_hom_id,
    ComoduleCat.id_apply, ← Comodule.tensorCofreeEquiv_apply, LinearEquiv.apply_symm_apply]

end

/-- **The tensor product with an injective comodule is injective.** Over a field, if `V` is an
injective comodule over a commutative Hopf algebra, then `M ⊗ V` is injective for every comodule
`M`. -/
theorem injective_tensor {k : Type u} [Field k] {C : Type v} [CommRing C] [HopfAlgebra k C]
    (M V : ComoduleCat.{u, v, max v w} k C) [Injective V] :
    letI := Comodule.tensor k C M V
    Injective (of k C (M ⊗[k] V)) := by
  let _ := Comodule.tensor k C M V
  let _ := Comodule.tensor k C M (V ⊗[k] C)
  let s := retractCofreeOfInjective.{u, v, w} V
  have hr : (ComoduleCat.hom k C s.r).comp (ComoduleCat.hom k C s.i) = Comodule.Hom.id k C V :=
    s.retract
  let a : of k C (M ⊗[k] V) ⟶ of k C (M ⊗[k] (V ⊗[k] C)) :=
    ofHom (R := k) (C := C)
      (Comodule.Hom.tensorMap (Comodule.Hom.id k C M) (ComoduleCat.hom k C s.i))
  let b : of k C (M ⊗[k] (V ⊗[k] C)) ⟶ of k C (M ⊗[k] V) :=
    ofHom (R := k) (C := C)
      (Comodule.Hom.tensorMap (Comodule.Hom.id k C M) (ComoduleCat.hom k C s.r))
  have hab : a ≫ b = 𝟙 _ := by
    dsimp only [a, b]
    rw [← ComoduleCat.ofHom_comp, ← Comodule.Hom.tensorMap_comp, hr,
      Comodule.Hom.id_comp, Comodule.Hom.tensorMap_id, ComoduleCat.ofHom_id]
  have : Module.Injective k (M ⊗[k] V) := Module.injective_of_isSemisimpleRing k _
  have : Injective (ModuleCat.of k (M ⊗[k] V)) := Module.injective_object_of_injective_module k _
  have hinjCofree (N : ModuleCat.{max v w} k) [Injective N] :
      Injective (cofree k C N) := inferInstance
  have hinj : Injective (of k C (M ⊗[k] (V ⊗[k] C))) :=
    Injective.of_iso (tensorCofreeIso M (ModuleCat.of k V)).symm
      (hinjCofree (ModuleCat.of k (M ⊗[k] V)))
  exact Retract.injective { i := a, r := b, retract := hab }

end ComoduleCat

namespace Comodule.Cohomology

/-- The tensor product of a comodule with an injective comodule has no Hochschild cohomology in
positive degree. -/
theorem isZero_cohomology_succ_tensor_of_injective {k : Type u} [Field k] {C : Type v} [CommRing C]
    [HopfAlgebra k C] (M V : ComoduleCat.{u, v, max v w} k C) [Injective V] (n : ℕ) :
    letI := Comodule.tensor k C M V
    IsZero (cohomology.{u, v, max v w} k C (ComoduleCat.of k C (M ⊗[k] V)) (n + 1)) :=
  letI := Comodule.tensor k C M V
  haveI := ComoduleCat.injective_tensor.{u, v, w} M V
  isZero_cohomology_succ_of_injective.{u, v, w} k C _ n

end Comodule.Cohomology

end TauCeti
