/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Antipode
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
* `TauCeti.ComoduleCat.retractTensor`: an injective comodule `V` over a bialgebra `H` is a retract
  of `H ⊗ V` with the diagonal coaction, through `v ↦ 1 ⊗ v`.

## Main results

* `TauCeti.ComoduleCat.injective_tensor`: the tensor product with an injective comodule is
  injective.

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

/-- The inverse on a pure tensor uses the antipode on the coaction of `m`. -/
@[simp]
theorem tensorCofreeEquiv_symm_tmul (m : M) (w : W) (c : C) :
    (tensorCofreeEquiv C M W).symm ((m ⊗ₜ[R] w) ⊗ₜ[R] c) =
      (TensorProduct.comm R C W).lTensor M
        ((TensorProduct.assoc R M C W)
          ((TensorProduct.comm R C M
            (antipodeShear R C M (coact (R := R) (C := C) m ⊗ₜ[R] c))) ⊗ₜ[R] w)) := by
  simp [tensorCofreeEquiv, mulCoactEquiv_symm_tmul]

end Hopf

end

end Comodule

namespace ComoduleCat

noncomputable section

variable {R : Type u} [CommSemiring R] {C : Type v} [CommSemiring C] [HopfAlgebra R C]

/-- **The tensor product with a cofree comodule is cofree.** -/
def tensorCofreeIso (M : ComoduleCat.{u, v, max v w} R C)
    (W : SemimoduleCat.{max v w} R) :
    (letI := Comodule.tensor R C M (W ⊗[R] C)
     of R C (M ⊗[R] (W ⊗[R] C))) ≅ cofree R C (SemimoduleCat.of R (M ⊗[R] W)) := by
  letI := Comodule.tensor R C M (W ⊗[R] C)
  have he : (Comodule.tensorCofreeEquiv C M W).toLinearMap =
      (Comodule.tensorCofreeHom C M W).toLinearMap :=
    LinearMap.ext fun x ↦
    Comodule.tensorCofreeEquiv_apply (R := R) (C := C) (M := M) (W := W) x
  refine isoOfLinearEquiv (R := R) (C := C)
    (M := of R C (M ⊗[R] (W ⊗[R] C))) (N := cofree R C (SemimoduleCat.of R (M ⊗[R] W)))
    (Comodule.tensorCofreeEquiv C M W) ?_
  rw [he]
  exact (Comodule.tensorCofreeHom C M W).map_coact

/-- The morphism underlying the cofree tensor isomorphism. -/
@[simp]
theorem tensorCofreeIso_hom (M : ComoduleCat.{u, v, max v w} R C)
    (W : SemimoduleCat.{max v w} R) :
    letI := Comodule.tensor R C M (W ⊗[R] C)
    (tensorCofreeIso M W).hom = ofHom (R := R) (C := C) (Comodule.tensorCofreeHom C M W) :=
  ComoduleCat.hom_ext (R := R) (C := C) fun x ↦
    Comodule.tensorCofreeEquiv_apply (R := R) (C := C) (M := M) (W := W) x

/-- The inverse cofree tensor isomorphism acts by the inverse linear equivalence. -/
@[simp]
theorem tensorCofreeIso_inv_apply (M : ComoduleCat.{u, v, max v w} R C)
    (W : SemimoduleCat.{max v w} R)
    (x : (M ⊗[R] W) ⊗[R] C) :
    dsimp% (tensorCofreeIso M W).inv x = (Comodule.tensorCofreeEquiv C M W).symm x := by
  let := Comodule.tensor R C M (W ⊗[R] C)
  unfold tensorCofreeIso
  exact isoOfLinearEquiv_inv_apply (R := R) (C := C)
    (M := of R C (M ⊗[R] (W ⊗[R] C))) (N := cofree R C (SemimoduleCat.of R (M ⊗[R] W)))
    (Comodule.tensorCofreeEquiv C M W) _ x


end

/-- **The tensor product with an injective comodule is injective.** Over a field, if `V` is an
injective comodule over a commutative Hopf algebra, then `M ⊗ V` is injective for every comodule
`M`. -/
theorem injective_tensor {k : Type u} [Field k] {C : Type v} [CommSemiring C] [HopfAlgebra k C]
    (M V : ComoduleCat.{u, v, max v w} k C) [Injective V] :
    letI := Comodule.tensor k C M V
    Injective (of k C (M ⊗[k] V)) := by
  let _ := Comodule.tensor k C M V
  let _ := Comodule.tensor k C M (V ⊗[k] C)
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup k
  have : Module.Flat k C := inferInstance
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
  -- Infer injectivity before substituting the tensor carrier to avoid a typeclass timeout.
  have hinj : Injective (of k C (M ⊗[k] (V ⊗[k] C))) :=
    Injective.of_iso (tensorCofreeIso M (SemimoduleCat.of k V)).symm
      ((fun (N : ModuleCat.{max v w} k) (_ : Injective N) ↦
        (inferInstance : Injective (cofree k C N))) (ModuleCat.of k (M ⊗[k] V)) inferInstance)
  exact Retract.injective { i := a, r := b, retract := hab }

section RetractTensor

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [Bialgebra k H]

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor

/-- **An injective comodule is a direct summand of `H ⊗ V`.** An injective comodule `V` over a
bialgebra `H` is a retract of `H ⊗ V` with the diagonal coaction, through the morphism
`v ↦ 1 ⊗ v`. -/
noncomputable def retractTensor (V : ComoduleCat.{u, v, max v w} k H) [Injective V] :
    Retract V (.of k H (H ⊗[k] V)) :=
  let η : Comodule.Hom k H V (H ⊗[k] V) :=
    { toLinearMap := TensorProduct.mk k H V 1
      map_coact := LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          Comodule.tensor_coact, Comodule.tensorCoact_tmul, Comodule.instSelf_coact,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        induction Comodule.coact (R := k) (C := H) v with
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul v h => simp }
  let ι : V ⟶ .of k H (H ⊗[k] V) := ofHom (R := k) (C := H) η
  -- The counit of `H` gives a linear left inverse of `v ↦ 1 ⊗ v`.
  have : Mono ι := ConcreteCategory.mono_of_injective ι <| Function.LeftInverse.injective
    (g := fun x ↦ TensorProduct.lid k V ((Coalgebra.counit (R := k) (A := H)).rTensor V x))
    fun v ↦ (by simp : TensorProduct.lid k V
      ((Coalgebra.counit (R := k) (A := H)).rTensor V ((1 : H) ⊗ₜ[k] v)) = v)
  { i := ι, r := Injective.factorThru (𝟙 V) ι, retract := Injective.comp_factorThru _ _ }

/-- The inclusion of `retractTensor` is the linear map `v ↦ 1 ⊗ v`. -/
@[simp]
theorem retractTensor_i (V : ComoduleCat.{u, v, max v w} k H) [Injective V] :
    (ComoduleCat.hom k H (retractTensor V).i).toLinearMap = TensorProduct.mk k H V 1 :=
  (rfl)

end RetractTensor

end ComoduleCat


end TauCeti
