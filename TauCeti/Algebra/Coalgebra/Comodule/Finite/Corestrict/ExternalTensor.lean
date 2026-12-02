/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RecoverTensorCoaction

/-!
# Natural tensor coactions are corestricted external tensor products

Let `B`, `C` and `D` be coalgebras over a field `k`. A coalgebra map `f : B ⊗[k] C →ₗc[k] D`
gives a right `D`-coaction on `M ⊗[k] N` for each finite right `B`-comodule `M` and each finite
right `C`-comodule `N`: corestrict the external tensor product along `f`. This family is natural
in `M` and `N`. This file proves that every natural family of tensor coactions arises in this way
from exactly one coalgebra map, the map `TauCeti.TensorCoaction.coalgHom` recovered from its
matrix coefficients. The correspondence is compatible with postcomposition by coalgebra maps out
of `D`, and the identity of `B ⊗[k] C` corresponds to the external tensor product.

## Main definitions

* `TauCeti.TensorCoaction.corestrict`: postcompose a natural family with a coalgebra map.
* `TauCeti.TensorCoaction.external`: the family of external tensor coactions.
* `CoalgHom.tensorCoaction`: the family attached to a coalgebra map out of `B ⊗[k] C`.
* `TauCeti.TensorCoaction.equivCoalgHom`: natural tensor coactions are equivalent to coalgebra
  maps out of `B ⊗[k] C`.
* `TauCeti.TensorCoaction.bifunctor`: the bifunctor to finite `D`-comodules given by a family.
* `TauCeti.TensorCoaction.bifunctorIso`: this bifunctor is the external tensor bifunctor followed
  by corestriction along the recovered coalgebra map.

## References

* P. Deligne and J. S. Milne, *Tannakian Categories*, proof of Proposition 2.16.
* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory
open scoped TensorProduct
open TensorProduct

namespace TauCeti

universe u v w x y

variable {k : Type u} [Field k]
variable {B : Type v} {C : Type w} {D : Type x} {E : Type y}
variable [AddCommGroup B] [Module k B] [Coalgebra k B]
variable [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommGroup D] [Module k D] [Coalgebra k D]
variable [AddCommGroup E] [Module k E] [Coalgebra k E]

namespace TensorCoaction

/-- Corestrict every coaction of a natural family along a coalgebra map. -/
def corestrict (ρ : TensorCoaction (k := k) (B := B) (C := C) (D := D)) (g : D →ₗc[k] E) :
    TensorCoaction (k := k) (B := B) (C := C) (D := E) where
  comodule M N :=
    letI := ρ.comodule M N
    Comodule.Corestrict g
  naturality {M M' N N'} f h := by
    let := ρ.comodule M N
    let := ρ.comodule M' N'
    let : Comodule k E (M ⊗[k] N) := Comodule.Corestrict g
    let : Comodule k E (M' ⊗[k] N') := Comodule.Corestrict g
    exact (Comodule.corestrictHom g
      (⟨map f.toLinearMap h.toLinearMap, ρ.naturality f h⟩ :
        Comodule.Hom k D (M ⊗[k] N) (M' ⊗[k] N'))).map_coact

/-- The comodules of a corestricted family are the corestricted comodules. -/
@[simp]
theorem corestrict_comodule (ρ : TensorCoaction (k := k) (B := B) (C := C) (D := D))
    (g : D →ₗc[k] E) (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C) :
    (ρ.corestrict g).comodule M N =
      letI := ρ.comodule M N
      Comodule.Corestrict g :=
  (rfl)

/-- Coefficients of a corestricted family are the images of the original coefficients. -/
@[simp]
theorem corestrict_coefficient (ρ : TensorCoaction (k := k) (B := B) (C := C) (D := D))
    (g : D →ₗc[k] E) (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C)
    (φ : Module.Dual k M) (ψ : Module.Dual k N) (m : M) (n : N) :
    (ρ.corestrict g).coefficient M N φ ψ m n = g (ρ.coefficient M N φ ψ m n) := by
  let := ρ.comodule M N
  let : Comodule k E (M ⊗[k] N) := Comodule.Corestrict g
  have h := g.matrixCoefficient_corestrict (dualDistrib k M N (φ ⊗ₜ[k] ψ)) (m ⊗ₜ[k] n)
  rw [Comodule.matrixCoefficient_def, Comodule.matrixCoefficient_def] at h
  rw [coefficient_def, coefficient_def]
  exact h

/-- The coalgebra map recovered from a corestricted family is the composite with the map along
which one corestricts. -/
@[simp]
theorem coalgHom_corestrict (ρ : TensorCoaction (k := k) (B := B) (C := C) (D := D))
    (g : D →ₗc[k] E) : (ρ.corestrict g).coalgHom = g.comp ρ.coalgHom :=
  (coalgHom_unique _ _ fun M N φ ψ m n => by
    rw [CoalgHom.comp_apply, coalgHom_matrixCoefficient, corestrict_coefficient]).symm

variable (k B C) in
/-- The external tensor products of finite comodules, as a natural family of coactions of the
tensor-product coalgebra. -/
noncomputable def external : TensorCoaction (k := k) (B := B) (C := C) (D := B ⊗[k] C) where
  comodule _ _ := Comodule.externalTensor
  naturality f g := by
    simpa only [Comodule.externalTensor_coact, LinearMap.rTensor_def] using
      Comodule.externalCoact_natural f g

/-- The comodules of the external family are the external tensor products. -/
@[simp]
theorem external_comodule (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C) :
    (external k B C).comodule M N = Comodule.externalTensor :=
  (rfl)

/-- The coefficients of an external tensor product are the tensors of the coefficients of its
factors. -/
@[simp]
theorem external_coefficient (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C)
    (φ : Module.Dual k M) (ψ : Module.Dual k N) (m : M) (n : N) :
    (external k B C).coefficient M N φ ψ m n =
      Comodule.matrixCoefficient (C := B) φ m ⊗ₜ[k] Comodule.matrixCoefficient (C := C) ψ n := by
  rw [coefficient_def, external_comodule, Comodule.externalTensor_coact,
    Comodule.externalCoact_tmul, Comodule.matrixCoefficient_def, Comodule.matrixCoefficient_def]
  induction Comodule.coact (R := k) (C := B) m using TensorProduct.inductionOn with
  | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
  | tmul m b =>
    induction Comodule.coact (R := k) (C := C) n using TensorProduct.inductionOn with
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | tmul n c => simp [smul_tmul', smul_smul, mul_comm]

/-- The ordinary external coactions recover the identity coalgebra map. -/
@[simp]
theorem coalgHom_external : (external k B C).coalgHom = CoalgHom.id k (B ⊗[k] C) :=
  (coalgHom_unique _ _ fun M N φ ψ m n => by
    rw [CoalgHom.id_apply, external_coefficient]).symm

end TensorCoaction

/-- The natural tensor coactions attached to a coalgebra map out of `B ⊗[k] C`: corestrict the
external tensor products along it. -/
noncomputable def _root_.CoalgHom.tensorCoaction (f : B ⊗[k] C →ₗc[k] D) :
    TensorCoaction (k := k) (B := B) (C := C) (D := D) :=
  (TensorCoaction.external k B C).corestrict f

/-- The comodules attached to a coalgebra map are the corestricted external tensor products. -/
@[simp]
theorem _root_.CoalgHom.tensorCoaction_comodule (f : B ⊗[k] C →ₗc[k] D)
    (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C) :
    f.tensorCoaction.comodule M N =
      letI := Comodule.externalTensor (R := k) (B := B) (C := C) (M := M) (N := N)
      Comodule.Corestrict f :=
  (rfl)

/-- The coefficients of the family attached to `f` are the values of `f` on the tensors of the
coefficients of the two factors. -/
@[simp]
theorem _root_.CoalgHom.tensorCoaction_coefficient (f : B ⊗[k] C →ₗc[k] D)
    (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C)
    (φ : Module.Dual k M) (ψ : Module.Dual k N) (m : M) (n : N) :
    f.tensorCoaction.coefficient M N φ ψ m n =
      f (Comodule.matrixCoefficient (C := B) φ m ⊗ₜ[k]
        Comodule.matrixCoefficient (C := C) ψ n) := by
  rw [CoalgHom.tensorCoaction, TensorCoaction.corestrict_coefficient,
    TensorCoaction.external_coefficient]

/-- The identity coalgebra map gives the external tensor products. -/
@[simp]
theorem _root_.CoalgHom.tensorCoaction_id :
    (CoalgHom.id k (B ⊗[k] C)).tensorCoaction = TensorCoaction.external k B C := by
  refine TensorCoaction.ext fun M N => ?_
  let : Comodule k (B ⊗[k] C) (M ⊗[k] N) := Comodule.externalTensor
  exact Comodule.corestrictCoact_id (M := M ⊗[k] N)

/-- The family attached to a composite coalgebra map is the corestriction of the family attached
to the first map. -/
theorem _root_.CoalgHom.tensorCoaction_comp (g : D →ₗc[k] E) (f : B ⊗[k] C →ₗc[k] D) :
    (g.comp f).tensorCoaction = f.tensorCoaction.corestrict g := by
  refine TensorCoaction.ext fun M N => ?_
  let : Comodule k (B ⊗[k] C) (M ⊗[k] N) := Comodule.externalTensor
  exact Comodule.corestrictCoact_comp (M := M ⊗[k] N) f g

namespace TensorCoaction

/-- The coalgebra map recovered from the corestrictions of the external tensor products along
`f` is `f`. -/
@[simp]
theorem coalgHom_tensorCoaction (f : B ⊗[k] C →ₗc[k] D) : f.tensorCoaction.coalgHom = f := by
  rw [CoalgHom.tensorCoaction, coalgHom_corestrict, coalgHom_external, CoalgHom.comp_id]

variable (ρ : TensorCoaction (k := k) (B := B) (C := C) (D := D))

/-- A natural family of tensor coactions consists of the corestrictions of the external tensor
products along its recovered coalgebra map. -/
@[simp]
theorem tensorCoaction_coalgHom : ρ.coalgHom.tensorCoaction = ρ := by
  refine TensorCoaction.ext fun M N => ?_
  refine TensorProduct.ext' fun m n => ?_
  let : Comodule k (B ⊗[k] C) (M ⊗[k] N) := Comodule.externalTensor
  rw [ρ.coact_tmul, CoalgHom.tensorCoaction_comodule, Comodule.corestrict_coact_apply,
    Comodule.externalTensor_coact, Comodule.externalCoact_tmul,
    AlgebraTensorModule.tensorTensorTensorComm_eq, ← coalgHom_toLinearMap,
    CoalgHom.toLinearMap_eq_ofClass]

/-- Each supplied coaction is the corestriction of the external tensor product along the
recovered coalgebra map. -/
theorem comodule_eq_corestrict (M : FGComoduleCat.{u, v, v} k B)
    (N : FGComoduleCat.{u, w, w} k C) :
    ρ.comodule M N =
      letI := Comodule.externalTensor (R := k) (B := B) (C := C) (M := M) (N := N)
      Comodule.Corestrict ρ.coalgHom := by
  rw [← CoalgHom.tensorCoaction_comodule, tensorCoaction_coalgHom]

/-- Natural tensor coactions by `D` are equivalent to coalgebra maps `B ⊗[k] C → D`. -/
noncomputable def equivCoalgHom :
    TensorCoaction (k := k) (B := B) (C := C) (D := D) ≃ (B ⊗[k] C →ₗc[k] D) where
  toFun ρ := ρ.coalgHom
  invFun f := f.tensorCoaction
  left_inv ρ := ρ.tensorCoaction_coalgHom
  right_inv f := coalgHom_tensorCoaction f

/-- The coalgebra map corresponding to a natural family is its recovered map. -/
@[simp]
theorem equivCoalgHom_apply : equivCoalgHom ρ = ρ.coalgHom :=
  (rfl)

/-- The family corresponding to a coalgebra map consists of corestricted external products. -/
@[simp]
theorem equivCoalgHom_symm_apply (f : B ⊗[k] C →ₗc[k] D) :
    equivCoalgHom.symm f = f.tensorCoaction :=
  (rfl)

/-- The bifunctor from pairs of finite comodules to finite `D`-comodules given by a natural
family of tensor coactions. On morphisms it is the ordinary tensor product of linear maps. -/
@[expose]
noncomputable def bifunctor :
    FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C ⥤
      FGComoduleCat.{u, x, max v w} k D where
  obj P :=
    letI := ρ.comodule P.1 P.2
    FGComoduleCat.of (P.1 ⊗[k] P.2)
  map {P Q} f :=
    letI := ρ.comodule P.1 P.2
    letI := ρ.comodule Q.1 Q.2
    FGComoduleCat.ofHom
      ⟨map f.1.hom.toLinearMap f.2.hom.toLinearMap, ρ.naturality f.1.hom f.2.hom⟩
  map_id P := by
    let := ρ.comodule P.1 P.2
    refine (congrArg FGComoduleCat.ofHom (Comodule.Hom.toLinearMap_injective ?_)).trans
      FGComoduleCat.ofHom_id
    simp
  map_comp {P Q S} f g := by
    let := ρ.comodule P.1 P.2
    let := ρ.comodule Q.1 Q.2
    let := ρ.comodule S.1 S.2
    refine (congrArg FGComoduleCat.ofHom (Comodule.Hom.toLinearMap_injective ?_)).trans
      (FGComoduleCat.ofHom_comp _ _)
    simp [TensorProduct.map_comp]

/-- The bifunctor of a natural family sends a pair to its tensor space with the supplied
coaction. -/
@[simp]
theorem bifunctor_obj (P : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C) :
    ρ.bifunctor.obj P =
      letI := ρ.comodule P.1 P.2
      FGComoduleCat.of (P.1 ⊗[k] P.2) :=
  (rfl)

/-- The bifunctor of a natural family is the ordinary tensor product on underlying linear
maps. -/
@[simp]
theorem bifunctor_map_toLinearMap {P Q : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C}
    (f : P ⟶ Q) :
    (ρ.bifunctor.map f).hom.toLinearMap = map f.1.hom.toLinearMap f.2.hom.toLinearMap :=
  (rfl)

/-- Corestricting a natural family corestricts its bifunctor. -/
theorem bifunctor_corestrict (g : D →ₗc[k] E) :
    (ρ.corestrict g).bifunctor = ρ.bifunctor ⋙ FGComoduleCat.corestrict g :=
  (rfl)

section BifunctorIso

-- The external tensor bifunctor takes its two finite comodules in one carrier universe.
variable {C' : Type v} [AddCommGroup C'] [Module k C'] [Coalgebra k C']
variable {ρ : TensorCoaction (k := k) (B := B) (C := C') (D := D)} {f : B ⊗[k] C' →ₗc[k] D}

-- The colinearity equation of the identity, on the tensor spaces before they are bundled.
private theorem map_refl_comp_coact (h : ρ.coalgHom = f) (M : FGComoduleCat.{u, v, v} k B)
    (N : FGComoduleCat.{u, v, v} k C') :
    map (LinearEquiv.refl k (M ⊗[k] N)).toLinearMap LinearMap.id ∘ₗ (ρ.comodule M N).coact =
      (f.tensorCoaction.comodule M N).coact ∘ₗ (LinearEquiv.refl k (M ⊗[k] N)).toLinearMap := by
  rw [← h, ρ.tensorCoaction_coalgHom, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_comp, LinearMap.comp_id]

/-- The bifunctor of a natural family with recovered coalgebra map `f` is the external tensor
bifunctor followed by corestriction along `f`. The components are the identities of the tensor
spaces.

Take `f = ρ.coalgHom` to describe a given family `ρ`, and `ρ = f.tensorCoaction` to describe the
family attached to a given coalgebra map `f`. -/
noncomputable def bifunctorIso (h : ρ.coalgHom = f) :
    ρ.bifunctor ≅
      FGComoduleCat.externalTensorBifunctor.{u, v, v, v} k B C' ⋙ FGComoduleCat.corestrict f :=
  NatIso.ofComponents
    (fun P => FGComoduleCat.isoOfLinearEquiv (LinearEquiv.refl k (P.1 ⊗[k] P.2)) 
      (map_refl_comp_coact h P.1 P.2))
    fun g => by
      apply ObjectProperty.hom_ext
      apply Comodule.Hom.toLinearMap_injective
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        ComoduleCat.toLinearMap_comp, ComoduleCat.toLinearMap_comp, bifunctor_map_toLinearMap,
        Functor.comp_map, FGComoduleCat.corestrict_map_toLinearMap,
        FGComoduleCat.externalTensorBifunctor_map]
      -- The components are `isoOfLinearEquiv` of the identity equivalence, so their underlying
      -- linear maps are identities by definition.
      exact (LinearMap.id_comp _).trans
        ((Comodule.Hom.externalTensorMap_toLinearMap g.1.hom g.2.hom).symm.trans
          (LinearMap.comp_id _).symm)

/-- The comparison of bifunctors is the identity on each tensor space. -/
@[simp]
theorem bifunctorIso_hom_app_toLinearMap (h : ρ.coalgHom = f)
    (P : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, v, v} k C') :
    ((bifunctorIso h).hom.app P).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse comparison of bifunctors is the identity on each tensor space. -/
@[simp]
theorem bifunctorIso_inv_app_toLinearMap (h : ρ.coalgHom = f)
    (P : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, v, v} k C') :
    ((bifunctorIso h).inv.app P).hom.toLinearMap = LinearMap.id :=
  (rfl)

end BifunctorIso

end TensorCoaction

end TauCeti
