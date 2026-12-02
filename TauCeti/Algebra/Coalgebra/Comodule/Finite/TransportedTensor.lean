/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.MarkedMonoidalEquivalence
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Tensor coactions transported across an equivalence

Let `B` be a coalgebra over a field `k`. Let `C` be a monoidal category with an equivalence
`E : C ≌ FGComoduleCat k B` and a marking `θ` of the underlying space functor `E.functor ⋙ forget₂`
by a strong monoidal functor `ω`. No multiplication on `B` is assumed. The tensor product of `C`,
transported across `E`, puts a right `B`-coaction on `M ⊗[k] N` for all finite comodules `M` and
`N`, naturally in both. The coalgebra map `B ⊗[k] B →ₗc[k] B` recovered from these coactions
multiplies the matrix coefficients of `E X` and `E Y` to matrix coefficients of `E (X ⊗ Y)`, and
it is the only linear map which does so. The transported tensor product of finite comodules is
the external tensor product followed by corestriction along this map. The unit of `C` and the
associativity and commutativity of the multiplication are not treated here.

The transport step is stated for any three coalgebras and any bifunctor `T` from pairs of finite
comodules over the first two to finite comodules over the third, whose underlying spaces are
identified naturally with the ordinary tensor products.

## Main definitions

* `TauCeti.TensorCoaction.ofBifunctor`: the natural tensor coactions given by such a bifunctor `T`.
* `TauCeti.TensorCoaction.ofBifunctorIso`: the bifunctor of these tensor coactions is `T`.
* `CategoryTheory.Equivalence.transportedTensorCoaction`: the tensor coactions on finite
  `B`-comodules transported from `C`.
* `CategoryTheory.Equivalence.transportedTensorIso`: the transported tensor product is the
  corestricted external tensor product.

## Main results

* `CategoryTheory.Equivalence.map_fiberTensorEquiv_coact`: the identifications
  `E X ⊗ E Y ≃ E (X ⊗ Y)` are colinear for the transported coactions.
* `CategoryTheory.Equivalence.transportedTensorCoaction_coefficient` and
  `CategoryTheory.Equivalence.transportedTensorCoaction_coalgHom_unique`: the coefficient formula
  and the uniqueness of the recovered map.
* `CategoryTheory.Equivalence.transportedTensorCoaction_linearMap_eq_mul'`: if `B` is a bialgebra
  whose diagonal tensor coactions are the transported ones, the recovered map is the multiplication
  of `B`.

## References

* P. Deligne and J. S. Milne, *Tannakian Categories*, Proposition 2.16 and its proof.
-/

public section

attribute [local instance] TauCeti.Comodule.tensor

open CategoryTheory MonoidalCategory
open TauCeti
open scoped TensorProduct

universe u v w x y w'

namespace TauCeti.TensorCoaction

variable {k : Type u} [Field k]
variable {B : Type v} {C : Type w} {D : Type x}
variable [AddCommGroup B] [Module k B] [Coalgebra k B]
variable [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommGroup D] [Module k D] [Coalgebra k D]

section OfBifunctor

variable
  (T : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C ⥤ FGComoduleCat.{u, x, y} k D)
  (e : ∀ (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C),
    M ⊗[k] N ≃ₗ[k] T.obj (M, N))
  (he : ∀ {M M' : FGComoduleCat.{u, v, v} k B} {N N' : FGComoduleCat.{u, w, w} k C}
    (f : M ⟶ M') (g : N ⟶ N'),
    (T.map (Prod.mkHom f g)).hom.toLinearMap ∘ₗ (e M N).toLinearMap =
      (e M' N').toLinearMap ∘ₗ TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap)

/-- The natural tensor coactions obtained from a bifunctor `T` of finite comodules whose
underlying spaces are identified with the ordinary tensor products, naturally in both
variables. -/
noncomputable def ofBifunctor : TensorCoaction (k := k) (B := B) (C := C) (D := D) where
  comodule M N := Comodule.Transport (e M N).symm
  naturality {M M' N N'} f g := by
    let : Comodule k D (M ⊗[k] N) := Comodule.Transport (e M N).symm
    let : Comodule k D (M' ⊗[k] N') := Comodule.Transport (e M' N').symm
    have h := (Comodule.transportHom (e M N).symm (e M' N').symm
      (T.map (Prod.mkHom (ObjectProperty.homMk f) (ObjectProperty.homMk g))).hom).map_coact
    rwa [Comodule.transportHom_toLinearMap, LinearEquiv.symm_symm, he, ← LinearMap.comp_assoc,
      LinearEquiv.symm_comp, LinearMap.id_comp] at h

/-- The identification of `M ⊗ N` with the space underlying `T (M, N)` is colinear for the
transported coaction. -/
theorem map_ofBifunctor_coact (M : FGComoduleCat.{u, v, v} k B)
    (N : FGComoduleCat.{u, w, w} k C) :
    TensorProduct.map (e M N).toLinearMap LinearMap.id ∘ₗ
        ((ofBifunctor T e he).comodule M N).coact =
      Comodule.coact (R := k) (C := D) (M := T.obj (M, N)) ∘ₗ (e M N).toLinearMap := by
  let : Comodule k D (M ⊗[k] N) := Comodule.Transport (e M N).symm
  have h := (Comodule.transportInvHom (C := D) (e M N).symm).map_coact
  rwa [Comodule.transportInvHom_toLinearMap, LinearEquiv.symm_symm] at h

/-- The coefficients of the transported coactions are the coefficients of `T (M, N)` at the
corresponding vector and functional. -/
theorem ofBifunctor_coefficient (M : FGComoduleCat.{u, v, v} k B)
    (N : FGComoduleCat.{u, w, w} k C) (φ : Module.Dual k M) (ψ : Module.Dual k N)
    (m : M) (n : N) :
    (ofBifunctor T e he).coefficient M N φ ψ m n =
      Comodule.matrixCoefficient (C := D)
        ((TensorProduct.dualDistrib k M N (φ ⊗ₜ[k] ψ)).comp (e M N).symm.toLinearMap)
        (e M N (m ⊗ₜ[k] n)) :=
  coefficient_eq_matrixCoefficient _ (e M N) (map_ofBifunctor_coact T e he M N) φ ψ m n

end OfBifunctor

section OfBifunctorIso

-- Morphisms of finite comodules relate carriers in one universe, that of `M ⊗ N`.
variable
  (T : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C ⥤
    FGComoduleCat.{u, x, max v w} k D)
  (e : ∀ (M : FGComoduleCat.{u, v, v} k B) (N : FGComoduleCat.{u, w, w} k C),
    M ⊗[k] N ≃ₗ[k] T.obj (M, N))
  (he : ∀ {M M' : FGComoduleCat.{u, v, v} k B} {N N' : FGComoduleCat.{u, w, w} k C}
    (f : M ⟶ M') (g : N ⟶ N'),
    (T.map (Prod.mkHom f g)).hom.toLinearMap ∘ₗ (e M N).toLinearMap =
      (e M' N').toLinearMap ∘ₗ TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap)

/-- The bifunctor of the tensor coactions obtained from `T` is isomorphic to `T` through the given
identifications. -/
noncomputable def ofBifunctorIso : (ofBifunctor T e he).bifunctor ≅ T :=
  NatIso.ofComponents
    (fun P => FGComoduleCat.isoOfLinearEquiv (e P.1 P.2) (map_ofBifunctor_coact T e he P.1 P.2))
    fun g => by
      apply ObjectProperty.hom_ext
      apply Comodule.Hom.toLinearMap_injective
      rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        ComoduleCat.toLinearMap_comp, ComoduleCat.toLinearMap_comp, bifunctor_map_toLinearMap]
      -- The linear maps underlying the components are the given `e`, by definition.
      exact (he g.1 g.2).symm

/-- The comparison with `T` is the given identification on underlying spaces. -/
@[simp]
theorem ofBifunctorIso_hom_app_toLinearMap
    (P : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C) :
    ((ofBifunctorIso T e he).hom.app P).hom.toLinearMap = (e P.1 P.2).toLinearMap :=
  (rfl)

/-- The inverse comparison with `T` is the inverse identification on underlying spaces. -/
@[simp]
theorem ofBifunctorIso_inv_app_toLinearMap
    (P : FGComoduleCat.{u, v, v} k B × FGComoduleCat.{u, w, w} k C) :
    ((ofBifunctorIso T e he).inv.app P).hom.toLinearMap = (e P.1 P.2).symm.toLinearMap :=
  (rfl)

end OfBifunctorIso

end TauCeti.TensorCoaction

namespace CategoryTheory.Equivalence

variable {k : Type u} [Field k] {B : Type u} [AddCommGroup B] [Module k B] [Coalgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C]
variable (E : C ≌ FGComoduleCat.{u, u, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Monoidal]
variable (θ : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} k B) (SemimoduleCat.{u} k) ≅ ω)

/-- The identification of `M ⊗ N` with the space underlying the tensor product of `M` and `N`
transported across the equivalence `E`. -/
noncomputable def transportedTensorEquiv (M N : FGComoduleCat.{u, u, u} k B) :
    M ⊗[k] N ≃ₗ[k] E.functor.obj (E.inverse.obj M ⊗ E.inverse.obj N) :=
  (TensorProduct.congr
    (((forget₂ (FGComoduleCat.{u, u, u} k B) (SemimoduleCat.{u} k)).mapIso
      (E.counitIso.app M).symm).toLinearEquivₛ)
    (((forget₂ (FGComoduleCat.{u, u, u} k B) (SemimoduleCat.{u} k)).mapIso
      (E.counitIso.app N).symm).toLinearEquivₛ)).trans
    (E.functor.fiberTensorEquiv ω θ (E.inverse.obj M) (E.inverse.obj N))

/-- The transported identification is the inverse counit on each factor followed by the fibre
identification. -/
theorem transportedTensorEquiv_toLinearMap (M N : FGComoduleCat.{u, u, u} k B) :
    (E.transportedTensorEquiv ω θ M N).toLinearMap =
      (E.functor.fiberTensorEquiv ω θ (E.inverse.obj M) (E.inverse.obj N)).toLinearMap ∘ₗ
        TensorProduct.map (E.counitInv.app M).hom.toLinearMap
          (E.counitInv.app N).hom.toLinearMap :=
  (rfl)

/-- The transported identification is natural in both finite comodules. -/
theorem map_transportedTensorEquiv {M M' N N' : FGComoduleCat.{u, u, u} k B}
    (f : M ⟶ M') (g : N ⟶ N') :
    (E.functor.map (E.inverse.map f ⊗ₘ E.inverse.map g)).hom.toLinearMap ∘ₗ
        (E.transportedTensorEquiv ω θ M N).toLinearMap =
      (E.transportedTensorEquiv ω θ M' N').toLinearMap ∘ₗ
        TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap := by
  have h {M M' : FGComoduleCat.{u, u, u} k B} (f : M ⟶ M') :
      (E.functor.map (E.inverse.map f)).hom.toLinearMap ∘ₗ
          (E.counitInv.app M).hom.toLinearMap =
        (E.counitInv.app M').hom.toLinearMap ∘ₗ f.hom.toLinearMap := by
    simpa only [Functor.id_map, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
      ComoduleCat.toLinearMap_comp] using
      congrArg (fun a => a.hom.toLinearMap) (E.counitInv.naturality f).symm
  rw [transportedTensorEquiv_toLinearMap, transportedTensorEquiv_toLinearMap,
    ← LinearMap.comp_assoc, E.functor.map_fiberTensorEquiv, LinearMap.comp_assoc,
    LinearMap.comp_assoc, ← TensorProduct.map_comp, ← TensorProduct.map_comp, h f, h g]

/-- The natural tensor coactions on finite `B`-comodules obtained by transporting the tensor
product of `C` across an equivalence `E`, using the marking `θ` of a monoidal fibre functor to
identify the underlying spaces with ordinary tensor products. -/
noncomputable def transportedTensorCoaction :
    TensorCoaction (k := k) (B := B) (C := B) (D := B) :=
  .ofBifunctor (E.inverse.prod E.inverse ⋙ tensor C ⋙ E.functor)
    (E.transportedTensorEquiv ω θ) (E.map_transportedTensorEquiv ω θ)

/-- The identification of `M ⊗ N` with the transported tensor product is colinear for the
transported tensor coaction. -/
theorem map_transportedTensorEquiv_coact (M N : FGComoduleCat.{u, u, u} k B) :
    TensorProduct.map (E.transportedTensorEquiv ω θ M N).toLinearMap LinearMap.id ∘ₗ
        ((E.transportedTensorCoaction ω θ).comodule M N).coact =
      Comodule.coact (R := k) (C := B)
          (M := E.functor.obj (E.inverse.obj M ⊗ E.inverse.obj N)) ∘ₗ
        (E.transportedTensorEquiv ω θ M N).toLinearMap :=
  TensorCoaction.map_ofBifunctor_coact (E.inverse.prod E.inverse ⋙ tensor C ⋙ E.functor)
    (E.transportedTensorEquiv ω θ) (E.map_transportedTensorEquiv ω θ) M N

/-- The fibre identification `E X ⊗ E Y ≃ E (X ⊗ Y)` is colinear for the transported tensor
coaction. -/
theorem map_fiberTensorEquiv_coact (X Y : C) :
    TensorProduct.map (E.functor.fiberTensorEquiv ω θ X Y).toLinearMap LinearMap.id ∘ₗ
        ((E.transportedTensorCoaction ω θ).comodule (E.functor.obj X) (E.functor.obj Y)).coact =
      Comodule.coact (R := k) (C := B) (M := E.functor.obj (X ⊗ Y)) ∘ₗ
        (E.functor.fiberTensorEquiv ω θ X Y).toLinearMap := by
  have he : (E.transportedTensorEquiv ω θ (E.functor.obj X) (E.functor.obj Y)).toLinearMap =
      (E.functor.map (E.unit.app X ⊗ₘ E.unit.app Y)).hom.toLinearMap ∘ₗ
        (E.functor.fiberTensorEquiv ω θ X Y).toLinearMap := by
    rw [transportedTensorEquiv_toLinearMap, counitInv_app_functor, counitInv_app_functor]
    exact (E.functor.map_fiberTensorEquiv ω θ (E.unit.app X) (E.unit.app Y)).symm
  have hid : (E.functor.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y)).hom.toLinearMap ∘ₗ
      (E.functor.map (E.unit.app X ⊗ₘ E.unit.app Y)).hom.toLinearMap = LinearMap.id := by
    have h : E.functor.map (E.unit.app X ⊗ₘ E.unit.app Y) ≫
        E.functor.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y) = 𝟙 _ := by
      rw [← Functor.map_comp, tensorHom_comp_tensorHom]
      simp
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
      ComoduleCat.toLinearMap_comp, ComoduleCat.toLinearMap_id] using
      congrArg (fun a => a.hom.toLinearMap) h
  have hρ := E.map_transportedTensorEquiv_coact ω θ (E.functor.obj X) (E.functor.obj Y)
  have hk := (E.functor.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y)).hom.map_coact
  rw [he] at hρ
  have hcomp := congrArg (fun a => TensorProduct.map
    (E.functor.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y)).hom.toLinearMap LinearMap.id ∘ₗ a) hρ
  simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hid, LinearMap.id_comp] at hcomp
  refine hcomp.trans ?_
  rw [hk, LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _
    (E.functor.map (E.unitInv.app X ⊗ₘ E.unitInv.app Y)).hom.toLinearMap, hid, LinearMap.id_comp]

/-- The coefficients of the transported tensor coaction on `E X ⊗ E Y` are the coefficients of
`E (X ⊗ Y)` at the corresponding vector and functional. -/
@[simp]
theorem transportedTensorCoaction_coefficient (X Y : C)
    (φ : Module.Dual k (E.functor.obj X)) (ψ : Module.Dual k (E.functor.obj Y))
    (m : E.functor.obj X) (n : E.functor.obj Y) :
    (E.transportedTensorCoaction ω θ).coefficient (E.functor.obj X) (E.functor.obj Y) φ ψ m n =
      Comodule.matrixCoefficient (C := B)
        ((TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)).comp
          (E.functor.fiberTensorEquiv ω θ X Y).symm.toLinearMap)
        (E.functor.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n)) :=
  TensorCoaction.coefficient_eq_matrixCoefficient _ _ (E.map_fiberTensorEquiv_coact ω θ X Y) φ ψ m n

/-- A linear map which multiplies the coefficients of `E X` and `E Y` to those of `E (X ⊗ Y)` is
the map recovered from the transported tensor coaction. -/
theorem transportedTensorCoaction_linearMap_unique (F : B ⊗[k] B →ₗ[k] B)
    (hF : ∀ (X Y : C) (φ : Module.Dual k (E.functor.obj X)) (ψ : Module.Dual k (E.functor.obj Y))
      (m : E.functor.obj X) (n : E.functor.obj Y),
      F (Comodule.matrixCoefficient (C := B) φ m ⊗ₜ[k] Comodule.matrixCoefficient (C := B) ψ n) =
        Comodule.matrixCoefficient (C := B)
          ((TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)).comp
            (E.functor.fiberTensorEquiv ω θ X Y).symm.toLinearMap)
          (E.functor.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n))) :
    F = (E.transportedTensorCoaction ω θ).linearMap := by
  refine TensorCoaction.linearMap_unique _ F fun M N φ ψ m n => ?_
  -- Move the two vectors along the counit isomorphisms `E (E⁻¹ M) ≅ M` and `E (E⁻¹ N) ≅ N`.
  let c (M : FGComoduleCat.{u, u, u} k B) :
    Comodule.Hom k B (E.functor.obj (E.inverse.obj M)) M := (E.counit.app M).hom
  let d (M : FGComoduleCat.{u, u, u} k B) :
    Comodule.Hom k B M (E.functor.obj (E.inverse.obj M)) := (E.counitInv.app M).hom
  have hc (M : FGComoduleCat.{u, u, u} k B) (m : M) : c M (d M m) = m := by
    have h := congrArg (fun a => a.hom.toLinearMap) (E.counitIso.inv_hom_id_app M)
    simp only [ObjectProperty.FullSubcategory.comp_hom, ComoduleCat.toLinearMap_comp] at h
    exact LinearMap.congr_fun h m
  have hm := Comodule.matrixCoefficient_map (c M) φ (d M m)
  have hn := Comodule.matrixCoefficient_map (c N) ψ (d N n)
  have h := (E.transportedTensorCoaction ω θ).coefficient_naturality (c M) (c N) φ ψ
    (d M m) (d N n)
  rw [hc] at hm hn
  rw [hc, hc] at h
  rw [hm, hn, h, hF, transportedTensorCoaction_coefficient]

/-- A coalgebra map which multiplies the coefficients of `E X` and `E Y` to those of `E (X ⊗ Y)` is
the coalgebra map recovered from the transported tensor coaction. -/
theorem transportedTensorCoaction_coalgHom_unique (F : B ⊗[k] B →ₗc[k] B)
    (hF : ∀ (X Y : C) (φ : Module.Dual k (E.functor.obj X)) (ψ : Module.Dual k (E.functor.obj Y))
      (m : E.functor.obj X) (n : E.functor.obj Y),
      F (Comodule.matrixCoefficient (C := B) φ m ⊗ₜ[k] Comodule.matrixCoefficient (C := B) ψ n) =
        Comodule.matrixCoefficient (C := B)
          ((TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)).comp
            (E.functor.fiberTensorEquiv ω θ X Y).symm.toLinearMap)
          (E.functor.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n))) :
    F = (E.transportedTensorCoaction ω θ).coalgHom :=
  CoalgHom.linearMapOfClass_injective <|
    (E.transportedTensorCoaction_linearMap_unique ω θ F.toLinearMap hF).trans
      (TensorCoaction.coalgHom_toLinearMap _).symm

/-- The tensor product of finite comodules transported across `E` is the external tensor product
followed by corestriction along the recovered coalgebra map `B ⊗ B → B`. -/
noncomputable def transportedTensorIso :
    E.inverse.prod E.inverse ⋙ tensor C ⋙ E.functor ≅
      FGComoduleCat.externalTensorBifunctor.{u, u, u, u} k B B ⋙
        FGComoduleCat.corestrict (E.transportedTensorCoaction ω θ).coalgHom :=
  (TensorCoaction.ofBifunctorIso (E.inverse.prod E.inverse ⋙ tensor C ⋙ E.functor)
    (E.transportedTensorEquiv ω θ) (E.map_transportedTensorEquiv ω θ)).symm ≪≫
    TensorCoaction.bifunctorIso (by rw [transportedTensorCoaction])

/-- On underlying spaces, the comparison of the transported tensor product with the corestricted
external tensor product is the inverse of the transported identification. -/
@[simp]
theorem transportedTensorIso_hom_app_toLinearMap
    (P : FGComoduleCat.{u, u, u} k B × FGComoduleCat.{u, u, u} k B) :
    ((E.transportedTensorIso ω θ).hom.app P).hom.toLinearMap =
      (E.transportedTensorEquiv ω θ P.1 P.2).symm.toLinearMap := by
  rw [transportedTensorIso, Iso.trans_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, ComoduleCat.toLinearMap_comp, Iso.symm_hom,
    TensorCoaction.bifunctorIso_hom_app_toLinearMap,
    TensorCoaction.ofBifunctorIso_inv_app_toLinearMap]
  -- The identity is between two bundlings of the same space `P.1 ⊗ P.2`.
  exact LinearMap.id_comp _

/-- On underlying spaces, the inverse comparison is the transported identification. -/
@[simp]
theorem transportedTensorIso_inv_app_toLinearMap
    (P : FGComoduleCat.{u, u, u} k B × FGComoduleCat.{u, u, u} k B) :
    ((E.transportedTensorIso ω θ).inv.app P).hom.toLinearMap =
      (E.transportedTensorEquiv ω θ P.1 P.2).toLinearMap := by
  rw [transportedTensorIso, Iso.trans_inv, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, ComoduleCat.toLinearMap_comp, Iso.symm_inv,
    TensorCoaction.bifunctorIso_inv_app_toLinearMap,
    TensorCoaction.ofBifunctorIso_hom_app_toLinearMap]
  -- The identity is between two bundlings of the same space `P.1 ⊗ P.2`.
  exact LinearMap.comp_id _

end CategoryTheory.Equivalence

namespace CategoryTheory.Equivalence

variable {k : Type u} [Field k] {B : Type u} [Ring B] [Bialgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C]
variable (E : C ≌ FGComoduleCat.{u, u, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Monoidal]
variable (θ : E.functor ⋙ forget₂ (FGComoduleCat.{u, u, u} k B) (SemimoduleCat.{u} k) ≅ ω)

/-- If `B` is already a bialgebra and the marked tensor comparisons are colinear for its diagonal
tensor coactions, the map recovered from the transported tensor coaction is the multiplication
of `B`. -/
theorem transportedTensorCoaction_linearMap_eq_mul'
    (h : E.functor.MarkedTensorColinear ω θ) :
    (E.transportedTensorCoaction ω θ).linearMap = LinearMap.mul' k B := by
  refine (E.transportedTensorCoaction_linearMap_unique ω θ _ fun X Y φ ψ m n => ?_).symm
  have hc := (Functor.markedTensorColinear_iff _ _ _).mp h X Y
  rw [Functor.markedTensorIso_hom_hom] at hc
  let e : Comodule.Hom k B (E.functor.obj X ⊗[k] E.functor.obj Y) (E.functor.obj (X ⊗ Y)) :=
    ⟨(E.functor.fiberTensorEquiv ω θ X Y).toLinearMap, hc⟩
  have h' := Comodule.matrixCoefficient_map e
    ((TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)).comp
      (E.functor.fiberTensorEquiv ω θ X Y).symm.toLinearMap) (m ⊗ₜ[k] n)
  rw [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id,
    Comodule.matrixCoefficient_tensor] at h'
  exact h'.symm

end CategoryTheory.Equivalence
