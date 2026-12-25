/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of relative Hopf modules as a symmetric monoidal functor

Let `H` be a commutative bialgebra over a commutative semiring `R`, and let `A → A'` be a
homomorphism of `H`-comodule algebras with `A` commutative. Each relative Hopf module `X` over `A`
gives the relative Hopf module `A' ⊗[A] X` over `A'` with the diagonal coaction. This file shows
that `X ↦ A' ⊗[A] X` is an `R`-linear functor. If `A'` is also commutative, the functor is
symmetric monoidal. It is compatible with the identity of `A` and with composites `A → A' → A''`
for a commutative `A'`.

If `R` is a commutative ring and `A'` is commutative, then `G = Spec H` is an affine monoid scheme,
and this functor is the algebraic form of the pullback of `G`-equivariant quasi-coherent sheaves
along the `G`-equivariant morphism `Spec A' → Spec A`.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.baseChange`: the functor `X ↦ A' ⊗[A] X`.
* `TauCeti.RelativeHopfModuleCat.baseChangeMonoidal`: the functor is monoidal if `A'` is
  commutative.
* `TauCeti.RelativeHopfModuleCat.baseChangeBraided`: the functor is braided if `A'` is commutative.
* `TauCeti.RelativeHopfModuleCat.baseChangeId`: base change along the identity of `A` is isomorphic
  to the identity functor, as a monoidal functor.
* `TauCeti.RelativeHopfModuleCat.baseChangeComp`: for a commutative `A'`, base change along
  `A → A'` and then along `A' → A''` is isomorphic to base change along `A → A''`. If `A''` is also
  commutative, this is an isomorphism of monoidal functors.

## Implementation notes

The homomorphism `A → A'` is the structure map of an algebra. It commutes with the coactions if and
only if `A'` is a relative Hopf module over `A`, so this is the form of the hypothesis.

As in `TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal`, the lemmas on the underlying linear
maps are not simp lemmas. The lemmas on elements are `simp↓` lemmas, and their pure tensors are not
indexed.

## References

The monoidal structure follows the `Monoidal` instance on `ModuleCat.extendScalars` in
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction`. The isomorphisms `baseChangeId` and
`baseChangeComp` are the analogues of `ModuleCat.extendScalarsId` and `ModuleCat.extendScalarsComp`
in `Mathlib.Algebra.Category.ModuleCat.ChangeOfRings`.

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd edition, 1994, Chapter 1, §3.
* M. Takeuchi, *Relative Hopf modules: equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe w u v t t' t''

namespace TauCeti.RelativeHopfModuleCat

open Comodule (coact)
open IsRelativeHopfModule

-- The diagonal coaction is not a global instance; see `TauCeti.IsRelativeHopfModule.baseTensor`.
attribute [local instance] baseTensor isRelativeHopfModule_baseTensor
  isRelativeHopfModule_baseChange

section Functor

variable {R : Type u} {H : Type v} (A : Type t) (A' : Type t') [CommSemiring R] [CommSemiring H]
  [Bialgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [Ring A'] [Algebra R A']
  [ComoduleAlgebra R H A'] [Algebra A A'] [IsScalarTower R A A'] [IsRelativeHopfModule R H A A']

/-- The base change of the linear map of a morphism commutes with the diagonal coactions. -/
private theorem coact_baseChange_apply {X Y : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ Y)
    (z : A' ⊗[A] X) :
    coact (R := R) (C := H) (f.hom.baseChange A' z) =
      ((f.hom.baseChange A').restrictScalars R).rTensor H (coact z) := by
  have h : (baseTensorMap LinearMap.id f.hom (Comodule.Hom.id R H A') (Hom.toComoduleHom f)
      (LinearMap.ext fun _ ↦ by simp) (Hom.toComoduleHom_toLinearMap f)).toLinearMap =
      (f.hom.baseChange A').restrictScalars R :=
    (baseTensorMap_toLinearMap ..).trans <| LinearMap.ext fun z ↦
      (congrFun (LinearMap.baseChange_eq_lTensor (A := A') f.hom) z).symm
  exact Comodule.Hom.coact_apply_of_toLinearMap_eq _ h z

/-- The functor that sends a relative Hopf module `X` over `A` to the relative Hopf module
`A' ⊗[A] X` over `A'` with the diagonal coaction. -/
-- Exposed: the structure maps in this file need that `(baseChange A A').obj X` unfolds to
-- `A' ⊗[A] X`.
@[expose]
noncomputable def baseChange :
    RelativeHopfModuleCat.{w} R H A ⥤ RelativeHopfModuleCat.{max t' w} R H A' where
  obj X := of R H A' (A' ⊗[A] X)
  -- `coact_baseChange_apply` is private, so this exposed definition can use it only inside `by`.
  map f := ofHom (f.hom.baseChange A') (by exact coact_baseChange_apply A A' f)
  map_id _ := hom_ext (LinearMap.baseChange_id ..)
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp ..)

-- The lemmas below on the underlying linear maps are not simp lemmas; the ones on elements are.
-- After a rewrite of the underlying linear map alone, `simp` cannot evaluate it on pure tensors.

/-- The base change of `X` is `A' ⊗[A] X` with the diagonal coaction. -/
theorem baseChange_obj (X : RelativeHopfModuleCat.{w} R H A) :
    (baseChange A A').obj X = of R H A' (A' ⊗[A] X) :=
  (rfl)

/-- The coaction on the base change of `X` is the diagonal coaction. -/
theorem baseChange_obj_coact (X : RelativeHopfModuleCat.{w} R H A) :
    coact (R := R) (C := H) (M := ↑((baseChange A A').obj X)) = baseTensorCoact R H A A' X :=
  (rfl)

/-- The coaction on the base change of `X`, on elements. -/
@[simp↓]
theorem baseChange_obj_coact_apply (X : RelativeHopfModuleCat.{w} R H A) (z : A' ⊗[A] X) :
    coact (R := R) (C := H) (M := ↑((baseChange A A').obj X)) z = baseTensorCoact R H A A' X z :=
  (rfl)

/-- The linear map under `(baseChange A A').map f` is the base change of `f`. -/
theorem baseChange_map_hom {X Y : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ Y) :
    ((baseChange A A').map f).hom = f.hom.baseChange A' :=
  (rfl)

/-- The base change of `f` acts on the second factor of a pure tensor. -/
@[simp↓]
theorem baseChange_map_tmul {X Y : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ Y) (a : A') (x : X) :
    ((baseChange A A').map f).hom (no_index (a ⊗ₜ[A] x)) = a ⊗ₜ[A] f.hom x :=
  LinearMap.baseChange_tmul ..

/-- The functor `baseChange A A'` is additive. -/
instance : (baseChange.{w} (R := R) (H := H) A A').Additive where
  map_add {_ _} f g := hom_ext (LinearMap.baseChange_add f.hom g.hom)

/-- The functor `baseChange A A'` is `R`-linear. -/
instance : (baseChange.{w} (R := R) (H := H) A A').Linear R where
  map_smul {_ _} f c := hom_ext <| by
    have h : (c • f.hom).baseChange A' = c • f.hom.baseChange A' :=
      TensorProduct.AlgebraTensorModule.ext fun a x ↦ TensorProduct.tmul_smul c a (f.hom x)
    rw [hom_smul, baseChange_map_hom, baseChange_map_hom, hom_smul]
    exact h

end Functor

section Comparison

/-! ### Identities and composites -/

variable {R : Type u} {H : Type v} (A : Type t) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The component of `baseChangeId` at `X`. -/
private noncomputable def baseChangeIdApp (X : RelativeHopfModuleCat.{max t w} R H A) :
    (baseChange A A).obj X ≅ X :=
  isoMk (R := R) (H := H) (M := A ⊗[A] X) (N := X) (TensorProduct.lid A X) <|
    (baseTensorLid R H A X).coact_apply_of_toLinearMap_eq baseTensorLid_toLinearMap

private theorem baseChangeIdApp_hom_hom (X : RelativeHopfModuleCat.{max t w} R H A) :
    (baseChangeIdApp.{w} A X).hom.hom = (TensorProduct.lid A X).toLinearMap :=
  isoMk_hom_hom (R := R) (H := H) (M := A ⊗[A] X) (N := X) _ _

/-- Base change along the identity of `A` is isomorphic to the identity functor. -/
noncomputable def baseChangeId : baseChange.{max t w} (R := R) (H := H) A A ≅
    𝟭 (RelativeHopfModuleCat.{max t w} R H A) :=
  NatIso.ofComponents (baseChangeIdApp.{w} A) fun {X Y} f ↦ by
    refine hom_ext ?_
    have h : (TensorProduct.lid A Y).toLinearMap ∘ₗ f.hom.baseChange A =
        f.hom ∘ₗ (TensorProduct.lid A X).toLinearMap :=
      TensorProduct.ext' fun a x ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
          TensorProduct.lid_tmul, map_smul]
    rw [hom_comp, hom_comp, baseChange_map_hom, baseChangeIdApp_hom_hom, baseChangeIdApp_hom_hom,
      Functor.id_map]
    exact h

section

variable (X : RelativeHopfModuleCat.{max t w} R H A)

/-- The linear map under a component of `baseChangeId` is the left unitor of `A`-modules. -/
theorem baseChangeId_hom_app_hom :
    ((baseChangeId.{w} A).hom.app X).hom = (TensorProduct.lid A X).toLinearMap :=
  baseChangeIdApp_hom_hom.{w} A X

/-- The linear map under a component of the inverse of `baseChangeId` is the inverse left unitor of
`A`-modules. -/
theorem baseChangeId_inv_app_hom :
    ((baseChangeId.{w} A).inv.app X).hom = (TensorProduct.lid A X).symm.toLinearMap :=
  isoMk_inv_hom (R := R) (H := H) (M := A ⊗[A] X) (N := X) _ _

variable {X}

/-- The isomorphism `baseChangeId` is the action of `A`. -/
@[simp↓]
theorem baseChangeId_hom_app_tmul (a : A) (x : X) :
    ((baseChangeId.{w} A).hom.app X).hom (no_index (a ⊗ₜ[A] x)) = a • x :=
  (LinearMap.congr_fun (baseChangeId_hom_app_hom.{w} A X) _).trans (TensorProduct.lid_tmul x a)

/-- The inverse of `baseChangeId` inserts the unit of `A`. -/
@[simp↓]
theorem baseChangeId_inv_app_apply (x : X) :
    ((baseChangeId.{w} A).inv.app X).hom x = (1 : A) ⊗ₜ[A] x :=
  (LinearMap.congr_fun (baseChangeId_inv_app_hom.{w} A X) x).trans (TensorProduct.lid_symm_apply x)

end

variable (A' : Type t') [CommRing A'] [Algebra R A'] [ComoduleAlgebra R H A'] [Algebra A A']
  [IsScalarTower R A A'] [IsRelativeHopfModule R H A A'] (A'' : Type t'') [Ring A''] [Algebra R A'']
  [ComoduleAlgebra R H A''] [Algebra A A''] [IsScalarTower R A A''] [IsRelativeHopfModule R H A A'']
  [Algebra A' A''] [IsScalarTower R A' A''] [IsRelativeHopfModule R H A' A'']
  [IsScalarTower A A' A'']

/-- The cancellation `A'' ⊗[A'] (A' ⊗[A] X) → A'' ⊗[A] X` commutes with the diagonal coactions. -/
private theorem coact_cancelBaseChange_apply (X : RelativeHopfModuleCat.{max t' w} R H A)
    (z : A'' ⊗[A'] (A' ⊗[A] X)) :
    coact (R := R) (C := H) (cancelBaseChange A A' A'' A'' X z) =
      ((cancelBaseChange A A' A'' A'' X).toLinearMap.restrictScalars R).rTensor H (coact z) := by
  -- The two sides differ only in the ring over which `cancelBaseChange` is linear.
  have h : (baseTensorCancelBaseChange R H A A'' X A').toLinearMap =
      (cancelBaseChange A A' A'' A'' X).toLinearMap.restrictScalars R := by
    refine (baseTensorCancelBaseChange_toLinearMap ..).trans <| LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul a y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [TensorProduct.tmul_add, map_add, map_add, hy, hz]
      | tmul b x => rfl
  exact Comodule.Hom.coact_apply_of_toLinearMap_eq _ h z

/-- The component of `baseChangeComp` at `X`. -/
private noncomputable def baseChangeCompApp (X : RelativeHopfModuleCat.{max t' w} R H A) :
    (baseChange A' A'').obj ((baseChange A A').obj X) ≅ (baseChange A A'').obj X :=
  isoMk (R := R) (H := H) (M := A'' ⊗[A'] (baseChange A A').obj X)
    (N := A'' ⊗[A] X)
    (cancelBaseChange A A' A'' A'' X) (coact_cancelBaseChange_apply A A' A'' X)

private theorem baseChangeCompApp_hom_hom (X : RelativeHopfModuleCat.{max t' w} R H A) :
    (baseChangeCompApp A A' A'' X).hom.hom = (cancelBaseChange A A' A'' A'' X).toLinearMap :=
  isoMk_hom_hom (R := R) (H := H)
    (M := A'' ⊗[A'] (baseChange A A').obj X)
    (N := A'' ⊗[A] X) _ _

/-- Base change along `A → A'` and then along `A' → A''` is isomorphic to base change along
`A → A''`. -/
noncomputable def baseChangeComp :
    baseChange.{max t' w} (R := R) (H := H) A A' ⋙ baseChange.{max t' w} A' A'' ≅
      baseChange.{max t' w} A A'' :=
  NatIso.ofComponents (baseChangeCompApp.{w} A A' A'') fun {X Y} f ↦ by
    refine hom_ext ?_
    have h : (cancelBaseChange A A' A'' A'' Y).toLinearMap ∘ₗ
          (f.hom.baseChange A').baseChange A'' =
        f.hom.baseChange A'' ∘ₗ (cancelBaseChange A A' A'' A'' X).toLinearMap := by
      rw [← lTensor_eq_baseChange, ← lTensor_eq_baseChange, ← lTensor_eq_baseChange]
      exact (lTensor_comp_cancelBaseChange A A' A'' f.hom).symm
    rw [hom_comp, hom_comp, Functor.comp_map, baseChange_map_hom, baseChange_map_hom,
      baseChange_map_hom, baseChangeCompApp_hom_hom, baseChangeCompApp_hom_hom]
    exact h

section

variable (X : RelativeHopfModuleCat.{max t' w} R H A)

/-- The linear map under a component of `baseChangeComp` is `cancelBaseChange`. -/
theorem baseChangeComp_hom_app_hom :
    ((baseChangeComp.{w} A A' A'').hom.app X).hom =
      (cancelBaseChange A A' A'' A'' X).toLinearMap :=
  baseChangeCompApp_hom_hom.{w} A A' A'' X

/-- The linear map under a component of the inverse of `baseChangeComp` is the inverse of
`cancelBaseChange`. -/
theorem baseChangeComp_inv_app_hom :
    ((baseChangeComp.{w} A A' A'').inv.app X).hom =
      (cancelBaseChange A A' A'' A'' X).symm.toLinearMap :=
  isoMk_inv_hom (R := R) (H := H) (M := A'' ⊗[A'] (baseChange A A').obj X) (N := A'' ⊗[A] X) _ _

variable {X}

/-- The isomorphism `baseChangeComp` on pure tensors. -/
@[simp↓]
theorem baseChangeComp_hom_app_tmul (a : A'') (b : A') (x : X) :
    ((baseChangeComp.{w} A A' A'').hom.app X).hom (no_index (a ⊗ₜ[A'] (b ⊗ₜ[A] x))) =
      (b • a) ⊗ₜ[A] x :=
  (LinearMap.congr_fun (baseChangeComp_hom_app_hom.{w} A A' A'' X) _).trans
    (cancelBaseChange_tmul ..)

/-- The inverse of `baseChangeComp` inserts the unit of `A'`. -/
@[simp↓]
theorem baseChangeComp_inv_app_tmul (a : A'') (x : X) :
    ((baseChangeComp.{w} A A' A'').inv.app X).hom (no_index (a ⊗ₜ[A] x)) =
      a ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] x) :=
  (LinearMap.congr_fun (baseChangeComp_inv_app_hom.{w} A A' A'' X) _).trans
    (cancelBaseChange_symm_tmul ..)

end

end Comparison

section Monoidal

-- The unit of the monoidal category is `A` itself, so `A` and the modules are in one universe.
variable {R : Type u} {H : Type v} (A A' : Type w) [CommSemiring R] [CommSemiring H]
  [Bialgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [CommRing A'] [Algebra R A']
  [ComoduleAlgebra R H A'] [Algebra A A'] [IsScalarTower R A A'] [IsRelativeHopfModule R H A A']

/-- The right unitor over `A'` has the function of the right unitor over `A`. -/
private theorem baseTensorRid_toLinearMap_eq : (baseTensorRid R H A A').toLinearMap =
    (TensorProduct.AlgebraTensorModule.rid A A' A').toLinearMap.restrictScalars R :=
  baseTensorRid_toLinearMap.trans <| LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul a b => rfl

/-- The isomorphism `A' ≅ A' ⊗[A] A`. -/
noncomputable def baseChangeUnitIso :
    𝟙_ (RelativeHopfModuleCat.{w} R H A') ≅ (baseChange A A').obj (𝟙_ _) :=
  (isoMk (R := R) (H := H) (M := A' ⊗[A] A) (N := A')
    (TensorProduct.AlgebraTensorModule.rid A A' A') <|
      (baseTensorRid R H A A').coact_apply_of_toLinearMap_eq
        (baseTensorRid_toLinearMap_eq A A')).symm

/-- The comparison `(A' ⊗[A] X) ⊗[A'] (A' ⊗[A] Y) → A' ⊗[A] (X ⊗[A] Y)` commutes with the diagonal
coactions. -/
private theorem coact_distribBaseChange_symm_apply (X Y : RelativeHopfModuleCat.{w} R H A)
    (z : (A' ⊗[A] X) ⊗[A'] (A' ⊗[A] Y)) :
    coact (R := R) (C := H) ((distribBaseChange A A' X Y).symm z) =
      ((distribBaseChange A A' X Y).symm.toLinearMap.restrictScalars R).rTensor H (coact z) :=
  Comodule.Hom.coact_apply_of_toLinearMap_eq
    ((baseTensorAssoc R H A A' X Y).comp
      (baseTensorCancelBaseChange R H A (A' ⊗[A] X) Y A'))
    -- `distribBaseChange` is defined as the inverse of this composite.
    (by
      rw [Comodule.Hom.comp_toLinearMap, baseTensorAssoc_toLinearMap,
        baseTensorCancelBaseChange_toLinearMap]) z

/-- The isomorphism `(A' ⊗[A] X) ⊗[A'] (A' ⊗[A] Y) ≅ A' ⊗[A] (X ⊗[A] Y)`. -/
noncomputable def baseChangeTensorIso (X Y : RelativeHopfModuleCat.{w} R H A) :
    (baseChange A A').obj X ⊗ (baseChange A A').obj Y ≅ (baseChange A A').obj (X ⊗ Y) :=
  isoMk (R := R) (H := H) (M := ((baseChange A A').obj X ⊗ (baseChange A A').obj Y).carrier)
    (N := A' ⊗[A] (X ⊗ Y : RelativeHopfModuleCat.{w} R H A))
    (distribBaseChange A A' X Y).symm (coact_distribBaseChange_symm_apply A A' X Y)

/-- The linear map under `baseChangeUnitIso` is the inverse right unitor. -/
theorem baseChangeUnitIso_hom_hom : (baseChangeUnitIso (R := R) (H := H) A A').hom.hom =
    (TensorProduct.AlgebraTensorModule.rid A A' A').symm.toLinearMap :=
  isoMk_inv_hom (R := R) (H := H) (M := A' ⊗[A] A) (N := A') _ _

/-- The linear map under the inverse of `baseChangeUnitIso` is the right unitor. -/
theorem baseChangeUnitIso_inv_hom : (baseChangeUnitIso (R := R) (H := H) A A').inv.hom =
    (TensorProduct.AlgebraTensorModule.rid A A' A').toLinearMap :=
  isoMk_hom_hom (R := R) (H := H) (M := A' ⊗[A] A) (N := A') _ _

/-- The isomorphism `baseChangeUnitIso` inserts the unit of `A`. -/
@[simp↓]
theorem baseChangeUnitIso_hom_apply (a : A') :
    (baseChangeUnitIso (R := R) (H := H) A A').hom.hom a = a ⊗ₜ[A] (1 : A) :=
  (LinearMap.congr_fun (baseChangeUnitIso_hom_hom A A') a).trans (rid_symm_apply ..)

/-- The inverse of `baseChangeUnitIso` is the action of `A` on `A'`. -/
@[simp↓]
theorem baseChangeUnitIso_inv_tmul (a : A') (b : A) :
    (baseChangeUnitIso (R := R) (H := H) A A').inv.hom (no_index (a ⊗ₜ[A] b)) = b • a :=
  (LinearMap.congr_fun (baseChangeUnitIso_inv_hom A A') _).trans (rid_tmul ..)

/-- The linear map under `baseChangeTensorIso` is the inverse of `distribBaseChange`. -/
theorem baseChangeTensorIso_hom_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (baseChangeTensorIso A A' X Y).hom.hom = (distribBaseChange A A' X Y).symm.toLinearMap :=
  isoMk_hom_hom (R := R) (H := H)
    (M := ((baseChange A A').obj X ⊗ (baseChange A A').obj Y).carrier)
    (N := A' ⊗[A] (X ⊗ Y : RelativeHopfModuleCat.{w} R H A)) _ _

/-- The linear map under the inverse of `baseChangeTensorIso` is `distribBaseChange`. -/
theorem baseChangeTensorIso_inv_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (baseChangeTensorIso A A' X Y).inv.hom = (distribBaseChange A A' X Y).toLinearMap :=
  isoMk_inv_hom (R := R) (H := H)
    (M := ((baseChange A A').obj X ⊗ (baseChange A A').obj Y).carrier)
    (N := A' ⊗[A] (X ⊗ Y : RelativeHopfModuleCat.{w} R H A)) _ _

/-- The isomorphism `baseChangeTensorIso` multiplies the factors in `A'`. -/
@[simp↓]
theorem baseChangeTensorIso_hom_tmul {X Y : RelativeHopfModuleCat.{w} R H A} (a b : A') (x : X)
    (y : Y) : (baseChangeTensorIso A A' X Y).hom.hom
      (no_index ((a ⊗ₜ[A] x) ⊗ₜ[A'] (b ⊗ₜ[A] y))) = (a * b) ⊗ₜ[A] (x ⊗ₜ[A] y) :=
  (LinearMap.congr_fun (baseChangeTensorIso_hom_hom A A' X Y) _).trans
    (distribBaseChange_symm_tmul ..)

/-- The inverse of `baseChangeTensorIso` puts the coefficient into the first factor. -/
@[simp↓]
theorem baseChangeTensorIso_inv_tmul {X Y : RelativeHopfModuleCat.{w} R H A} (a : A') (x : X)
    (y : Y) : (baseChangeTensorIso A A' X Y).inv.hom (no_index (a ⊗ₜ[A] (x ⊗ₜ[A] y))) =
      (a ⊗ₜ[A] x) ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] y) :=
  (LinearMap.congr_fun (baseChangeTensorIso_inv_hom A A' X Y) _).trans (distribBaseChange_tmul ..)

/-- The functor `X ↦ A' ⊗[A] X` is monoidal. -/
noncomputable instance baseChangeMonoidal :
    (baseChange.{w} (R := R) (H := H) A A').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := baseChangeUnitIso A A'
      μIso := baseChangeTensorIso A A'
      μIso_hom_natural_left {X X'} f Y := by
        refine hom_ext ?_
        have h := distribBaseChange_symm_comp_map_baseChange (A := A') (M := X) (N := Y)
          (P := X') (Q := Y) f.hom LinearMap.id
        rw [LinearMap.baseChange_id] at h
        simp only [hom_comp, whiskerRight_hom, baseChange_map_hom, baseChangeTensorIso_hom_hom,
          LinearMap.rTensor_def]
        exact h
      μIso_hom_natural_right {Y Y'} X f := by
        refine hom_ext ?_
        have h := distribBaseChange_symm_comp_map_baseChange (A := A') (M := X) (N := Y)
          (P := X) (Q := Y') LinearMap.id f.hom
        rw [LinearMap.baseChange_id] at h
        simp only [hom_comp, whiskerLeft_hom, baseChange_map_hom, baseChangeTensorIso_hom_hom,
          LinearMap.lTensor_def]
        exact h
      associativity X Y Z := by
        refine hom_ext ?_
        simp only [hom_comp, whiskerRight_hom, whiskerLeft_hom, associator_hom_hom,
          baseChange_map_hom, baseChangeTensorIso_hom_hom]
        exact TensorProduct.ext_threefold fun x y z ↦
          baseChange_assoc_distribBaseChange_symm_tmul (R := A) (A := A') (M := X) (N := Y)
            (P := Z) x y z
      left_unitality X := by
        refine hom_ext ?_
        have h (x : A' ⊗[A] X) : TensorProduct.lid A' (A' ⊗[A] X) ((1 : A') ⊗ₜ[A'] x) =
            (TensorProduct.lid A X).toLinearMap.baseChange A' ((distribBaseChange A A' A X).symm
              ((TensorProduct.AlgebraTensorModule.rid A A' A').symm 1 ⊗ₜ[A'] x)) := by
          rw [TensorProduct.lid_tmul, one_smul, rid_symm_apply,
            baseChange_lid_distribBaseChange_symm_one_tmul]
        simp only [hom_comp, whiskerRight_hom, leftUnitor_hom_hom, baseChange_map_hom,
          baseChangeUnitIso_hom_hom, baseChangeTensorIso_hom_hom]
        -- `h` is the equation at `1 ⊗ x`; the composites of linear maps compute by definition.
        exact TensorProduct.ext <| LinearMap.ext_ring <| LinearMap.ext h
      right_unitality X := by
        refine hom_ext ?_
        have h (x : A' ⊗[A] X) : TensorProduct.rid A' (A' ⊗[A] X) (x ⊗ₜ[A'] (1 : A')) =
            (TensorProduct.rid A X).toLinearMap.baseChange A' ((distribBaseChange A A' X A).symm
              (x ⊗ₜ[A'] (TensorProduct.AlgebraTensorModule.rid A A' A').symm 1)) := by
          rw [TensorProduct.rid_tmul, one_smul, rid_symm_apply,
            baseChange_rid_distribBaseChange_symm_tmul_one]
        simp only [hom_comp, whiskerLeft_hom, rightUnitor_hom_hom, baseChange_map_hom,
          baseChangeUnitIso_hom_hom, baseChangeTensorIso_hom_hom]
        -- `h` is the equation at `x ⊗ 1`; the composites of linear maps compute by definition.
        exact TensorProduct.ext <| LinearMap.ext fun x ↦ LinearMap.ext_ring (h x) }

/-- The unit comparison of `baseChange A A'` is the inverse right unitor. -/
theorem baseChange_ε_hom :
    (Functor.LaxMonoidal.ε (baseChange.{w} (R := R) (H := H) A A')).hom =
      (TensorProduct.AlgebraTensorModule.rid A A' A').symm.toLinearMap :=
  baseChangeUnitIso_hom_hom A A'

/-- The tensor comparison of `baseChange A A'` is the inverse of `distribBaseChange`. -/
theorem baseChange_μ_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (Functor.LaxMonoidal.μ (baseChange A A') X Y).hom =
      (distribBaseChange A A' X Y).symm.toLinearMap :=
  baseChangeTensorIso_hom_hom A A' X Y

/-- The inverse unit comparison of `baseChange A A'` is the right unitor. -/
theorem baseChange_η_hom :
    (Functor.OplaxMonoidal.η (baseChange.{w} (R := R) (H := H) A A')).hom =
      (TensorProduct.AlgebraTensorModule.rid A A' A').toLinearMap :=
  baseChangeUnitIso_inv_hom A A'

/-- The inverse tensor comparison of `baseChange A A'` is `distribBaseChange`. -/
theorem baseChange_δ_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (Functor.OplaxMonoidal.δ (baseChange A A') X Y).hom =
      (distribBaseChange A A' X Y).toLinearMap :=
  baseChangeTensorIso_inv_hom A A' X Y

/-- The unit comparison inserts the unit of `A`. -/
@[simp↓]
theorem baseChange_ε_apply (a : A') :
    (Functor.LaxMonoidal.ε (baseChange.{w} (R := R) (H := H) A A')).hom a = a ⊗ₜ[A] (1 : A) :=
  baseChangeUnitIso_hom_apply A A' a

/-- The inverse unit comparison is the action of `A` on `A'`. -/
@[simp↓]
theorem baseChange_η_tmul (a : A') (b : A) :
    (Functor.OplaxMonoidal.η (baseChange.{w} (R := R) (H := H) A A')).hom
      (no_index (a ⊗ₜ[A] b)) = b • a :=
  baseChangeUnitIso_inv_tmul A A' a b

/-- The tensor comparison multiplies the factors in `A'`. -/
@[simp↓]
theorem baseChange_μ_tmul {X Y : RelativeHopfModuleCat.{w} R H A} (a b : A') (x : X) (y : Y) :
    (Functor.LaxMonoidal.μ (baseChange A A') X Y).hom
      (no_index ((a ⊗ₜ[A] x) ⊗ₜ[A'] (b ⊗ₜ[A] y))) = (a * b) ⊗ₜ[A] (x ⊗ₜ[A] y) :=
  baseChangeTensorIso_hom_tmul A A' a b x y

/-- The inverse tensor comparison puts the coefficient into the first factor. -/
@[simp↓]
theorem baseChange_δ_tmul {X Y : RelativeHopfModuleCat.{w} R H A} (a : A') (x : X) (y : Y) :
    (Functor.OplaxMonoidal.δ (baseChange A A') X Y).hom (no_index (a ⊗ₜ[A] (x ⊗ₜ[A] y))) =
      (a ⊗ₜ[A] x) ⊗ₜ[A'] ((1 : A') ⊗ₜ[A] y) :=
  baseChangeTensorIso_inv_tmul A A' a x y

/-- The functor `X ↦ A' ⊗[A] X` is braided. -/
noncomputable instance baseChangeBraided :
    (baseChange.{w} (R := R) (H := H) A A').Braided where
  braided X Y := by
    refine hom_ext ?_
    rw [hom_comp, hom_comp, braiding_hom_hom, baseChange_μ_hom, baseChange_μ_hom,
      baseChange_map_hom, braiding_hom_hom]
    exact TensorProduct.ext' fun x y ↦
      baseChange_comm_distribBaseChange_symm_tmul (R := A) (A := A') (M := X) (N := Y) x y

/-! ### Identities and composites as monoidal functors -/

/-- The isomorphism `baseChangeId` is monoidal. -/
instance : NatTrans.IsMonoidal (baseChangeId.{w} (R := R) (H := H) A).hom where
  unit := by
    refine hom_ext ?_
    have h (a : A) : TensorProduct.lid A A ((TensorProduct.AlgebraTensorModule.rid A A A).symm a) =
        a := by
      simp only [rid_symm_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
    rw [hom_comp, baseChange_ε_hom, baseChangeId_hom_app_hom, Functor.LaxMonoidal.id_ε, hom_id]
    exact LinearMap.ext h
  tensor X Y := by
    refine hom_ext ?_
    simp only [hom_comp, tensorHom_hom, baseChange_μ_hom, baseChangeId_hom_app_hom]
    exact TensorProduct.ext' fun x y ↦
      lid_distribBaseChange_symm_tmul (R := A) (M := X) (N := Y) x y

/-- The isomorphism `baseChangeComp` is monoidal. -/
instance (A'' : Type w) [CommRing A''] [Algebra R A''] [ComoduleAlgebra R H A''] [Algebra A A'']
    [IsScalarTower R A A''] [IsRelativeHopfModule R H A A''] [Algebra A' A'']
    [IsScalarTower R A' A''] [IsRelativeHopfModule R H A' A''] [IsScalarTower A A' A''] :
    NatTrans.IsMonoidal (baseChangeComp.{w} (R := R) (H := H) A A' A'').hom where
  unit := by
    refine hom_ext ?_
    have h (a : A'') : cancelBaseChange A A' A'' A'' A
        ((TensorProduct.AlgebraTensorModule.rid A A' A').symm.toLinearMap.baseChange A''
          ((TensorProduct.AlgebraTensorModule.rid A' A'' A'').symm a)) =
        (TensorProduct.AlgebraTensorModule.rid A A'' A'').symm a := by
      simp only [rid_symm_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
        cancelBaseChange_tmul, one_smul]
    simp only [Functor.LaxMonoidal.comp_ε, hom_comp, baseChange_ε_hom, baseChange_map_hom,
      baseChangeComp_hom_app_hom]
    exact LinearMap.ext h
  tensor X Y := by
    refine hom_ext ?_
    simp only [Functor.LaxMonoidal.comp_μ, hom_comp, tensorHom_hom, baseChange_μ_hom,
      baseChange_map_hom, baseChangeComp_hom_app_hom]
    exact TensorProduct.ext' fun x y ↦
      cancelBaseChange_distribBaseChange_symm_tmul (R := A) (A := A') (B := A'') (M := X) (N := Y)
        x y

end Monoidal

end TauCeti.RelativeHopfModuleCat
