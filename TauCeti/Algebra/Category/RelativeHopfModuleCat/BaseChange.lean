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

Let `A → A'` be a homomorphism of comodule algebras over a commutative bialgebra `H`. Each relative
Hopf module `X` over `A` gives the relative Hopf module `A' ⊗[A] X` over `A'` with the diagonal
coaction. This file shows that `X ↦ A' ⊗[A] X` is a linear symmetric monoidal functor, and that it
is compatible with identities and composites of homomorphisms.

For the affine monoid scheme `G = Spec H`, this functor is the pullback of `G`-equivariant
quasi-coherent sheaves along the `G`-equivariant morphism `Spec A' → Spec A`.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.baseChange`: the functor `X ↦ A' ⊗[A] X`.
* `TauCeti.RelativeHopfModuleCat.baseChangeMonoidal`: the functor is monoidal.
* `TauCeti.RelativeHopfModuleCat.baseChangeBraided`: the functor is braided.
* `TauCeti.RelativeHopfModuleCat.baseChangeId`: base change along the identity of `A` is isomorphic
  to the identity functor, as a monoidal functor.
* `TauCeti.RelativeHopfModuleCat.baseChangeComp`: base change along `A → A'` and then along
  `A' → A''` is isomorphic to base change along `A → A''`, as a monoidal functor.

## Implementation notes

The homomorphism `A → A'` is the structure map of an algebra. It commutes with the coactions if and
only if `A'` is a relative Hopf module over `A`, so this is the form of the hypothesis.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd edition, 1994, Chapter 1, §3.
* M. Takeuchi, *Relative Hopf modules: equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe w u v t t'

namespace TauCeti.RelativeHopfModuleCat

open Comodule (coact)
open IsRelativeHopfModule

-- The diagonal coaction is not a global instance; see `TauCeti.IsRelativeHopfModule.baseTensor`.
attribute [local instance] baseTensor isRelativeHopfModule_baseTensor
  isRelativeHopfModule_baseChange

section Tensor

open TensorProduct (add_tmul tmul_add)

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over the ring `R` itself, the inverse of `distribBaseChange` becomes the identity of
`M ⊗[R] N` after the left unitors. -/
private theorem lid_distribBaseChange_symm_tmul (x : R ⊗[R] M) (y : R ⊗[R] N) :
    TensorProduct.lid R (M ⊗[R] N) ((distribBaseChange R R M N).symm (x ⊗ₜ[R] y)) =
      TensorProduct.lid R M x ⊗ₜ[R] TensorProduct.lid R N y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
    | tmul b n =>
      simp only [distribBaseChange_symm_tmul, TensorProduct.lid_tmul, TensorProduct.smul_tmul_smul]

/-- The inverse of `distribBaseChange` is compatible with scalar extension in two steps: for
`R → A → B`, the inverses for `A → B` and for `R → A` compose to the inverse for `R → B`, along the
cancellations `B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
private theorem cancelBaseChange_distribBaseChange_symm_tmul {B : Type*} [CommSemiring B]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (x : B ⊗[A] (A ⊗[R] M)) (y : B ⊗[A] (A ⊗[R] N)) :
    cancelBaseChange R A B B (M ⊗[R] N) ((distribBaseChange R A M N).symm.toLinearMap.baseChange B
        ((distribBaseChange A B (A ⊗[R] M) (A ⊗[R] N)).symm (x ⊗ₜ[B] y))) =
      (distribBaseChange R B M N).symm
        (cancelBaseChange R A B B M x ⊗ₜ[B] cancelBaseChange R A B B N y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]
  | tmul b x =>
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [tmul_add, add_tmul, map_add, h₁, h₂]
    | tmul a m =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
      | tmul c y =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
        | tmul d n =>
          simp only [distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
            LinearEquiv.coe_toLinearMap, cancelBaseChange_tmul, smul_mul_smul_comm]

end Tensor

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

/-- The linear map under `(baseChange A A').map f` is the base change of `f`. -/
@[simp]
theorem baseChange_map_hom {X Y : RelativeHopfModuleCat.{w} R H A} (f : X ⟶ Y) :
    ((baseChange A A').map f).hom = f.hom.baseChange A' :=
  (rfl)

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

/-- The linear map under `baseChangeUnitIso` is `a ↦ a ⊗ 1`. -/
@[simp]
theorem baseChangeUnitIso_hom_hom : (baseChangeUnitIso (R := R) (H := H) A A').hom.hom =
    (TensorProduct.AlgebraTensorModule.rid A A' A').symm.toLinearMap :=
  isoMk_inv_hom (R := R) (H := H) (M := A' ⊗[A] A) (N := A') _ _

/-- The linear map under `baseChangeTensorIso` is the inverse of `distribBaseChange`. -/
@[simp]
theorem baseChangeTensorIso_hom_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (baseChangeTensorIso A A' X Y).hom.hom = (distribBaseChange A A' X Y).symm.toLinearMap :=
  isoMk_hom_hom (R := R) (H := H)
    (M := ((baseChange A A').obj X ⊗ (baseChange A A').obj Y).carrier)
    (N := A' ⊗[A] (X ⊗ Y : RelativeHopfModuleCat.{w} R H A)) _ _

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
        rw [hom_comp, hom_comp, whiskerRight_hom, baseChangeTensorIso_hom_hom,
          baseChangeTensorIso_hom_hom]
        exact h
      μIso_hom_natural_right {Y Y'} X f := by
        refine hom_ext ?_
        have h := distribBaseChange_symm_comp_map_baseChange (A := A') (M := X) (N := Y)
          (P := X) (Q := Y') LinearMap.id f.hom
        rw [LinearMap.baseChange_id] at h
        rw [hom_comp, hom_comp, whiskerLeft_hom, baseChangeTensorIso_hom_hom,
          baseChangeTensorIso_hom_hom]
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
        simp only [hom_comp, whiskerRight_hom, leftUnitor_hom_hom, baseChange_map_hom,
          baseChangeUnitIso_hom_hom, baseChangeTensorIso_hom_hom]
        exact TensorProduct.ext <| LinearMap.ext_ring <| LinearMap.ext fun x ↦
          (one_smul A' x).trans
            (baseChange_lid_distribBaseChange_symm_one_tmul (R := A) (A := A') (M := X) x).symm
      right_unitality X := by
        refine hom_ext ?_
        simp only [hom_comp, whiskerLeft_hom, rightUnitor_hom_hom, baseChange_map_hom,
          baseChangeUnitIso_hom_hom, baseChangeTensorIso_hom_hom]
        exact TensorProduct.ext <| LinearMap.ext fun x ↦ LinearMap.ext_ring <|
          (one_smul A' x).trans
            (baseChange_rid_distribBaseChange_symm_tmul_one (R := A) (A := A') (M := X) x).symm }

/-- The unit comparison of `baseChange A A'` is `a ↦ a ⊗ 1`. -/
@[simp]
theorem baseChange_ε_hom :
    (Functor.LaxMonoidal.ε (baseChange.{w} (R := R) (H := H) A A')).hom =
      (TensorProduct.AlgebraTensorModule.rid A A' A').symm.toLinearMap :=
  baseChangeUnitIso_hom_hom A A'

/-- The tensor comparison of `baseChange A A'` is the inverse of `distribBaseChange`. -/
@[simp]
theorem baseChange_μ_hom (X Y : RelativeHopfModuleCat.{w} R H A) :
    (Functor.LaxMonoidal.μ (baseChange A A') X Y).hom =
      (distribBaseChange A A' X Y).symm.toLinearMap :=
  baseChangeTensorIso_hom_hom A A' X Y

/-- The functor `X ↦ A' ⊗[A] X` is braided. -/
noncomputable instance baseChangeBraided :
    (baseChange.{w} (R := R) (H := H) A A').Braided where
  braided X Y := by
    refine hom_ext ?_
    rw [hom_comp, hom_comp, braiding_hom_hom, baseChange_μ_hom, baseChange_μ_hom,
      baseChange_map_hom, braiding_hom_hom]
    exact TensorProduct.ext' fun x y ↦
      baseChange_comm_distribBaseChange_symm_tmul (R := A) (A := A') (M := X) (N := Y) x y

/-! ### Identities and composites -/

/-- The component of `baseChangeId` at `X`. -/
private noncomputable def baseChangeIdApp (X : RelativeHopfModuleCat.{w} R H A) :
    (baseChange A A).obj X ≅ X :=
  isoMk (R := R) (H := H) (M := A ⊗[A] X) (N := X) (TensorProduct.lid A X) <|
    (baseTensorLid R H A X).coact_apply_of_toLinearMap_eq baseTensorLid_toLinearMap

private theorem baseChangeIdApp_hom_hom (X : RelativeHopfModuleCat.{w} R H A) :
    (baseChangeIdApp A X).hom.hom = (TensorProduct.lid A X).toLinearMap :=
  isoMk_hom_hom (R := R) (H := H) (M := A ⊗[A] X) (N := X) _ _

/-- Base change along the identity of `A` is isomorphic to the identity functor. -/
noncomputable def baseChangeId :
    baseChange.{w} (R := R) (H := H) A A ≅ 𝟭 (RelativeHopfModuleCat.{w} R H A) :=
  NatIso.ofComponents (baseChangeIdApp A) fun {X Y} f ↦ by
    have h : (TensorProduct.lid A Y).toLinearMap ∘ₗ f.hom.baseChange A =
        f.hom ∘ₗ (TensorProduct.lid A X).toLinearMap :=
      TensorProduct.ext' fun a x ↦ (map_smul f.hom a x).symm
    rw [← baseChangeIdApp_hom_hom, ← baseChangeIdApp_hom_hom] at h
    exact hom_ext h

/-- The linear map under a component of `baseChangeId` is `a ⊗ x ↦ a • x`. -/
@[simp]
theorem baseChangeId_hom_app_hom (X : RelativeHopfModuleCat.{w} R H A) :
    ((baseChangeId A).hom.app X).hom = (TensorProduct.lid A X).toLinearMap :=
  baseChangeIdApp_hom_hom A X

/-- The isomorphism `baseChangeId` is monoidal. -/
instance : NatTrans.IsMonoidal (baseChangeId (R := R) (H := H) A).hom where
  unit := by
    refine hom_ext ?_
    rw [hom_comp, baseChange_ε_hom, baseChangeId_hom_app_hom]
    exact LinearMap.ext fun a ↦ mul_one a
  tensor X Y := by
    refine hom_ext ?_
    simp only [hom_comp, tensorHom_hom, baseChange_μ_hom, baseChangeId_hom_app_hom]
    exact TensorProduct.ext' fun x y ↦
      lid_distribBaseChange_symm_tmul (R := A) (M := X) (N := Y) x y

section Comp

variable (A'' : Type w) [CommRing A''] [Algebra R A''] [ComoduleAlgebra R H A''] [Algebra A A'']
  [IsScalarTower R A A''] [IsRelativeHopfModule R H A A''] [Algebra A' A''] [IsScalarTower R A' A'']
  [IsRelativeHopfModule R H A' A''] [IsScalarTower A A' A'']

/-- The cancellation `A'' ⊗[A'] (A' ⊗[A] X) → A'' ⊗[A] X` commutes with the diagonal coactions. -/
private theorem coact_cancelBaseChange_apply (X : RelativeHopfModuleCat.{w} R H A)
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
private noncomputable def baseChangeCompApp (X : RelativeHopfModuleCat.{w} R H A) :
    (baseChange A' A'').obj ((baseChange A A').obj X) ≅ (baseChange A A'').obj X :=
  isoMk (R := R) (H := H) (M := A'' ⊗[A'] (baseChange A A').obj X)
    (N := A'' ⊗[A] X)
    (cancelBaseChange A A' A'' A'' X) (coact_cancelBaseChange_apply A A' A'' X)

private theorem baseChangeCompApp_hom_hom (X : RelativeHopfModuleCat.{w} R H A) :
    (baseChangeCompApp A A' A'' X).hom.hom = (cancelBaseChange A A' A'' A'' X).toLinearMap :=
  isoMk_hom_hom (R := R) (H := H)
    (M := A'' ⊗[A'] (baseChange A A').obj X)
    (N := A'' ⊗[A] X) _ _

/-- Base change along `A → A'` and then along `A' → A''` is isomorphic to base change along
`A → A''`. -/
noncomputable def baseChangeComp :
    baseChange.{w} (R := R) (H := H) A A' ⋙ baseChange A' A'' ≅ baseChange A A'' :=
  NatIso.ofComponents (baseChangeCompApp A A' A'') fun {X Y} f ↦ by
    have h : (cancelBaseChange A A' A'' A'' Y).toLinearMap ∘ₗ
          (f.hom.baseChange A').baseChange A'' =
        f.hom.baseChange A'' ∘ₗ (cancelBaseChange A A' A'' A'' X).toLinearMap :=
      (lTensor_comp_cancelBaseChange A A' A'' f.hom).symm
    rw [← baseChangeCompApp_hom_hom, ← baseChangeCompApp_hom_hom] at h
    exact hom_ext h

/-- The linear map under a component of `baseChangeComp` is `a ⊗ (b ⊗ x) ↦ b • a ⊗ x`. -/
@[simp]
theorem baseChangeComp_hom_app_hom (X : RelativeHopfModuleCat.{w} R H A) :
    ((baseChangeComp A A' A'').hom.app X).hom =
      (cancelBaseChange A A' A'' A'' X).toLinearMap :=
  baseChangeCompApp_hom_hom A A' A'' X

/-- The isomorphism `baseChangeComp` is monoidal. -/
instance : NatTrans.IsMonoidal (baseChangeComp (R := R) (H := H) A A' A'').hom where
  unit := by
    refine hom_ext ?_
    simp only [Functor.LaxMonoidal.comp_ε, hom_comp, baseChange_ε_hom, baseChange_map_hom,
      baseChangeComp_hom_app_hom]
    exact LinearMap.ext fun a ↦ congrArg (· ⊗ₜ[A] (1 : A)) (one_smul A' a)
  tensor X Y := by
    refine hom_ext ?_
    simp only [Functor.LaxMonoidal.comp_μ, hom_comp, tensorHom_hom, baseChange_μ_hom,
      baseChange_map_hom, baseChangeComp_hom_app_hom]
    exact TensorProduct.ext' fun x y ↦
      cancelBaseChange_distribBaseChange_symm_tmul (R := A) (A := A') (B := A'') (M := X) (N := Y)
        x y

end Comp

end Monoidal

end TauCeti.RelativeHopfModuleCat
