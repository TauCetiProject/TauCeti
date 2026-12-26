/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Free.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Free.Tensor
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.Monoidal
import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The free relative Hopf module functor

Let `H` be a bialgebra over a commutative semiring `R`, and let `A` be an `H`-comodule algebra. Each
`H`-comodule `V` gives the relative Hopf module `A ⊗[R] V` with the diagonal coaction. This file
studies the functor `V ↦ A ⊗[R] V` to the category of relative Hopf modules.

* If `R` is a commutative ring, the functor is `R`-linear.
* The morphisms from `A ⊗[R] V` to a relative Hopf module `N` are the morphisms of comodules from
  `V` to `N`.
* If `H` and `A` are commutative, the restriction of the functor to the finitely generated comodules
  is a symmetric monoidal functor.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, this functor sends a
representation `V` of `G` to the `G`-equivariant quasi-coherent module `A ⊗[R] V` on `X`, the
pullback of the representation.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.free`: the functor `V ↦ A ⊗[R] V` on all comodules.
* `TauCeti.RelativeHopfModuleCat.freeHomEquiv`: the morphisms `A ⊗[R] V ⟶ N` are the morphisms of
  comodules `V → N`.
* `TauCeti.RelativeHopfModuleCat.freeAdjunction`: the functor `free` is left adjoint to the functor
  that forgets the action of `A`.
* `TauCeti.RelativeHopfModuleCat.freeFG`: the restriction of `free` to the finitely generated
  comodules.
* `TauCeti.RelativeHopfModuleCat.freeFGMonoidal`, `TauCeti.RelativeHopfModuleCat.freeFGBraided`: for
  commutative `H` and `A`, the functor `freeFG` is monoidal and braided.

## Implementation notes

As in the file `Basic.lean`, the simp lemmas on elements are `simp↓` lemmas. The lemmas on the
underlying linear maps are not simp lemmas, because `simp` could not evaluate their right sides on
pure tensors.

## References

The monoidal structure follows the one on `ModuleCat.extendScalars` in
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction`, with the coactions added. Its coherence
laws are lifted from `TauCeti.FGComoduleCat.scalarExtensionFunctor` along the faithful functor that
forgets the coactions.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

universe u v w t

namespace TauCeti.RelativeHopfModuleCat

-- The diagonal coactions are not global instances; see `TauCeti.Comodule.tensor`.
attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

section Functor

variable {R : Type u} {H : Type v} (A : Type t) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The functor that sends a comodule `V` to the relative Hopf module `A ⊗[R] V` with the diagonal
coaction. -/
-- Exposed: the statements in this file need that `(free A).obj V` unfolds to `A ⊗[R] V`.
@[expose]
noncomputable def free : ComoduleCat.{u, v, w} R H ⥤ RelativeHopfModuleCat.{max t w} R H A where
  obj V := of R H A (A ⊗[R] V)
  -- The `rfl` holds because both linear maps are `TensorProduct.map LinearMap.id f.toLinearMap`.
  map f := ofHom (f.toLinearMap.baseChange A) <|
    (Comodule.Hom.tensorMap (.id R H A) f).coact_apply_of_toLinearMap_eq rfl
  map_id _ := hom_ext (LinearMap.baseChange_id ..)
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp ..)

/-- The functor `free A` sends `V` to `A ⊗[R] V`. -/
-- Proved by `rfl`, so `simp` also uses it inside types. Otherwise `simp` cannot close a goal about
-- elements of `(free A).obj V`.
@[simp]
theorem free_obj (V : ComoduleCat.{u, v, w} R H) : (free A).obj V = of R H A (A ⊗[R] V) :=
  rfl

/-- The linear map under `(free A).map f` is the base change of `f`. -/
theorem free_map_hom {V W : ComoduleCat.{u, v, w} R H} (f : V ⟶ W) :
    ((free A).map f).hom = f.toLinearMap.baseChange A :=
  (rfl)

/-- The morphism `(free A).map f` sends `a ⊗ v` to `a ⊗ f v`. -/
@[simp↓]
theorem free_map_tmul {V W : ComoduleCat.{u, v, w} R H} (f : V ⟶ W) (a : A) (v : V) :
    ((free A).map f).hom (no_index (a ⊗ₜ[R] v)) = a ⊗ₜ[R] f v :=
  LinearMap.baseChange_tmul ..

/-- The functor `V ↦ A ⊗[R] V` on the finitely generated comodules. -/
-- Reducible: so the instances and the simp lemmas for `free` also apply to `freeFG`.
noncomputable abbrev freeFG :
    FGComoduleCat.{u, v, w} R H ⥤ RelativeHopfModuleCat.{max t w} R H A :=
  FGComoduleCat.incl ⋙ free A

/-- The linear map under `(freeFG A).map f` is the base change of `f`. -/
theorem freeFG_map_hom {V W : FGComoduleCat.{u, v, w} R H} (f : V ⟶ W) :
    ((freeFG A).map f).hom = f.hom.toLinearMap.baseChange A :=
  free_map_hom A f.hom

/-- The morphism `(freeFG A).map f` sends `a ⊗ v` to `a ⊗ f v`. -/
@[simp↓]
theorem freeFG_map_tmul {V W : FGComoduleCat.{u, v, w} R H} (f : V ⟶ W) (a : A) (v : V) :
    ((freeFG A).map f).hom (no_index (a ⊗ₜ[R] v)) = a ⊗ₜ[R] f v :=
  free_map_tmul A f.hom a v

end Functor

section Linear

variable {R : Type u} {H : Type v} (A : Type t) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

-- In the next two proofs `rw` does not close the last goal: the operations of `A ⊗[R] W` come from
-- its additive group on one side and from its additive monoid on the other side. These agree by
-- definition.
/-- The functor `free A` is additive. -/
instance : (free.{u, v, w} (R := R) (H := H) A).Additive where
  map_add {_ _} f g := hom_ext <| by
    rw [hom_add, free_map_hom, free_map_hom, free_map_hom, ComoduleCat.toLinearMap_add]
    exact LinearMap.baseChange_add ..

/-- The functor `free A` is `R`-linear. -/
instance : (free.{u, v, w} (R := R) (H := H) A).Linear R where
  map_smul {_ _} f c := hom_ext <| by
    rw [hom_smul, free_map_hom, free_map_hom, ComoduleCat.toLinearMap_smul]
    exact LinearMap.baseChange_smul ..

/-- The functor `freeFG A` is `R`-linear. -/
instance : (freeFG.{u, v, w} (R := R) (H := H) A).Linear R where
  map_smul f c := by
    rw [Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_map,
      FGComoduleCat.hom_smul, Functor.map_smul]

end Linear

section UniversalProperty

variable {R : Type u} {H : Type v} {A : Type t} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- **The universal property of `A ⊗[R] V`.** The morphisms of relative Hopf modules from
`A ⊗[R] V` to `N` are the morphisms of comodules from `V` to `N`. This is the bundled form of
`TauCeti.IsRelativeHopfModule.freeHomEquiv`. -/
noncomputable def freeHomEquiv {V : ComoduleCat.{u, v, w} R H}
    {N : RelativeHopfModuleCat.{max t w} R H A} :
    ((free A).obj V ⟶ N) ≃ Comodule.Hom R H V N :=
  -- A morphism is an `A`-linear map with a proof that it is equivariant.
  let e : ((free A).obj V ⟶ N) ≃
      {f : A ⊗[R] V →ₗ[A] N // IsRelativeHopfModule.IsHopfModuleHom R H f} :=
    { toFun f := ⟨f.hom, IsRelativeHopfModule.isHopfModuleHom_iff.mpr f.map_coact⟩
      invFun f := ofHom (N := N) f.val (IsRelativeHopfModule.isHopfModuleHom_iff.mp f.property) }
  e.trans (IsRelativeHopfModule.freeHomEquiv A).symm

variable {V W : ComoduleCat.{u, v, w} R H} {N P : RelativeHopfModuleCat.{max t w} R H A}

/-- The morphism of comodules that belongs to `f` sends `v` to `f (1 ⊗ v)`. -/
@[simp↓]
theorem freeHomEquiv_apply (f : (free A).obj V ⟶ N) (v : V) :
    freeHomEquiv f v = f.hom ((1 : A) ⊗ₜ[R] v) :=
  IsRelativeHopfModule.freeHomEquiv_symm_apply _ v

/-- The linear map under `freeHomEquiv.symm g` is the `A`-linear extension of `g`. -/
theorem freeHomEquiv_symm_hom (g : Comodule.Hom R H V N) :
    (freeHomEquiv.symm g : (free A).obj V ⟶ N).hom = TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton A (V →ₗ[R] N) g.toLinearMap) :=
  IsRelativeHopfModule.coe_freeHomEquiv_apply g

/-- For commutative `A`, the linear map under `freeHomEquiv.symm g` is Mathlib's
`LinearMap.liftBaseChange`. -/
theorem freeHomEquiv_symm_hom_eq_liftBaseChange {A : Type t} [CommRing A] [Algebra R A]
    [ComoduleAlgebra R H A] {N : RelativeHopfModuleCat.{max t w} R H A}
    (g : Comodule.Hom R H V N) :
    (freeHomEquiv.symm g : (free A).obj V ⟶ N).hom = g.toLinearMap.liftBaseChange A :=
  IsRelativeHopfModule.coe_freeHomEquiv_eq_liftBaseChange g

/-- The morphism of relative Hopf modules that belongs to `g` sends `a ⊗ v` to `a • g v`. -/
@[simp↓]
theorem freeHomEquiv_symm_tmul (g : Comodule.Hom R H V N) (a : A) (v : V) :
    (freeHomEquiv.symm g : (free A).obj V ⟶ N).hom (no_index (a ⊗ₜ[R] v)) = a • g v :=
  have h : TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton A (V →ₗ[R] N) g.toLinearMap) (a ⊗ₜ[R] v) = a • g v := by simp
  (LinearMap.congr_fun (freeHomEquiv_symm_hom g) _).trans h

/-- The universal property is natural in the comodule. -/
theorem freeHomEquiv_naturality_left (h : V ⟶ W) (f : (free A).obj W ⟶ N) :
    freeHomEquiv ((free A).map h ≫ f) = (freeHomEquiv f).comp h :=
  Comodule.Hom.ext fun v ↦ calc
    freeHomEquiv ((free A).map h ≫ f) v = f.hom (((free A).map h).hom ((1 : A) ⊗ₜ[R] v)) :=
      (freeHomEquiv_apply _ v).trans (hom_comp_apply ..)
    _ = f.hom ((1 : A) ⊗ₜ[R] h v) := congrArg f.hom (free_map_tmul A h 1 v)
    _ = (freeHomEquiv f).comp h v := (freeHomEquiv_apply f (h v)).symm

/-- The universal property is natural in the relative Hopf module. -/
theorem freeHomEquiv_naturality_right (f : (free A).obj V ⟶ N) (g : N ⟶ P) :
    freeHomEquiv (f ≫ g) = (Hom.toComoduleHom g).comp (freeHomEquiv f) :=
  Comodule.Hom.ext fun v ↦ calc
    freeHomEquiv (f ≫ g) v = g.hom (f.hom ((1 : A) ⊗ₜ[R] v)) :=
      (freeHomEquiv_apply _ v).trans (hom_comp_apply ..)
    _ = g.hom (freeHomEquiv f v) := congrArg g.hom (freeHomEquiv_apply f v).symm
    _ = (Hom.toComoduleHom g).comp (freeHomEquiv f) v := (Hom.toComoduleHom_apply g _).symm

variable (R H A) in
/-- The functor `V ↦ A ⊗[R] V` is left adjoint to the functor that forgets the action of `A`. -/
noncomputable def freeAdjunction : free.{u, v, max t w} A ⊣
    forget₂ (RelativeHopfModuleCat.{max t w} R H A) (ComoduleCat.{u, v, max t w} R H) :=
  -- A morphism of `ComoduleCat R H` is by definition a `Comodule.Hom`.
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ := freeHomEquiv
      homEquiv_naturality_left_symm f g := (Equiv.symm_apply_eq _).mpr <|
        ((freeHomEquiv_naturality_left f _).trans
          (congrArg (Comodule.Hom.comp · f) (freeHomEquiv.apply_symm_apply g))).symm
      homEquiv_naturality_right := freeHomEquiv_naturality_right }

section Adjunction

variable {V : ComoduleCat.{u, v, max t w} R H} {N : RelativeHopfModuleCat.{max t w} R H A}

/-- The equivalence of the adjunction is `freeHomEquiv`. -/
theorem freeAdjunction_homEquiv (f : (free A).obj V ⟶ N) :
    (freeAdjunction.{u, v, w} R H A).homEquiv V N f = ComoduleCat.ofHom R H (freeHomEquiv f) := by
  rw [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The inverse equivalence of the adjunction is the inverse of `freeHomEquiv`. -/
theorem freeAdjunction_homEquiv_symm (g : Comodule.Hom R H V N) :
    ((freeAdjunction.{u, v, w} R H A).homEquiv V N).symm (ComoduleCat.ofHom R H g) =
      freeHomEquiv.symm g := by
  rw [freeAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The adjunction sends `f` to the morphism `v ↦ f (1 ⊗ v)`. -/
@[simp↓]
theorem freeAdjunction_homEquiv_apply (f : (free A).obj V ⟶ N) (v : V) :
    (freeAdjunction.{u, v, w} R H A).homEquiv V N f v = f.hom ((1 : A) ⊗ₜ[R] v) :=
  (DFunLike.congr_fun (freeAdjunction_homEquiv f) v).trans (freeHomEquiv_apply f v)

/-- The inverse equivalence of the adjunction sends `g` to the morphism `a ⊗ v ↦ a • g v`. -/
@[simp↓]
theorem freeAdjunction_homEquiv_symm_tmul (g : V ⟶ ComoduleCat.of R H N) (a : A) (v : V) :
    (((freeAdjunction.{u, v, w} R H A).homEquiv V N).symm g).hom (no_index (a ⊗ₜ[R] v)) =
      a • (g v : N) :=
  (LinearMap.congr_fun (congrArg Hom.hom (freeAdjunction_homEquiv_symm g)) _).trans
    (freeHomEquiv_symm_tmul g a v)

variable (V N)

/-- The unit of the adjunction sends `v` to `1 ⊗ v`. -/
@[simp↓]
theorem freeAdjunction_unit_app_apply (v : V) :
    (freeAdjunction.{u, v, w} R H A).unit.app V v = (1 : A) ⊗ₜ[R] v :=
  (DFunLike.congr_fun ((freeAdjunction R H A).homEquiv_id V) v).symm.trans
    (freeAdjunction_homEquiv_apply (𝟙 _) v)

/-- The counit of the adjunction sends `a ⊗ n` to `a • n`. -/
@[simp↓]
theorem freeAdjunction_counit_app_tmul (a : A) (n : N) :
    ((freeAdjunction.{u, v, w} R H A).counit.app N).hom (no_index (a ⊗ₜ[R] n)) = a • n :=
  (LinearMap.congr_fun
    (congrArg Hom.hom ((freeAdjunction R H A).homEquiv_symm_id N)) _).symm.trans <|
    (freeAdjunction_homEquiv_symm_tmul (𝟙 (ComoduleCat.of R H N)) a n)

end Adjunction

/-- The functor `free A` preserves colimits, because it is a left adjoint. -/
instance : (free.{u, v, max t w} (R := R) (H := H) A).IsLeftAdjoint :=
  (freeAdjunction.{u, v, w} R H A).isLeftAdjoint

/-- The functor that forgets the action of `A` preserves limits, because it is a right adjoint. -/
instance : (forget₂ (RelativeHopfModuleCat.{max t w} R H A)
    (ComoduleCat.{u, v, max t w} R H)).IsRightAdjoint :=
  (freeAdjunction.{u, v, w} R H A).isRightAdjoint

end UniversalProperty

section Monoidal

attribute [local instance] IsRelativeHopfModule.baseTensor
  IsRelativeHopfModule.isRelativeHopfModule_baseTensor

variable {R : Type u} {H : Type v} (A : Type u) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The isomorphism `A ≅ A ⊗[R] R` for the trivial comodule `R`. -/
private noncomputable def freeFGUnitIso :
    𝟙_ (RelativeHopfModuleCat.{u} R H A) ≅ (freeFG A).obj (𝟙_ _) :=
  letI : Comodule R H R := .trivial
  isoMk (R := R) (H := H) (M := A) (N := A ⊗[R] R)
    (TensorProduct.AlgebraTensorModule.rid R A A).symm <|
      (Comodule.Hom.ridSymm R H A).coact_apply_of_toLinearMap_eq Comodule.Hom.ridSymm_toLinearMap

/-- The isomorphism `(A ⊗[R] V) ⊗[A] (A ⊗[R] W) ≅ A ⊗[R] (V ⊗[R] W)`. -/
private noncomputable def freeFGTensorIso (V W : FGComoduleCat.{u, v, u} R H) :
    (freeFG A).obj V ⊗ (freeFG A).obj W ≅ (freeFG A).obj (V ⊗ W) :=
  isoMk (R := R) (H := H) (M := (freeFG A).obj V ⊗[A] (freeFG A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H))
    (distribBaseChange R A V W).symm <|
      (IsRelativeHopfModule.freeTensor R H A V W).coact_apply_of_toLinearMap_eq
        IsRelativeHopfModule.freeTensor_toLinearMap

/-- The linear map under `freeFGUnitIso` is `a ↦ a ⊗ 1`. -/
private theorem freeFGUnitIso_hom_hom : (freeFGUnitIso (R := R) (H := H) A).hom.hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap :=
  letI : Comodule R H R := .trivial
  isoMk_hom_hom (R := R) (H := H) (M := A) (N := A ⊗[R] R) _ _

/-- The linear map under the inverse of `freeFGUnitIso` is `a ⊗ r ↦ r • a`. -/
private theorem freeFGUnitIso_inv_hom : (freeFGUnitIso (R := R) (H := H) A).inv.hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap :=
  letI : Comodule R H R := .trivial
  isoMk_inv_hom (R := R) (H := H) (M := A) (N := A ⊗[R] R) _ _

/-- The linear map under `freeFGTensorIso` is the inverse of `distribBaseChange`. -/
private theorem freeFGTensorIso_hom_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (freeFGTensorIso A V W).hom.hom = (distribBaseChange R A V W).symm.toLinearMap :=
  isoMk_hom_hom (R := R) (H := H) (M := (freeFG A).obj V ⊗[A] (freeFG A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H)) _ _

/-- The linear map under the inverse of `freeFGTensorIso` is `distribBaseChange`. -/
private theorem freeFGTensorIso_inv_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (freeFGTensorIso A V W).inv.hom = (distribBaseChange R A V W).toLinearMap :=
  isoMk_inv_hom (R := R) (H := H) (M := (freeFG A).obj V ⊗[A] (freeFG A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H)) _ _

/-- The faithful monoidal functor from the relative Hopf modules to the semimodules over `A`. -/
-- Reducible: so the composite is found to be faithful and monoidal by instance search.
private noncomputable abbrev toSemimoduleCat :
    RelativeHopfModuleCat.{u} R H A ⥤ SemimoduleCat.{u} A :=
  forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A) ⋙ ModuleCat.equivalenceSemimoduleCat.functor

/-- The functor `toSemimoduleCat` does not change the linear map under a morphism. -/
-- By definition: `forget₂` and `equivalenceSemimoduleCat` keep the module and the linear map.
private theorem toSemimoduleCat_map_hom {X Y : RelativeHopfModuleCat.{u} R H A} (g : X ⟶ Y) :
    ((toSemimoduleCat A).map g).hom = g.hom :=
  rfl

/-- The unit comparison of `toSemimoduleCat` is the identity of `A`. -/
-- By definition: the monoidal structures on `RelativeHopfModuleCat R H A` and on `ModuleCat A` are
-- induced from the one on `SemimoduleCat A` with identities as comparison maps.
private theorem toSemimoduleCat_ε_hom :
    (Functor.LaxMonoidal.ε (toSemimoduleCat (R := R) (H := H) A)).hom = (.id : A →ₗ[A] A) :=
  rfl

/-- The tensor comparison of `toSemimoduleCat` is the identity of `X ⊗[A] Y`. -/
-- By definition, for the same reason as `toSemimoduleCat_ε_hom`.
private theorem toSemimoduleCat_μ_hom (X Y : RelativeHopfModuleCat.{u} R H A) :
    (Functor.LaxMonoidal.μ (toSemimoduleCat A) X Y).hom = (.id : X ⊗[A] Y →ₗ[A] X ⊗[A] Y) :=
  rfl

/-- Without the coactions, `(freeFG A).map f` is the base change of `f`. -/
private theorem toSemimoduleCat_map_freeFG_map {V W : FGComoduleCat.{u, v, u} R H} (f : V ⟶ W) :
    (toSemimoduleCat A).map ((freeFG A).map f) =
      SemimoduleCat.ofHom (f.hom.toLinearMap.baseChange A) :=
  SemimoduleCat.hom_ext ((toSemimoduleCat_map_hom A _).trans (freeFG_map_hom A f))

/-- Without the coactions, the unit comparison is the inverse of `rid`. -/
private theorem ε_toSemimoduleCat_map_freeFGUnitIso :
    Functor.LaxMonoidal.ε (toSemimoduleCat A) ≫
        (toSemimoduleCat A).map (freeFGUnitIso (R := R) (H := H) A).hom =
      SemimoduleCat.ofHom (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap := by
  refine SemimoduleCat.hom_ext ?_
  rw [SemimoduleCat.hom_comp, toSemimoduleCat_map_hom, toSemimoduleCat_ε_hom,
    freeFGUnitIso_hom_hom]
  exact LinearMap.comp_id _

/-- Without the coactions, the tensor comparison is the inverse of `distribBaseChange`. -/
private theorem μ_toSemimoduleCat_map_freeFGTensorIso (V W : FGComoduleCat.{u, v, u} R H) :
    Functor.LaxMonoidal.μ (toSemimoduleCat A) _ _ ≫
        (toSemimoduleCat A).map (freeFGTensorIso A V W).hom =
      SemimoduleCat.ofHom (distribBaseChange R A V W).symm.toLinearMap := by
  refine SemimoduleCat.hom_ext ?_
  rw [SemimoduleCat.hom_comp, toSemimoduleCat_map_hom, toSemimoduleCat_μ_hom,
    freeFGTensorIso_hom_hom]
  exact LinearMap.comp_id _

/-- Without the coactions, `freeFG A` is the scalar extension of finitely generated comodules. -/
private noncomputable def freeFGCompIso : freeFG.{u, v, u} (R := R) (H := H) A ⋙
    toSemimoduleCat A ≅ FGComoduleCat.scalarExtensionFunctor R H A :=
  NatIso.ofComponents
    (fun V ↦ eqToIso (FGComoduleCat.scalarExtensionFunctor_obj R H A V).symm) fun {V W} f ↦ by
      have h : SemimoduleCat.ofHom (f.hom.toLinearMap.baseChange A) ≫
          eqToHom (FGComoduleCat.scalarExtensionFunctor_obj R H A W).symm =
            eqToHom (FGComoduleCat.scalarExtensionFunctor_obj R H A V).symm ≫
              (FGComoduleCat.scalarExtensionFunctor R H A).map f := by
        rw [FGComoduleCat.scalarExtensionFunctor_map, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
      rw [Functor.comp_map, toSemimoduleCat_map_freeFG_map]
      -- By definition `(toSemimoduleCat A).obj ((freeFG A).obj V)` is
      -- `SemimoduleCat.of A (A ⊗[R] V)`, and `(eqToIso _).hom` is `eqToHom _`.
      exact h

/-- The functor `V ↦ A ⊗[R] V` on the finitely generated comodules is monoidal. The coherence laws
come from the scalar extension functor `FGComoduleCat.scalarExtensionFunctor`. -/
-- Not exposed: the comparison maps are described by the lemmas on `ε`, `η`, `μ` and `δ` below.
@[no_expose]
noncomputable instance freeFGMonoidal : (freeFG.{u, v, u} (R := R) (H := H) A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal <|
    Functor.CoreMonoidal.ofFaithful (freeFGCompIso A) (freeFGUnitIso A) (freeFGTensorIso A)
      (by
        rw [FGComoduleCat.scalarExtensionFunctor_ε, ← Category.assoc,
          ε_toSemimoduleCat_map_freeFGUnitIso]
        -- The component of `freeFGCompIso A` is `eqToHom _` by definition.
        rfl)
      fun V W ↦ by
        have h : (eqToHom (FGComoduleCat.scalarExtensionFunctor_obj R H A V).symm ⊗ₘ
            eqToHom (FGComoduleCat.scalarExtensionFunctor_obj R H A W).symm) ≫
              Functor.LaxMonoidal.μ (FGComoduleCat.scalarExtensionFunctor R H A) V W =
            SemimoduleCat.ofHom (distribBaseChange R A V W).symm.toLinearMap ≫
              eqToHom (FGComoduleCat.scalarExtensionFunctor_obj R H A (V ⊗ W)).symm := by
          rw [FGComoduleCat.scalarExtensionFunctor_μ, tensorHom_comp_tensorHom_assoc,
            eqToHom_trans, eqToHom_trans, eqToHom_refl, eqToHom_refl, id_tensorHom_id,
            Category.id_comp]
          -- Both sides agree by definition, but not at the transparency of `rw`.
          rfl
        refine Eq.trans ?_ h.symm
        rw [← Category.assoc, μ_toSemimoduleCat_map_freeFGTensorIso]
        -- The component of `freeFGCompIso A` is `eqToHom _` by definition.
        rfl

/-- The unit comparison of `freeFG A` is `freeFGUnitIso`. -/
private theorem freeFGMonoidal_εIso :
    Functor.Monoidal.εIso (freeFG.{u, v, u} (R := R) (H := H) A) = freeFGUnitIso A :=
  Iso.ext (congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_εIso ..))

/-- The tensor comparison of `freeFG A` is `freeFGTensorIso`. -/
private theorem freeFGMonoidal_μIso (V W : FGComoduleCat.{u, v, u} R H) :
    Functor.Monoidal.μIso (freeFG A) V W = freeFGTensorIso A V W :=
  Iso.ext (congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_μIso ..))

/-- The linear map under the unit comparison of `freeFG A` is `a ↦ a ⊗ 1`. -/
theorem freeFG_ε_hom : (Functor.LaxMonoidal.ε (freeFG.{u, v, u} (R := R) (H := H) A)).hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap :=
  (congrArg Hom.hom (congrArg Iso.hom (freeFGMonoidal_εIso A))).trans
    (freeFGUnitIso_hom_hom A)

/-- The linear map under the inverse unit comparison of `freeFG A` is `a ⊗ r ↦ r • a`. -/
theorem freeFG_η_hom : (Functor.OplaxMonoidal.η (freeFG.{u, v, u} (R := R) (H := H) A)).hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap :=
  (congrArg Hom.hom (congrArg Iso.inv (freeFGMonoidal_εIso A))).trans
    (freeFGUnitIso_inv_hom A)

/-- The linear map under the tensor comparison of `freeFG A` is the inverse of
`distribBaseChange`. -/
theorem freeFG_μ_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (Functor.LaxMonoidal.μ (freeFG A) V W).hom = (distribBaseChange R A V W).symm.toLinearMap :=
  (congrArg Hom.hom (congrArg Iso.hom (freeFGMonoidal_μIso A V W))).trans
    (freeFGTensorIso_hom_hom A V W)

/-- The linear map under the inverse tensor comparison of `freeFG A` is `distribBaseChange`. -/
theorem freeFG_δ_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (Functor.OplaxMonoidal.δ (freeFG A) V W).hom = (distribBaseChange R A V W).toLinearMap :=
  (congrArg Hom.hom (congrArg Iso.inv (freeFGMonoidal_μIso A V W))).trans
    (freeFGTensorIso_inv_hom A V W)

/-- The unit comparison of `freeFG A` sends `a` to `a ⊗ 1`. -/
@[simp↓]
theorem freeFG_ε_apply (a : A) :
    (Functor.LaxMonoidal.ε (freeFG.{u, v, u} (R := R) (H := H) A)).hom a = a ⊗ₜ[R] (1 : R) :=
  (LinearMap.congr_fun (freeFG_ε_hom A) a).trans (rid_symm_apply ..)

/-- The inverse unit comparison of `freeFG A` sends `a ⊗ r` to `r • a`. -/
@[simp↓]
theorem freeFG_η_tmul (a : A) (r : R) :
    (Functor.OplaxMonoidal.η (freeFG.{u, v, u} (R := R) (H := H) A)).hom (no_index (a ⊗ₜ[R] r)) =
      r • a :=
  (LinearMap.congr_fun (freeFG_η_hom A) _).trans (rid_tmul ..)

/-- The tensor comparison of `freeFG A` sends `(a ⊗ v) ⊗ (b ⊗ w)` to `(a * b) ⊗ (v ⊗ w)`. -/
@[simp↓]
theorem freeFG_μ_tmul {V W : FGComoduleCat.{u, v, u} R H} (a b : A) (v : V) (w : W) :
    (Functor.LaxMonoidal.μ (freeFG A) V W).hom
        (no_index ((a ⊗ₜ[R] v) ⊗ₜ[A] (b ⊗ₜ[R] w))) = (a * b) ⊗ₜ[R] (v ⊗ₜ[R] w) :=
  (LinearMap.congr_fun (freeFG_μ_hom A V W) _).trans (distribBaseChange_symm_tmul ..)

/-- The inverse tensor comparison of `freeFG A` sends `a ⊗ (v ⊗ w)` to `(a ⊗ v) ⊗ (1 ⊗ w)`. -/
@[simp↓]
theorem freeFG_δ_tmul {V W : FGComoduleCat.{u, v, u} R H} (a : A) (v : V) (w : W) :
    (Functor.OplaxMonoidal.δ (freeFG A) V W).hom (no_index (a ⊗ₜ[R] (v ⊗ₜ[R] w))) =
      (a ⊗ₜ[R] v) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] w) :=
  (LinearMap.congr_fun (freeFG_δ_hom A V W) _).trans (distribBaseChange_tmul ..)

/-- The functor `V ↦ A ⊗[R] V` on the finitely generated comodules is braided. -/
noncomputable instance freeFGBraided : (freeFG.{u, v, u} (R := R) (H := H) A).Braided where
  braided V W := by
    have h : (β_ V W).hom.hom.toLinearMap = (TensorProduct.comm R V W).toLinearMap :=
      TensorProduct.ext' FGComoduleCat.braiding_hom_apply
    refine hom_ext ?_
    rw [hom_comp, hom_comp, braiding_hom_hom, freeFG_μ_hom, freeFG_μ_hom, freeFG_map_hom, h]
    -- `exact` identifies the carrier `↑((freeFG A).obj (V ⊗ W))` with `A ⊗[R] (V ⊗[R] W)`, which
    -- holds by definition.
    exact TensorProduct.ext' fun x y ↦
      baseChange_comm_distribBaseChange_symm_tmul (R := R) (A := A) (M := V) (N := W) x y

end Monoidal

end TauCeti.RelativeHopfModuleCat
