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
* If `A` is commutative, the morphisms from `A ⊗[R] V` to a relative Hopf module `N` are the
  morphisms of comodules from `V` to `N`.
* If `H` and `A` are commutative, the restriction of the functor to the finitely generated comodules
  is a symmetric monoidal functor.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, this functor sends a
representation `V` of `G` to the `G`-equivariant quasi-coherent module `A ⊗[R] V` on `X`, the
pullback of the representation.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.free`: the functor `V ↦ A ⊗[R] V` on all comodules.
* `TauCeti.RelativeHopfModuleCat.freeHomEquiv`: for commutative `A`, the morphisms `A ⊗[R] V ⟶ N`
  are the morphisms of comodules `V → N`.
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
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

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
    (freeHomEquiv.symm g : (free A).obj V ⟶ N).hom = g.toLinearMap.liftBaseChange A :=
  IsRelativeHopfModule.coe_freeHomEquiv_apply g

/-- The morphism of relative Hopf modules that belongs to `g` sends `a ⊗ v` to `a • g v`. -/
@[simp↓]
theorem freeHomEquiv_symm_tmul (g : Comodule.Hom R H V N) (a : A) (v : V) :
    (freeHomEquiv.symm g : (free A).obj V ⟶ N).hom (no_index (a ⊗ₜ[R] v)) = a • g v :=
  (LinearMap.congr_fun (freeHomEquiv_symm_hom g) _).trans (LinearMap.liftBaseChange_tmul ..)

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

end UniversalProperty

section Monoidal

attribute [local instance] IsRelativeHopfModule.baseTensor
  IsRelativeHopfModule.isRelativeHopfModule_baseTensor

variable {R : Type u} {H : Type v} (A : Type u) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The isomorphism `A ≅ A ⊗[R] R` for the trivial comodule `R`. -/
noncomputable def freeFGUnitIso : 𝟙_ (RelativeHopfModuleCat.{u} R H A) ≅ (freeFG A).obj (𝟙_ _) :=
  letI : Comodule R H R := .trivial
  isoMk (R := R) (H := H) (M := A) (N := A ⊗[R] R)
    (TensorProduct.AlgebraTensorModule.rid R A A).symm <|
      (Comodule.Hom.ridSymm R H A).coact_apply_of_toLinearMap_eq Comodule.Hom.ridSymm_toLinearMap

/-- The isomorphism `(A ⊗[R] V) ⊗[A] (A ⊗[R] W) ≅ A ⊗[R] (V ⊗[R] W)`. -/
noncomputable def freeFGTensorIso (V W : FGComoduleCat.{u, v, u} R H) :
    (freeFG A).obj V ⊗ (freeFG A).obj W ≅ (freeFG A).obj (V ⊗ W) :=
  isoMk (R := R) (H := H) (M := (freeFG A).obj V ⊗[A] (freeFG A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H))
    (distribBaseChange R A V W).symm <|
      (IsRelativeHopfModule.freeTensor R H A V W).coact_apply_of_toLinearMap_eq
        IsRelativeHopfModule.freeTensor_toLinearMap

/-- The linear map under `freeFGUnitIso` is `a ↦ a ⊗ 1`. -/
theorem freeFGUnitIso_hom_hom : (freeFGUnitIso (R := R) (H := H) A).hom.hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).symm.toLinearMap :=
  letI : Comodule R H R := .trivial
  isoMk_hom_hom (R := R) (H := H) (M := A) (N := A ⊗[R] R) _ _

/-- The linear map under the inverse of `freeFGUnitIso` is `a ⊗ r ↦ r • a`. -/
theorem freeFGUnitIso_inv_hom : (freeFGUnitIso (R := R) (H := H) A).inv.hom =
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap :=
  letI : Comodule R H R := .trivial
  isoMk_inv_hom (R := R) (H := H) (M := A) (N := A ⊗[R] R) _ _

/-- The linear map under `freeFGTensorIso` is the inverse of `distribBaseChange`. -/
theorem freeFGTensorIso_hom_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (freeFGTensorIso A V W).hom.hom = (distribBaseChange R A V W).symm.toLinearMap :=
  isoMk_hom_hom (R := R) (H := H) (M := (freeFG A).obj V ⊗[A] (freeFG A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H)) _ _

/-- The linear map under the inverse of `freeFGTensorIso` is `distribBaseChange`. -/
theorem freeFGTensorIso_inv_hom (V W : FGComoduleCat.{u, v, u} R H) :
    (freeFGTensorIso A V W).inv.hom = (distribBaseChange R A V W).toLinearMap :=
  isoMk_inv_hom (R := R) (H := H) (M := (freeFG A).obj V ⊗[A] (freeFG A).obj W)
    (N := A ⊗[R] (V ⊗ W : FGComoduleCat.{u, v, u} R H)) _ _

/-- The faithful monoidal functor from the relative Hopf modules to the semimodules over `A`. -/
-- Reducible: so the composite is found to be faithful and monoidal by instance search.
private noncomputable abbrev toSemimoduleCat :
    RelativeHopfModuleCat.{u} R H A ⥤ SemimoduleCat.{u} A :=
  forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A) ⋙ ModuleCat.equivalenceSemimoduleCat.functor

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
      exact h

/-- The functor `V ↦ A ⊗[R] V` on the finitely generated comodules is monoidal. The coherence laws
come from the scalar extension functor `FGComoduleCat.scalarExtensionFunctor`. -/
-- Not exposed: the comparison maps are described by the lemmas on `ε`, `η`, `μ` and `δ` below.
@[no_expose]
noncomputable instance freeFGMonoidal : (freeFG.{u, v, u} (R := R) (H := H) A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal <|
    Functor.CoreMonoidal.ofFaithful (freeFGCompIso A) (freeFGUnitIso A) (freeFGTensorIso A)
      (by
        rw [FGComoduleCat.scalarExtensionFunctor_ε, ← Category.assoc]
        refine congrArg (· ≫ _) (SemimoduleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
        exact LinearMap.congr_fun (freeFGUnitIso_hom_hom A) a)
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
        rw [← Category.assoc]
        refine congrArg (· ≫ _) (SemimoduleCat.hom_ext (TensorProduct.ext' fun x y ↦ ?_))
        exact LinearMap.congr_fun (freeFGTensorIso_hom_hom A V W) (x ⊗ₜ y)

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
    exact TensorProduct.ext' fun x y ↦
      baseChange_comm_distribBaseChange_symm_tmul (R := R) (A := A) (M := V) (N := W) x y

end Monoidal

end TauCeti.RelativeHopfModuleCat
