/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Category.ModuleCat.ULift

/-!
# Tensoring with a module, in independent universes

Let `P` be a module over a commutative ring `R`. Mathlib's
`CategoryTheory.MonoidalCategory.tensorRight` gives the functor `B ↦ B ⊗ P` when `R`, `B` and `P`
lie in one universe, as the monoidal structure on `ModuleCat R` requires. This file gives the same
functor for three independent universes:
`TauCeti.ModuleCat.rTensorFunctor R P` sends `B : ModuleCat.{v} R` to
`B ⊗[R] P : ModuleCat.{max v w} R`, where `P : Type w`. Statements about all modules over `R` in a
universe larger than that of `R`, such as the reduction to prime quotients in
`TauCeti.Algebra.Category.ModuleCat.Devissage`, apply to it.

## Main definitions

* `TauCeti.ModuleCat.rTensorFunctor`: the functor `B ↦ B ⊗[R] P`.
* `LinearMap.rTensorFunctorMap`: the natural transformation induced by a linear map `P → Q`.
* `ModuleCat.rTensorFunctorIsoTensorRight`: in one universe it is Mathlib's functor.

## Main results

* `TauCeti.ModuleCat.preservesColimitsOfSize_rTensorFunctor`: the functor preserves colimits indexed
  in the universe of its source.
* `TauCeti.ModuleCat.preservesFiniteLimits_rTensorFunctor`: it is left exact if `P` is flat.
-/

public section

noncomputable section

open CategoryTheory Limits TensorProduct

universe u v w

namespace TauCeti.ModuleCat

variable (R : Type u) [CommRing R] (P : Type w) [AddCommGroup P] [Module R P]

/-- The functor `B ↦ B ⊗[R] P` on `R`-modules, for a module `P` in any universe. -/
@[expose, simps obj]
def rTensorFunctor : ModuleCat.{v} R ⥤ ModuleCat.{max v w} R where
  obj B := ModuleCat.of R (B ⊗[R] P)
  map u := ModuleCat.ofHom (u.hom.rTensor P)

@[simp]
theorem rTensorFunctor_map_hom {B B' : ModuleCat.{v} R} (u : B ⟶ B') :
    ((rTensorFunctor R P).map u).hom = u.hom.rTensor P :=
  rfl

instance : (rTensorFunctor.{u, v, w} R P).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.rTensor_add P _ _)

instance : (rTensorFunctor.{u, v, w} R P).Linear R where
  map_smul _ r := ModuleCat.hom_ext (LinearMap.rTensor_smul P r _)

variable {R P}

/-- Two morphisms out of `B ⊗[R] P`, for a module `P` in any universe, are equal if they agree on
pure tensors. -/
theorem rTensorFunctor_hom_ext {B : ModuleCat.{v} R} {N : ModuleCat.{max v w} R}
    {f g : (rTensorFunctor R P).obj B ⟶ N} (h : ∀ b p, f.hom (b ⊗ₜ p) = g.hom (b ⊗ₜ p)) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext' h)

/-- Tensoring with a flat module is left exact. -/
instance preservesFiniteLimits_rTensorFunctor [Module.Flat R P] :
    PreservesFiniteLimits (rTensorFunctor.{u, v, w} R P) := by
  have h := (rTensorFunctor.{u, v, w} R P).preservesFiniteLimits_tfae.out 1 4
  refine h.mp fun S hS ↦ ⟨?_, ?_⟩
  · have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (Module.Flat.rTensor_exact P hex)
  · exact (ModuleCat.mono_iff_injective _).mpr <|
      Module.Flat.rTensor_preserves_injective_linearMap _ hS.moduleCat_injective_f

section Colimits

variable {J : Type v} [SmallCategory J] {K : J ⥤ ModuleCat.{v} R}

/-- A cocone under `j ↦ K j ⊗ P` with point `N`, curried to a cocone under `K` with point
`P →ₗ[R] N`. That point lies in a larger universe than `K`, so `K` is lifted to it. -/
private def curryCocone (s : Cocone (K ⋙ rTensorFunctor.{u, v, w} R P)) :
    Cocone (K ⋙ ModuleCat.uliftFunctor.{w, v} R) where
  pt := ModuleCat.of R (P →ₗ[R] s.pt)
  ι :=
    { app j := ModuleCat.ofHom
        (TensorProduct.curry (s.ι.app j).hom ∘ₗ ULift.moduleEquiv.toLinearMap)
      naturality i j f := by
        ext x
        refine LinearMap.ext fun p ↦ ?_
        exact congr($(s.w f).hom (x.down ⊗ₜ p)) }

/-- By the tensor-hom adjunction, `- ⊗ P` sends a colimit cocone to a colimit cocone. -/
private def isColimitMapCoconeRTensorFunctor {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((rTensorFunctor.{u, v, w} R P).mapCocone c) :=
  let hU := isColimitOfPreserves (ModuleCat.uliftFunctor.{w, v} R) hc
  { desc s := ModuleCat.ofHom (TensorProduct.lift
      ((hU.desc (curryCocone s)).hom ∘ₗ ULift.moduleEquiv.symm.toLinearMap))
    fac s j := rTensorFunctor_hom_ext fun x p ↦
      DFunLike.congr_fun (F := P →ₗ[R] s.pt)
        congr($(hU.fac (curryCocone s) j).hom (ULift.up x)) p
    uniq s m hm := rTensorFunctor_hom_ext fun x p ↦ by
      have h : ModuleCat.ofHom (TensorProduct.curry m.hom ∘ₗ ULift.moduleEquiv.toLinearMap) =
          hU.desc (curryCocone s) := hU.uniq (curryCocone s) _ fun j ↦ by
        ext x
        refine LinearMap.ext fun p ↦ ?_
        exact congr($(hm j).hom (x.down ⊗ₜ p))
      exact DFunLike.congr_fun (F := P →ₗ[R] s.pt) congr($(h).hom (ULift.up x)) p }

/-- Tensoring with a module of any universe preserves the colimits indexed in the universe of the
modules to which it is applied. -/
instance preservesColimitsOfSize_rTensorFunctor :
    PreservesColimitsOfSize.{v, v} (rTensorFunctor.{u, v, w} R P) where
  preservesColimitsOfShape :=
    { preservesColimit := { preserves hc := ⟨isColimitMapCoconeRTensorFunctor hc⟩ } }

end Colimits

end TauCeti.ModuleCat

open TauCeti.ModuleCat

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- When `R`, `P` and the modules `B` lie in one universe, `B ↦ B ⊗[R] P` is Mathlib's functor of
tensoring on the right in the monoidal category of `R`-modules. -/
def rTensorFunctorIsoTensorRight (P : ModuleCat.{u} R) :
    rTensorFunctor.{u, u, u} R P ≅ MonoidalCategory.tensorRight P :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-! In the next two lemmas the value at `B` of Mathlib's functor is written
`MonoidalCategory.tensorObj B P`, which is the form that `simp` gives it. -/

/-- The comparison with Mathlib's functor is the identity on pure tensors. -/
@[simp]
theorem rTensorFunctorIsoTensorRight_hom_app_tmul (P B : ModuleCat.{u} R) (b : B) (p : P) :
    (Hom.hom (B := MonoidalCategory.tensorObj B P) (P.rTensorFunctorIsoTensorRight.hom.app B) :
      _ →ₗ[R] _) (b ⊗ₜ p) = b ⊗ₜ[R] p :=
  (rfl)

/-- The inverse of the comparison with Mathlib's functor is the identity on pure tensors. -/
@[simp]
theorem rTensorFunctorIsoTensorRight_inv_app_tmul (P B : ModuleCat.{u} R) (b : B) (p : P) :
    (Hom.hom (A := MonoidalCategory.tensorObj B P) (P.rTensorFunctorIsoTensorRight.inv.app B) :
      _ →ₗ[R] _) (b ⊗ₜ p) = b ⊗ₜ[R] p :=
  (rfl)

end ModuleCat

namespace LinearMap

variable {R : Type u} [CommRing R] {P Q : Type w} [AddCommGroup P] [Module R P] [AddCommGroup Q]
  [Module R Q]

/-- The natural transformation from `B ↦ B ⊗[R] P` to `B ↦ B ⊗[R] Q` induced by `d : P → Q`, when
`P` and `Q` lie in one universe. -/
@[expose]
def rTensorFunctorMap (d : P →ₗ[R] Q) :
    rTensorFunctor.{u, v, w} R P ⟶ rTensorFunctor.{u, v, w} R Q where
  app B := ModuleCat.ofHom (d.lTensor B)
  naturality _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

@[simp]
theorem rTensorFunctorMap_app_hom (d : P →ₗ[R] Q) (B : ModuleCat.{v} R) :
    (d.rTensorFunctorMap.app B).hom = d.lTensor B :=
  (rfl)

end LinearMap
