/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.CategoryTheory.Linear.FreeCoyoneda
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Lifted free representables

The projective modules on covariant representables continue to represent evaluation
when the coefficient modules live in a larger universe than the morphisms and ring.
This permits the use of injective resolutions in the larger diagram category.
-/

public noncomputable section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.freeCoyoneda

variable {C : Type u} [Category.{v} C] (R : Type v) [CommRing R]

/-- The free module on a small type in a larger universe of modules. -/
abbrev liftedFree : Type v ⥤ ModuleCat.{max v w} R :=
  ModuleCat.free R ⋙ ModuleCat.uliftFunctor.{w} R

/-- Lifted free modules on representable functors. -/
abbrev lifted (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ C ⥤ ModuleCat.{max v w} R :=
  coyoneda ⋙ (Functor.whiskeringRight C _ _).obj (liftedFree R)

variable {R}

/-- An element of the distinguished basis. -/
abbrev basis {I : Type v} (i : I) : (liftedFree.{v, w} R).obj I :=
  ULift.up (ModuleCat.freeMk i)

theorem basis_ext {I : Type v} {M : ModuleCat.{max v w} R}
    {f g : (liftedFree.{v, w} R).obj I ⟶ M}
    (h : ∀ i, f (basis i) = g (basis i)) : f = g := by
  let e := ULift.moduleEquiv.{v,v,w} (R := R) (M := I →₀ R)
  have he : f.hom.comp e.symm.toLinearMap = g.hom.comp e.symm.toLinearMap :=
    Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring (h i)
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun he (e x))

/-- The lifted free module universal map. -/
@[expose] def desc {I : Type v} {M : ModuleCat.{max v w} R} (f : I → M) :
    (liftedFree.{v, w} R).obj I ⟶ M :=
  ModuleCat.ofHom ((Finsupp.lift M R I f).comp
    (ULift.moduleEquiv.{v,v,w} (R := R) (M := I →₀ R)).toLinearMap)

theorem desc_basis {I : Type v} {M : ModuleCat.{max v w} R} (f : I → M) (i : I) :
    desc f (basis i) = f i := by
  change Finsupp.lift M R I f (Finsupp.single i 1) = f i
  rw [Finsupp.lift_apply, Finsupp.sum_single_index, one_smul]
  exact zero_smul _ _

theorem map_basis {I J : Type v} (f : I ⟶ J) (i : I) :
    (liftedFree.{v, w} R).map f (basis i) = basis (f i) :=
  congrArg ULift.up (ModuleCat.free_map_apply (R := R) f i)

variable {X Y Z : C} {F G : C ⥤ ModuleCat.{max v w} R}

theorem lifted_map_basis (g : Y ⟶ Z) (f : X ⟶ Y) :
    ((lifted.{u, v, w} R C).obj (op X)).map g (basis f) = basis (f ≫ g) :=
  map_basis _ _

theorem lifted_map_app_basis (g : X ⟶ Y) (f : Y ⟶ Z) :
    ((lifted.{u, v, w} R C).map g.op).app Z (basis f) = basis (g ≫ f) :=
  map_basis _ _

/-- Evaluation in the larger category of coefficient modules. -/
@[expose] def liftedHomEquiv (X : C) (F : C ⥤ ModuleCat.{max v w} R) :
    ((lifted.{u, v, w} R C).obj (op X) ⟶ F) ≃ₗ[R] F.obj X where
  toFun φ := φ.app X (basis (𝟙 X))
  invFun x :=
    { app Y := desc fun f : X ⟶ Y ↦ F.map f x
      naturality Y Z g := by
        apply basis_ext
        intro f
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, lifted_map_basis,
          desc_basis, desc_basis]
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_comp f g)) x }
  left_inv φ := by
    apply NatTrans.ext
    funext Y
    apply basis_ext
    intro f
    have h := ConcreteCategory.congr_hom (φ.naturality f) (basis (𝟙 X))
    rw [ConcreteCategory.comp_apply, lifted_map_basis, Category.id_comp,
      ConcreteCategory.comp_apply] at h
    exact (desc_basis _ f).trans h.symm
  right_inv x := (desc_basis _ (𝟙 X)).trans (ConcreteCategory.congr_hom (F.map_id X) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem liftedHomEquiv_map_comp (g : X ⟶ Y)
    (φ : (lifted.{u, v, w} R C).obj (op X) ⟶ F) :
    liftedHomEquiv Y F ((lifted R C).map g.op ≫ φ) = F.map g (liftedHomEquiv X F φ) := by
  have h := ConcreteCategory.congr_hom (φ.naturality g) (basis (𝟙 X))
  rw [ConcreteCategory.comp_apply, lifted_map_basis, Category.id_comp,
    ConcreteCategory.comp_apply] at h
  change φ.app Y (((lifted R C).map g.op).app Y (basis (𝟙 Y))) = _
  rw [lifted_map_app_basis, Category.comp_id]
  exact h

instance projective_lifted (X : C) : Projective ((lifted.{u, v, w} R C).obj (op X)) where
  factors {E F} φ e he := by
    obtain ⟨x, hx⟩ :=
      (ModuleCat.epi_iff_surjective (e.app X)).mp inferInstance (liftedHomEquiv X F φ)
    refine ⟨(liftedHomEquiv X E).symm x, (liftedHomEquiv X F).injective ?_⟩
    change e.app X ((liftedHomEquiv X E) ((liftedHomEquiv X E).symm x)) = liftedHomEquiv X F φ
    rw [LinearEquiv.apply_symm_apply, hx]

end CategoryTheory.freeCoyoneda
