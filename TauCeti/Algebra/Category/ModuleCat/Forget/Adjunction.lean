/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
import TauCeti.Algebra.Category.Grp.TorsionFree
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The adjoints of the functor forgetting a module structure

Let `Λ` be a ring, not necessarily commutative. The functor from `Λ`-modules to abelian groups which
forgets the module structure has a left adjoint, the extension of scalars `A ↦ Λ ⊗ A` along
`ℤ ⟶ Λ`, and a right adjoint, `A ↦ Hom(Λ, A)`. Mathlib's `ModuleCat.extendScalars` requires both
rings to be commutative, so the left adjoint is constructed here.

Extension of scalars does not preserve injective maps, but it preserves the inclusion of the kernel
of a morphism to a torsion-free abelian group.

## Main declarations

* `ModuleCat.extendScalarsInt Λ`: extension of scalars from abelian groups to `Λ`-modules.
* `ModuleCat.extendScalarsIntAdj Λ`: it is left adjoint to `forget₂ (ModuleCat Λ) AddCommGrpCat`.
* `ModuleCat.mono_extendScalarsInt_map`: it preserves the injectivity of kernels of morphisms to
  torsion-free abelian groups.
* `CategoryTheory.isLeftAdjoint_forget₂_moduleCat`,
  `CategoryTheory.isRightAdjoint_forget₂_moduleCat`: `forget₂ (ModuleCat R) AddCommGrpCat` is a left
  and a right adjoint.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe w

namespace ModuleCat

variable (Λ : Type w) [Ring Λ]

/-- Extension of scalars `A ↦ Λ ⊗ A` from abelian groups to `Λ`-modules. -/
@[expose]
def extendScalarsInt : AddCommGrpCat.{w} ⥤ ModuleCat.{w} Λ where
  obj A := .of Λ (Λ ⊗[ℤ] A)
  map f := ModuleCat.ofHom (AlgebraTensorModule.map LinearMap.id f.hom.toIntLinearMap)
  map_id A := by
    ext : 1
    exact AlgebraTensorModule.map_id
  map_comp f g := by
    ext : 1
    exact AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- Extension of scalars of `f` sends `r ⊗ a` to `r ⊗ f a`. -/
@[simp]
lemma extendScalarsInt_map_tmul {A B : AddCommGrpCat.{w}} (f : A ⟶ B) (r : Λ) (a : A) :
    (extendScalarsInt Λ).map f (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] f a :=
  (rfl)

/-- Extension of scalars is left adjoint to the functor forgetting the module structure. -/
def extendScalarsIntAdj : extendScalarsInt Λ ⊣ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} :=
  Adjunction.mkOfHomEquiv
    { homEquiv A M :=
        { toFun f := AddCommGrpCat.ofHom
            (f.hom.toAddMonoidHom.comp (TensorProduct.mk ℤ Λ A 1).toAddMonoidHom)
          invFun g := ModuleCat.ofHom (AlgebraTensorModule.lift
            ((LinearMap.toSpanSingleton Λ (A →ₗ[ℤ] M) (AddMonoidHom.toIntLinearMap g.hom))))
          left_inv f := by
            ext : 1
            refine AlgebraTensorModule.ext fun r a ↦ ?_
            exact (f.hom.map_smul r (1 ⊗ₜ a)).symm.trans
              (congrArg (fun s : Λ ↦ f.hom (s ⊗ₜ[ℤ] a)) (mul_one r))
          right_inv g := by
            ext a
            exact one_smul Λ (show M from g.hom a) }
      homEquiv_naturality_left_symm f g := by
        ext : 1
        exact AlgebraTensorModule.ext fun _ _ ↦ rfl
      homEquiv_naturality_right f g := rfl }

/-- The additive map corresponding to `f : Λ ⊗ A ⟶ M` under the adjunction is `a ↦ f (1 ⊗ a)`. -/
@[simp]
lemma extendScalarsIntAdj_homEquiv_apply {A : AddCommGrpCat.{w}} {M : ModuleCat.{w} Λ}
    (f : (extendScalarsInt Λ).obj A ⟶ M) (a : A) :
    dsimp% (extendScalarsIntAdj Λ).homEquiv A M f a = f ((1 : Λ) ⊗ₜ[ℤ] a) := by
  simp only [extendScalarsIntAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The `Λ`-linear map corresponding to `g : A ⟶ M` under the adjunction sends `r ⊗ a` to
`r • g a`. -/
@[simp]
lemma extendScalarsIntAdj_homEquiv_symm_apply_tmul {A : AddCommGrpCat.{w}} {M : ModuleCat.{w} Λ}
    (g : A ⟶ (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).obj M) (r : Λ) (a : A) :
    -- `g a` has the type of the underlying abelian group of `M`, so `•` needs its types explicitly.
    dsimp% ((extendScalarsIntAdj Λ).homEquiv A M).symm g (r ⊗ₜ[ℤ] a) =
      @HSMul.hSMul Λ M M _ r (g a) := by
  simp only [extendScalarsIntAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- If `f : X₁ ⟶ X₂` is injective and is the kernel of a morphism to a torsion-free abelian group,
then `Λ ⊗ X₁ ⟶ Λ ⊗ X₂` is injective: the image of the morphism is torsion-free, hence flat. -/
lemma mono_extendScalarsInt_map {S : ShortComplex AddCommGrpCat.{w}} (hS : S.Exact) [Mono S.f]
    (h : ObjectProperty.torsionFree _ S.X₃) : Mono ((extendScalarsInt Λ).map S.f) := by
  have : Module.IsTorsionFree ℤ S.X₃ := (ObjectProperty.torsionFree_addCommGrpCat_iff _).1 h
  let g := S.g.hom.toIntLinearMap
  exact (ModuleCat.mono_iff_injective _).2 (LinearMap.lTensor_injective_of_exact_of_flat
    g.rangeRestrict g.surjective_rangeRestrict S.f.hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective S.f).1 inferInstance)
    (fun x ↦ Subtype.ext_iff.trans ((ShortComplex.ab_exact_iff_function_exact _).1 hS x)) Λ)

end ModuleCat

namespace CategoryTheory

/-- The functor forgetting the module structure is a left adjoint: its right adjoint is
`M ↦ Hom(R, M)`. -/
instance isLeftAdjoint_forget₂_moduleCat (R : Type w) [Ring R] :
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj.{w} (Int.castRingHom R)).comp
    (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.toAdjunction).ofNatIsoLeft
      (NatIso.ofComponents fun _ ↦ Iso.refl _) |>.isLeftAdjoint

/-- The functor forgetting the module structure is a right adjoint: its left adjoint is the
extension of scalars `ModuleCat.extendScalarsInt`. -/
instance isRightAdjoint_forget₂_moduleCat (R : Type w) [Ring R] :
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).IsRightAdjoint :=
  (ModuleCat.extendScalarsIntAdj R).isRightAdjoint

end CategoryTheory
