/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj

import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual
-- The universe lifts compare `R`-actions through `algebraMap` (`moduleRight`, `moduleLeft`) on
-- `ULift M` with those lifted from `M`, and act on values of `homRight` by conjugation; both
-- comparisons hold by unfolding these definitions.
import all TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor
import all TauCeti.LinearAlgebra.TensorProduct.Balanced.HomRight

/-!
# The tensor–Hom adjunction `- ⊗_A N ⊣ Hom_R(N, -)`

Let `A` be an algebra over a commutative ring `R` and `N` a left `A`-module. This file proves that
the balanced tensor product `- ⊗_A N : ModuleCat Aᵐᵒᵖ ⥤ ModuleCat R` is left adjoint to the functor
`Hom_R(N, -) : ModuleCat R ⥤ ModuleCat Aᵐᵒᵖ` of `TauCeti.BalancedTensorProduct.homRight`
(`TauCeti.BalancedTensorProduct.homRightAdjunction`), for any universe of modules and with no
smallness assumption on `A`. A map `h : M ⊗_A N ⟶ E` corresponds to `m ↦ (n ↦ h (m ⊗ n))`, the unit
is coevaluation `m ↦ (n ↦ m ⊗ n)`, and the counit is evaluation `f ⊗ n ↦ f n`. Both functors are
`R`-linear, so the correspondence is the `R`-linear equivalence
`Hom_R(M ⊗_A N, E) ≃ₗ[R] Hom_{Aᵐᵒᵖ}(M, Hom_R(N, E))` given by the generic
`CategoryTheory.Adjunction.homLinearEquiv`. In particular `- ⊗_A N` preserves colimits,
and so it is right exact.

The adjunction is not proved directly at the level of rings. Over the one-object category
`SingleObj Aᵐᵒᵖ`, the balanced tensor product is the `R`-linear coend tensor product
(`TauCeti.BalancedTensorProduct.functorLinearIso`) and `Hom_R(N, E)` is the dual
`ModCat.dual R E` of the module given by `N` (`TauCeti.BalancedTensorProduct.homRightSingleObjIso`),
so the correspondence is the tensor–dual correspondence `TauCeti.ModCat.linearTensorDualHomEquiv`
for modules over a linear category. That comparison needs `A` to be small relative to the module
universe, so it gives the adjunction for `ULift N` in the universe `max v u`, and the adjunction for
`N` itself is restricted from it along the fully faithful universe lifts `ModuleCat.uliftFunctor`,
which commute with both functors (for `- ⊗_A N`, by `TauCeti.BalancedTensorProduct.ulift`). This
universe-lifting argument follows the one for the bimodule tensor–Hom adjunction
`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. II,
  Proposition 5.2′, p. 28: in the situation `(A_Λ, _ΛB_Γ, C_Γ)`, there is a natural isomorphism
  `Hom_Λ(A, Hom_Γ(B, C)) ≅ Hom_Γ(A ⊗_Λ B, C)` sending `φ` to `a ⊗ b ↦ (φ a) b`. Here `Λ = A`,
  `B = N` and `Γ = R`.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe v u t

namespace TauCeti.BalancedTensorProduct

attribute [local instance] moduleLeft isScalarTower_moduleLeft homRightModule

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A] (N : ModuleCat.{v} A)

section Small

variable [Small.{v} A]

/-- The bijection `Hom_R(M ⊗_A N, E) ≃ Hom_{Aᵐᵒᵖ}(M, Hom_R(N, E))` when `A` is small, transported
from the tensor–dual correspondence `ModCat.linearTensorDualHomEquiv` over `SingleObj Aᵐᵒᵖ`. -/
private def smallHomEquiv (M : ModuleCat.{v} Aᵐᵒᵖ) (E : ModuleCat.{v} R) :
    (((functor R A).obj M).obj N ⟶ E) ≃ (M ⟶ (homRight R A N).obj E) :=
  (((functorLinearIso R A).app M).app N).homFromEquiv.trans <|
    (ModCat.linearTensorDualHomEquiv R E).trans <|
      (homRightSingleObjIso N E).homToEquiv.trans
        (moduleCatMulOppositeEquivModCatOp.{v} A).fullyFaithfulFunctor.homEquiv.symm

private theorem smallHomEquiv_apply_hom_apply_apply (M : ModuleCat.{v} Aᵐᵒᵖ)
    (E : ModuleCat.{v} R) (h : ((functor R A).obj M).obj N ⟶ E) (m : M) (n : N) :
    letI := moduleRight R M
    (smallHomEquiv R N M E h).hom m n = h.hom (tmul R A m n) := by
  let F := (moduleCatMulOppositeEquivModCatOp.{v} A).functor
  let X : (SingleObj Aᵐᵒᵖ)ᵒᵖᵒᵖ := op (op (SingleObj.star Aᵐᵒᵖ))
  -- `F` is the identity on underlying maps, and it sends `smallHomEquiv h` to the map into the
  -- dual given by the tensor–dual correspondence, followed by `homRightSingleObjIso`.
  have hmap : (smallHomEquiv R N M E h).hom m = (F.map (smallHomEquiv R N M E h)).hom.app X m := by
    rw [moduleCatMulOppositeEquivModCatOp_functor_map_hom_app]
    exact (AddCommGrpCat.ofHom_apply (smallHomEquiv R N M E h).hom.toAddMonoidHom m).symm
  rw [hmap]
  simp only [smallHomEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_symm_apply,
    Functor.FullyFaithful.map_preimage, Iso.homToEquiv_apply,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- The value of a composite of group homomorphisms is the iterated value, by definition.
  refine (homRightSingleObjIso_hom_hom_app_apply N E X
    (((ModCat.linearTensorDualHomEquiv R E)
      ((((functorLinearIso R A).app M).app N).homFromEquiv h)).hom.app X m) n).trans ?_
  refine (ModCat.linearTensorDualHomEquiv_apply R E
    ((((functorLinearIso R A).app M).app N).homFromEquiv h) (SingleObj.star Aᵐᵒᵖ) m n).trans ?_
  exact congrArg h.hom ((functorLinearIso_inv_app_app_apply R M N (ModCat.tmul _ m n)).trans
    (tensorObjForgetIso_inv_tmul R M N m n))

/-- The tensor–Hom adjunction when `A` is small, with the bijection `smallHomEquiv`. -/
private def smallAdjunction : (functor R A).flip.obj N ⊣ homRight R A N :=
  Adjunction.mkOfHomEquiv
    { homEquiv M E := smallHomEquiv R N M E
      homEquiv_naturality_left_symm {M M' E} f h := by
        obtain ⟨h, rfl⟩ := (smallHomEquiv R N M' E).surjective h
        rw [Equiv.symm_apply_eq]
        let := moduleRight R M
        let := moduleRight R M'
        ext m : 2
        refine homRight_obj_ext R fun n ↦ ?_
        refine (smallHomEquiv_apply_hom_apply_apply R N M' E h (f.hom m) n).trans ?_
        refine Eq.trans ?_ (smallHomEquiv_apply_hom_apply_apply R N M E _ m n).symm
        rw [Equiv.symm_apply_apply]
        exact congrArg h.hom (tensorHom_tmul R f (𝟙 N) m n).symm
      homEquiv_naturality_right {M E E'} h g := by
        let := moduleRight R M
        ext m : 2
        refine homRight_obj_ext R fun n ↦ ?_
        exact (smallHomEquiv_apply_hom_apply_apply R N M E' (h ≫ g) m n).trans
          ((congrArg g.hom (smallHomEquiv_apply_hom_apply_apply R N M E h m n).symm).trans
            (homRight_map_hom_apply_apply R N g _ n).symm) }

private theorem smallAdjunction_unit_app_hom_apply_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (m : M)
    (n : N) :
    letI := moduleRight R M
    ModuleCat.Hom.hom (A := M) (B := (homRight R A N).obj (tensorObj R M N))
      ((smallAdjunction R N).unit.app M) m n = tmul R A m n := by
  rw [smallAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  exact smallHomEquiv_apply_hom_apply_apply R N M _ (𝟙 _) m n

end Small

section ULift

/-- Lifting universes commutes with `- ⊗_A N`: `ULift M ⊗_A ULift N ≅ ULift (M ⊗_A N)`. -/
private def uliftTensorIso :
    ModuleCat.uliftFunctor.{u} Aᵐᵒᵖ ⋙
        (functor.{max v u} R A).flip.obj ((ModuleCat.uliftFunctor.{u} A).obj N) ≅
      (functor.{v} R A).flip.obj N ⋙ ModuleCat.uliftFunctor.{u} R :=
  NatIso.ofComponents (fun M ↦
    letI := moduleRight R M
    haveI := isScalarTower_moduleRight R M
    (ulift.{u} (k := R) (A := A) (M := M) (N := N)).toModuleIso)
    fun {M M'} f ↦ by
      let := moduleRight R M
      let := moduleRight R M'
      refine tensorObj_hom_ext R fun m n ↦ ?_
      -- `simp` and `rw` cannot evaluate the composites here: `ModuleCat.comp_apply` and
      -- `ModuleCat.hom_comp` do not fire, since the values of the composite functors carry the
      -- module structures of `ModuleCat.of` rather than the `R`-actions `moduleRight` on `M`
      -- and `ULift M`, so the goal is not type-correct at instance transparency. By definition,
      -- the two composites are the following maps of underlying elements.
      change ulift (tensorHom R ((ModuleCat.uliftFunctor.{u} Aᵐᵒᵖ).map f) (𝟙 _) (tmul R A m n)) =
        ULift.up (tensorHom R f (𝟙 N) (ulift (tmul R A m n)).down)
      -- `rw` cannot rewrite with `ulift_tmul` here: the `R`-actions on `ULift M` lifted from `M`
      -- and through `algebraMap` agree only up to unfolding, so the steps are chained instead.
      refine (congrArg ulift (tensorHom_tmul R _ (𝟙 _) m n)).trans ?_
      refine (ulift_tmul _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z ↦ ULift.up (tensorHom R f (𝟙 N) (ULift.down z)))
        (ulift_tmul m n)).symm
      exact congrArg ULift.up (tensorHom_tmul R f (𝟙 N) m.down n.down).symm

/-- Lifting universes commutes with `Hom_R(N, -)`: `Hom_R(ULift N, ULift E) ≅ ULift Hom_R(N, E)`,
by conjugating with `ULift.up`. -/
private def uliftHomRightIso :
    ModuleCat.uliftFunctor.{u} R ⋙ homRight.{max v u} R A ((ModuleCat.uliftFunctor.{u} A).obj N) ≅
      homRight.{v} R A N ⋙ ModuleCat.uliftFunctor.{u} Aᵐᵒᵖ :=
  NatIso.ofComponents (fun _ ↦ LinearEquiv.toModuleIso <| AddEquiv.toLinearEquiv
    ((LinearEquiv.arrowCongrAddEquiv ULift.moduleEquiv ULift.moduleEquiv).trans
      AddEquiv.ulift.symm)
    -- On both sides `a` acts by precomposition with `a.unop • -`, and `A` acts on `ULift N`
    -- through `ULift.down`.
    fun _ _ ↦ rfl)
    -- Both functors act by postcomposition, which commutes with conjugation by `ULift.up`.
    fun _ ↦ rfl

/-- `uliftHomRightIso` conjugates with `ULift.up`. -/
private theorem uliftHomRightIso_hom_app_down_apply (E : ModuleCat.{v} R)
    (f : (homRight R A ((ModuleCat.uliftFunctor.{u} A).obj N)).obj
      ((ModuleCat.uliftFunctor.{u} R).obj E)) (n : N) :
    (ULift.down ((uliftHomRightIso R N).hom.app E f) : (homRight R A N).obj E) n =
      ULift.down (f (ULift.up n)) :=
  (rfl)

end ULift

section Adjunction

/-- **The tensor–Hom adjunction for the balanced tensor product.** For an `R`-algebra `A` and a
left `A`-module `N`, the balanced tensor product `- ⊗_A N : ModuleCat Aᵐᵒᵖ ⥤ ModuleCat R` is left
adjoint to `Hom_R(N, -) : ModuleCat R ⥤ ModuleCat Aᵐᵒᵖ`, with no smallness assumption on `A`. Its
bijection sends `h : M ⊗_A N ⟶ E` to `m ↦ (n ↦ h (m ⊗ n))`
(`homRightAdjunction_homEquiv_apply_hom_apply_apply`), its unit sends `m` to `n ↦ m ⊗ n`
(`homRightAdjunction_unit_app_hom_apply_apply`), and its counit sends `f ⊗ n` to `f n`
(`homRightAdjunction_counit_app_hom_tmul`). -/
def homRightAdjunction : (functor R A).flip.obj N ⊣ homRight R A N :=
  (smallAdjunction R ((ModuleCat.uliftFunctor.{u} A).obj N)).restrictFullyFaithful
    (ModuleCat.fullyFaithfulUliftFunctor Aᵐᵒᵖ) (ModuleCat.fullyFaithfulUliftFunctor R)
    (uliftTensorIso R N) (uliftHomRightIso R N)

/-- The unit of `- ⊗_A N ⊣ Hom_R(N, -)` sends `m` to `n ↦ m ⊗ n`. -/
@[simp]
theorem homRightAdjunction_unit_app_hom_apply_apply (M : ModuleCat.{v} Aᵐᵒᵖ) (m : M) (n : N) :
    letI := moduleRight R M
    ModuleCat.Hom.hom (A := M) (B := (homRight R A N).obj (((functor R A).obj M).obj N))
      ((homRightAdjunction R N).unit.app M) m n = tmul R A m n := by
  have h := ConcreteCategory.congr_hom
    (Adjunction.map_restrictFullyFaithful_unit_app
      (smallAdjunction R ((ModuleCat.uliftFunctor.{u} A).obj N))
      (ModuleCat.fullyFaithfulUliftFunctor Aᵐᵒᵖ) (ModuleCat.fullyFaithfulUliftFunctor R)
      (uliftTensorIso R N) (uliftHomRightIso R N) M)
      (ULift.up m : (ModuleCat.uliftFunctor.{u} Aᵐᵒᵖ).obj M) |>.trans
    ((ModuleCat.comp_apply _ _ _).trans (ModuleCat.comp_apply _ _ _))
  refine (congrArg (fun f ↦ (ULift.down f : (homRight R A N).obj (tensorObj R M N)) n) h).trans ?_
  -- `rw` cannot make these steps: the rewritten goal is not type correct, as `ULift.up m` has type
  -- `ULift M` rather than that of an object of `ModuleCat`, so the steps are chained instead.
  refine (uliftHomRightIso_hom_app_down_apply R N _ _ n).trans ?_
  refine (congrArg ULift.down (homRight_map_hom_apply_apply R _ _ _ _)).trans ?_
  refine (congrArg (fun z ↦ ULift.down ((uliftTensorIso R N).hom.app M |>.hom z))
    (smallAdjunction_unit_app_hom_apply_apply R _ ((ModuleCat.uliftFunctor.{u} Aᵐᵒᵖ).obj M)
      (ULift.up m) (ULift.up n))).trans ?_
  exact congrArg ULift.down (ulift_tmul (ULift.up m) (ULift.up n))

/-- Under `- ⊗_A N ⊣ Hom_R(N, -)`, a map `h : M ⊗_A N ⟶ E` corresponds to the map sending `m` to
`n ↦ h (m ⊗ n)`. -/
@[simp]
theorem homRightAdjunction_homEquiv_apply_hom_apply_apply {M : ModuleCat.{v} Aᵐᵒᵖ}
    {E : ModuleCat.{v} R} (h : ((functor R A).obj M).obj N ⟶ E) (m : M) (n : N) :
    letI := moduleRight R M
    dsimp% only [Functor.flip_obj_obj]
      (((homRightAdjunction R N).homEquiv M E h).hom m n = h.hom (tmul R A m n)) := by
  rw [Adjunction.homEquiv_unit, ModuleCat.comp_apply, homRight_map_hom_apply_apply]
  exact congrArg h.hom (homRightAdjunction_unit_app_hom_apply_apply R N M m n)

/-- Under `- ⊗_A N ⊣ Hom_R(N, -)`, a map `f : M ⟶ Hom_R(N, E)` corresponds to the map sending
`m ⊗ n` to `f m n`. -/
@[simp]
theorem homRightAdjunction_homEquiv_symm_apply_hom_tmul {M : ModuleCat.{v} Aᵐᵒᵖ}
    {E : ModuleCat.{v} R} (f : M ⟶ (homRight R A N).obj E) (m : M) (n : N) :
    letI := moduleRight R M
    dsimp% only [Functor.flip_obj_obj]
      ((((homRightAdjunction R N).homEquiv M E).symm f).hom (tmul R A m n) = f.hom m n) := by
  rw [← homRightAdjunction_homEquiv_apply_hom_apply_apply, Equiv.apply_symm_apply]

/-- The counit of `- ⊗_A N ⊣ Hom_R(N, -)` is evaluation: it sends `f ⊗ n` to `f n`. -/
@[simp]
theorem homRightAdjunction_counit_app_hom_tmul (E : ModuleCat.{v} R)
    (f : (homRight R A N).obj E) (n : N) :
    letI := moduleRight R ((homRight R A N).obj E)
    dsimp% only [Functor.comp_obj, Functor.id_obj, Functor.flip_obj_obj]
      (((homRightAdjunction R N).counit.app E).hom (tmul R A f n) = f n) := by
  rw [← Adjunction.homEquiv_symm_id]
  exact homRightAdjunction_homEquiv_symm_apply_hom_tmul R N (𝟙 _) f n

/-- `- ⊗_A N` is a left adjoint, so it preserves colimits: the balanced tensor product is right
exact in the right-module variable. -/
instance : ((functor R A).flip.obj N).IsLeftAdjoint :=
  (homRightAdjunction R N).isLeftAdjoint

section Linear

open scoped ModuleCat.Algebra

/-- `Hom_R(N, -)` is `R`-linear, for the `R`-linear structure `ModuleCat.Algebra.instLinear` of
`ModuleCat Aᵐᵒᵖ`, as the right adjoint of the `R`-linear functor `- ⊗_A N`. In particular the
tensor–Hom correspondence is the `R`-linear equivalence
`Hom_R(M ⊗_A N, E) ≃ₗ[R] Hom_{Aᵐᵒᵖ}(M, Hom_R(N, E))` given by
`(homRightAdjunction R N).homLinearEquiv R M E`. -/
instance : (homRight R A N).Linear R :=
  (homRightAdjunction R N).right_adjoint_linear R

end Linear

end Adjunction

end TauCeti.BalancedTensorProduct
