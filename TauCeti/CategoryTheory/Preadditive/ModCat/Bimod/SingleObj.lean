/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.SingleObj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Bimodules over one-object categories

For rings `A` and `B` with `R`-algebra structures over a commutative semiring `R`, an `R`-central
bimodule over the one-object categories `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ`, whose modules are
the left `A`-modules and the left `B`-modules, is the same as a left module over `A ⊗[R] Bᵐᵒᵖ`,
that is, an `R`-central `(A, B)`-bimodule in the sense of Mathlib's `TensorProduct.Algebra.module`.

The equivalence `TauCeti.ModCat.LinearBimod.singleObjEquiv` sends a bimodule, a module over
`SingleObj Aᵐᵒᵖ ⊗_R (SingleObj Bᵐᵒᵖ)ᵒᵖ`, to its precomposition with the opposite of the inverse of
the equivalence `TauCeti.LinearTensor.singleObjMulOppositeEquiv` between that category and the
one-object category of `(A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ` (`CategoryTheory.Equivalence.restrictModCat`), and then
identifies modules over the latter with left `A ⊗[R] Bᵐᵒᵖ`-modules by
`TauCeti.moduleCatEquivModCat`. A bimodule `M` becomes its value at the unique pair of objects, on
which `a ⊗ₜ b` (for `a : A` and `b : Bᵐᵒᵖ`) acts by `M` applied to the morphism
`(LinearTensor.tmul (MulOpposite.op a) (Quiver.Hom.op b)).op` of the opposite category. The two
actions of `R` agree on bimodules over `LinearTensor R`, which is why the tensor product is taken
over `R`; at `R = ℤ` this describes all bimodules (`TauCeti.ModCat.Bimod`).

## Main results

* `TauCeti.ModCat.LinearBimod.singleObjEquiv`: the equivalence between `R`-central bimodules over
  `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ` and left `A ⊗[R] Bᵐᵒᵖ`-modules, with additive functor
  and inverse.
* `TauCeti.ModCat.LinearBimod.singleObjEquiv_inverse_obj_obj_map_tmul_apply_eq_smul_smul`: for a
  module `M` with commuting actions of `A` and `Bᵐᵒᵖ`, both compatible with the same `R`-module
  structure on `M`, the corresponding bimodule over the one-object categories lets
  `(LinearTensor.tmul (MulOpposite.op a) (Quiver.Hom.op b)).op` act by `m ↦ a • b • m`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §2, pp. 13–15: the
  tensor product of additive categories and its bimodules.
-/

public section

open CategoryTheory Opposite TensorProduct

namespace TauCeti.ModCat.LinearBimod

universe w

variable (R A B : Type*) [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

-- Exposed, as `TauCeti.moduleCatEquivModCat` is, so that the module associated to a bimodule `M`
-- has the value of `M` at the unique pair of objects as its underlying group definitionally.
/-- **`R`-central bimodules over one-object categories are modules over `A ⊗[R] Bᵐᵒᵖ`.** A bimodule
`M` over `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ` corresponds to its value at the unique pair of
objects, on which `a ⊗ₜ b` acts by `M` applied to
`(LinearTensor.tmul (MulOpposite.op a) (Quiver.Hom.op b)).op` ([Mitchell, §2]). -/
@[expose] noncomputable def singleObjEquiv :
    LinearBimod.{w} R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ) ≌ ModuleCat.{w} (A ⊗[R] Bᵐᵒᵖ) :=
  (LinearTensor.singleObjMulOppositeEquiv R A Bᵐᵒᵖ).restrictModCat.symm.trans
    (moduleCatEquivModCat _).symm

/-- The comparison from bimodules to modules over `A ⊗[R] Bᵐᵒᵖ` is additive on morphisms. -/
instance singleObjEquiv_additive : (singleObjEquiv.{w} R A B).functor.Additive := by
  -- The functor is the inverse of restriction followed by the inverse of `moduleCatEquivModCat`;
  -- both are inverses of additive equivalences, hence additive by `Equivalence.inverse_additive`.
  dsimp only [singleObjEquiv, Equivalence.trans_functor, Equivalence.symm_functor]
  infer_instance

/-- **`R`-central bimodules over `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ` are the left
`A ⊗[R] Bᵐᵒᵖ`-modules.** -/
theorem nonempty_singleObjEquiv :
    Nonempty (LinearBimod.{w} R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ) ≌
      ModuleCat.{w} (A ⊗[R] Bᵐᵒᵖ)) :=
  ⟨singleObjEquiv R A B⟩

variable {R A B}

/-- On the module associated to a bimodule `M`, an element `s` of `A ⊗[R] Bᵐᵒᵖ` acts by `M` applied
to the opposite of the endomorphism of the unique pair of objects corresponding to `op s`. -/
@[simp]
theorem singleObjEquiv_functor_obj_smul (M : LinearBimod.{w} R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ))
    (s : A ⊗[R] Bᵐᵒᵖ) (x : (singleObjEquiv R A B).functor.obj M) :
    s • x = (M.obj.map ((LinearTensor.singleObjMulOppositeEquiv R A Bᵐᵒᵖ).inverse.map
      (X := SingleObj.star _) (Y := SingleObj.star _) (MulOpposite.op s)).op).hom x :=
  -- The module is the value at the unique object of the restriction of `M`, on which `s` acts by
  -- the restriction applied to `op s`, that is, by `M` applied to the inverse comparison of `op s`.
  (moduleCatEquivModCat_inverse_obj_smul _ _ s x).trans
    (Equivalence.restrictModCat_inverse_obj_map_apply _ M _ x)

/-- The module morphism associated to a bimodule morphism is its component at the unique pair of
objects. -/
@[simp]
theorem singleObjEquiv_functor_map_hom_apply
    {M N : LinearBimod.{w} R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)} (φ : M ⟶ N)
    (x : (singleObjEquiv R A B).functor.obj M) :
    ((singleObjEquiv R A B).functor.map φ).hom x =
      (φ.hom.app (op ⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star Bᵐᵒᵖ)⟩)).hom x :=
  -- The forward functor restricts along the comparison, then takes the value at the unique object.
  (moduleCatEquivModCat_inverse_map_hom_apply _
    ((LinearTensor.singleObjMulOppositeEquiv R A Bᵐᵒᵖ).restrictModCat.inverse.map φ) x).trans <| by
      rw [Equivalence.restrictModCat_inverse_map_hom, Functor.whiskerLeft_app]
      -- The component is taken at the image of the unique object under the inverse comparison,
      -- which is the unique pair by `LinearTensor.singleObjMulOppositeEquiv_inverse_obj`. That
      -- lemma cannot be rewritten here, because `x` lives in the value of `M` at that image, so
      -- the motive is not type-correct; the two sides agree by unfolding the inverse comparison.
      rfl

/-- The bimodule associated to a left `A ⊗[R] Bᵐᵒᵖ`-module `N` has value `N` at every pair of
objects. -/
@[simp]
theorem singleObjEquiv_inverse_obj_obj_obj (N : ModuleCat.{w} (A ⊗[R] Bᵐᵒᵖ))
    (X : (LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ)ᵒᵖ) :
    ((singleObjEquiv R A B).inverse.obj N).obj.obj X = AddCommGrpCat.of N := by
  -- The inverse functor turns `N` into a module over the one-object category, then restricts it.
  simp [singleObjEquiv]

/-- The bimodule associated to a left `A ⊗[R] Bᵐᵒᵖ`-module `N` lets the opposite of a morphism `f`
act by the element of `A ⊗[R] Bᵐᵒᵖ` underlying the image of `f` under the forward comparison. -/
@[simp]
theorem singleObjEquiv_inverse_obj_obj_map (N : ModuleCat.{w} (A ⊗[R] Bᵐᵒᵖ))
    {X Y : (LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    ((singleObjEquiv R A B).inverse.obj N).obj.map f =
      AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom N (MulOpposite.unop
        ((LinearTensor.singleObjMulOppositeEquiv R A Bᵐᵒᵖ).functor.map f.unop))) :=
  -- The inverse functor turns `N` into a module over the one-object category and precomposes it
  -- with the opposite of the forward comparison, so `f` acts as the module-category lemma says on
  -- the opposite of the image of `f.unop`. The restriction and composition lemmas cannot be
  -- rewritten here: the right side is a morphism `N ⟶ N`, which has the type of the left side only
  -- because the value of the bimodule at every pair of objects is `N` by definition, so the motive
  -- of such a rewrite is not type-correct.
  moduleCatEquivModCat_functor_obj_obj_map (A ⊗[R] Bᵐᵒᵖ) N
    ((LinearTensor.singleObjMulOppositeEquiv R A Bᵐᵒᵖ).functor.map f.unop).op

/-- The bimodule morphism associated to a module morphism has the same underlying map at every
pair of objects. -/
@[simp]
theorem singleObjEquiv_inverse_map_hom_app {N N' : ModuleCat.{w} (A ⊗[R] Bᵐᵒᵖ)} (φ : N ⟶ N')
    (X : (LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ)ᵒᵖ) :
    ((singleObjEquiv R A B).inverse.map φ).hom.app X =
      AddCommGrpCat.ofHom φ.hom.toAddMonoidHom := by
  -- The inverse functor is the module-category functor followed by restriction along the
  -- comparison. `Equivalence.trans_inverse` and `Functor.comp_map` cannot be rewritten here: the
  -- right side is a morphism `N ⟶ N'`, which has the type of the left side only because the values
  -- of the two bimodules at `X` are `N` and `N'` by definition, so the motive of such a rewrite is
  -- not type-correct. `change` states the composite explicitly.
  change ((LinearTensor.singleObjMulOppositeEquiv R A Bᵐᵒᵖ).restrictModCat.functor.map
    ((moduleCatEquivModCat _).functor.map φ)).hom.app X = _
  rw [Equivalence.restrictModCat_functor_map_hom, Functor.whiskerLeft_app,
    moduleCatEquivModCat_functor_map_hom_app]

/-- **Mathlib's bimodules.** Let `M` carry commuting `R`-compatible actions of `A` and `Bᵐᵒᵖ`,
made a left `A ⊗[R] Bᵐᵒᵖ`-module by `TensorProduct.Algebra.module`. In the corresponding bimodule
over `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ`, the morphism
`(LinearTensor.tmul (MulOpposite.op a) (Quiver.Hom.op b)).op` acts by `m ↦ a • b • m`. -/
theorem singleObjEquiv_inverse_obj_obj_map_tmul_apply_eq_smul_smul (M : Type w) [AddCommGroup M]
    [Module R M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [IsScalarTower R A M]
    [IsScalarTower R Bᵐᵒᵖ M] (a : A) (b : Bᵐᵒᵖ) (m : M) :
    letI : Module (A ⊗[R] Bᵐᵒᵖ) M := TensorProduct.Algebra.module
    (((singleObjEquiv R A B).inverse.obj (ModuleCat.of (A ⊗[R] Bᵐᵒᵖ) M)).obj.map
        (LinearTensor.tmul (k := R) (X := SingleObj.star Aᵐᵒᵖ) (X' := SingleObj.star Aᵐᵒᵖ)
          (MulOpposite.op a) (Quiver.Hom.op (X := SingleObj.star Bᵐᵒᵖ)
            (Y := SingleObj.star Bᵐᵒᵖ) b)).op).hom m = a • b • m := by
  let _ : Module (A ⊗[R] Bᵐᵒᵖ) M := TensorProduct.Algebra.module
  rw [singleObjEquiv_inverse_obj_obj_map, Quiver.Hom.unop_op,
    LinearTensor.singleObjMulOppositeEquiv_functor_map_tmul, MulOpposite.unop_op]
  -- The pure tensor `a ⊗ₜ b` acts on `M` by `TensorProduct.Algebra.module`.
  exact TensorProduct.Algebra.smul_def a b m

end TauCeti.ModCat.LinearBimod
