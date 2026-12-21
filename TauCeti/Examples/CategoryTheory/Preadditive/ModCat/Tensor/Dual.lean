/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CharacterModule
public import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Tests: Lambek's dual test needs injective coefficients

Let `C` be an essentially small `R`-linear category, `F` a left `C`-module, and `E` an `R`-module
with pointwise dual `F^E = TauCeti.ModCat.dual R E F`. For a morphism `i : G ⟶ G'` of right
modules, Lambek's test (`TauCeti.ModCat.mono_tensor_map_iff_surjective_comp_dual`) says that,
when `E` is an injective cogenerator, `i ⊗_C F` is a monomorphism exactly when every morphism
`G ⟶ F^E` extends along `i`. This file shows that the injectivity of `E` cannot be dropped, over
the ring `ℤ` viewed as the one-object category `SingleObj ℤᵐᵒᵖ`, whose modules are abelian groups.

Take for `E` the abelian group `ℚ ⧸ ℤ × ℤ` (`TauCeti.LambekDualChecks.coefficients`), with `ℚ ⧸ ℤ`
realized as `AddCircle (1 : ℚ)`. It is a cogenerator, since it contains the cogenerator `ℚ ⧸ ℤ`
(`TauCeti.LambekDualChecks.isCoseparator_coefficients`). Let `F` and `G` be the left and the right
regular module, the representable modules at the unique object, and let `i = 2 • 𝟙 G`.

* `i ⊗_C F` is a monomorphism (`TauCeti.LambekDualChecks.mono_tensor_map_two_smul_id`): `F` is
  projective, so tensoring with it preserves monomorphisms, and `i` is injective because `ℤ` is
  torsion free.
* Not every morphism `G ⟶ F^E` extends along `i`
  (`TauCeti.LambekDualChecks.not_surjective_comp_dual_two_smul_id`): by the Yoneda lemma, the
  morphisms `G ⟶ F^E` are the linear maps `F(∗) = ℤ → E`, that is, the elements of `E`, and
  precomposition with `i` is multiplication by `2`, which misses `(0, 1)`.

So `E` is a cogenerator for which Lambek's test fails
(`TauCeti.LambekDualChecks.exists_isCoseparator_mono_tensor_map_not_surjective_comp_dual`), and
consequently `E` is not injective (`TauCeti.LambekDualChecks.not_injective_coefficients`). With the
injective cogenerator `ℚ ⧸ ℤ` in place of `E` the same morphism does pass the test, by the final
example of this file.

## References

* J. Lambek, *A module is flat if and only if its character module is injective*, Canad. Math.
  Bull. 7 (1964), 237–243, Proposition 1, p. 241, for the test with the coefficient group
  `ℚ ⧸ ℤ`.
-/

public section

open CategoryTheory Opposite TauCeti.ModCat

namespace TauCeti.LambekDualChecks

/-- The abelian group `ℚ ⧸ ℤ × ℤ`, a cogenerator of abelian groups that is not injective. -/
noncomputable abbrev coefficients : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (AddCircle (1 : ℚ) × ℤ)

/-- The left regular module of `ℤ`, the representable module at the unique object of
`SingleObj ℤᵐᵒᵖ`. -/
noncomputable abbrev leftRegular : ModCat.{0} (SingleObj ℤᵐᵒᵖ) :=
  (ModCat.yoneda (SingleObj ℤᵐᵒᵖ)).obj (SingleObj.star _)

/-- The right regular module of `ℤ`, the representable right module at the unique object of
`SingleObj ℤᵐᵒᵖ`. -/
noncomputable abbrev rightRegular : ModCat.{0} (SingleObj ℤᵐᵒᵖ)ᵒᵖ :=
  (ModCat.yoneda (SingleObj ℤᵐᵒᵖ)ᵒᵖ).obj (op (SingleObj.star _))

/-- The group `ℚ ⧸ ℤ × ℤ` is a cogenerator of abelian groups: it contains the cogenerator
`ℚ ⧸ ℤ` as its first factor. -/
theorem isCoseparator_coefficients : IsCoseparator coefficients := by
  let i : ModuleCat.of ℤ (ULift.{0} (AddCircle (1 : ℚ))) ⟶ coefficients :=
    ModuleCat.ofHom ((LinearMap.inl ℤ _ ℤ).comp ULift.moduleEquiv.toLinearMap)
  have : Mono i := (ModuleCat.mono_iff_injective i).2 fun x y h ↦
    ULift.ext (congrArg Prod.fst h)
  exact ModuleCat.isCoseparator_uliftAddCircle.of_mono i

/-- Multiplication by `2` on the right regular module of `ℤ` is a monomorphism, since `ℤ` is
torsion free. -/
private theorem mono_two_smul_id : Mono ((2 : ℤ) • 𝟙 rightRegular) := by
  have hX (X : (SingleObj ℤᵐᵒᵖ)ᵒᵖᵒᵖ) : Mono (((2 : ℤ) • 𝟙 rightRegular).hom.app X) := by
    apply ConcreteCategory.mono_of_injective
    intro x y hxy
    simp only [ObjectProperty.zsmul_hom, ObjectProperty.FullSubcategory.id_hom, NatTrans.app_smul,
      NatTrans.id_app, AddCommGrpCat.hom_zsmul, AddCommGrpCat.hom_id, smul_apply,
      AddMonoidHom.id_apply] at hxy
    have h2 : Function.Injective (fun z : ℤᵐᵒᵖ ↦ (2 : ℤ) • z) :=
      smul_right_injective _ two_ne_zero
    -- The values of the right regular module are opposite morphisms, so the cancellation is
    -- carried out after `Quiver.Hom.unop`, in the morphisms `ℤᵐᵒᵖ` of `SingleObj ℤᵐᵒᵖ`.
    apply Quiver.Hom.unop_inj
    apply h2
    exact (unop_zsmul _ 2 x).symm.trans ((congrArg Quiver.Hom.unop hxy).trans (unop_zsmul _ 2 y))
  have : Mono ((2 : ℤ) • 𝟙 rightRegular).hom := NatTrans.mono_of_mono_app _
  exact (additiveFunctor (SingleObj ℤᵐᵒᵖ)ᵒᵖᵒᵖ AddCommGrpCat.{0}).ι.mono_of_mono_map this

/-- Tensoring multiplication by `2` on the right regular module of `ℤ` with the left regular
module gives a monomorphism. -/
theorem mono_tensor_map_two_smul_id :
    Mono ((tensor.map ((2 : ℤ) • 𝟙 rightRegular)).app leftRegular) := by
  have := mono_two_smul_id
  exact (tensor.flip.obj leftRegular).map_mono ((2 : ℤ) • 𝟙 rightRegular)

/-- The Yoneda lemma identifies the morphisms from the right regular module into the dual of the
left regular module with the linear maps from the value of the left regular module to the
coefficients. -/
private noncomputable def homDualAddEquiv :
    (rightRegular ⟶ (dual ℤ coefficients).obj (op leftRegular)) ≃+
      (leftRegular.moduleObj ℤ (op (SingleObj.star _)) ⟶ coefficients) :=
  yonedaHomEquiv.trans
    (dualValueIso ℤ coefficients leftRegular (op (op (SingleObj.star _)))).addCommGroupIsoToAddEquiv

/-- The identity of the unique object, as an element of the value of the left regular module. -/
private def one : leftRegular.moduleObj ℤ (op (SingleObj.star _)) :=
  𝟙 (SingleObj.star ℤᵐᵒᵖ)

/-- The linear map `n ↦ (0, n)` from the value `ℤ` of the left regular module to `ℚ ⧸ ℤ × ℤ`. -/
private noncomputable def toSnd :
    leftRegular.moduleObj ℤ (op (SingleObj.star _)) ⟶ coefficients :=
  ConcreteCategory.ofHom (C := ModuleCat ℤ)
    { toFun f := (0, MulOpposite.unop f)
      map_add' _ _ := Prod.ext (add_zero 0).symm rfl
      map_smul' n f := by
        rw [AdditiveFunctor.moduleObj_smul]
        ext
        · simp
        · simp only [Functor.map_zsmul, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_zsmul,
            AddCommGrpCat.hom_id, RingHom.id_apply, Prod.smul_snd]
          exact MulOpposite.unop_smul n f }

private theorem toSnd_one : toSnd.hom one = (0, 1) :=
  (rfl)

/-- Precomposition with multiplication by `2` on the right regular module of `ℤ` is not surjective
on morphisms into the dual of the left regular module with coefficients `ℚ ⧸ ℤ × ℤ`: these
morphisms correspond to the elements of `ℚ ⧸ ℤ × ℤ`, and `(0, 1)` is not divisible by `2`. -/
theorem not_surjective_comp_dual_two_smul_id :
    ¬ Function.Surjective
      (fun k : rightRegular ⟶ (dual ℤ coefficients).obj (op leftRegular) ↦
        ((2 : ℤ) • 𝟙 rightRegular) ≫ k) := by
  intro h
  obtain ⟨k, hk⟩ := h (homDualAddEquiv.symm toSnd)
  beta_reduce at hk
  rw [Preadditive.zsmul_comp, Category.id_comp, two_zsmul,
    ← homDualAddEquiv.symm_apply_apply (k + k), homDualAddEquiv.symm.injective.eq_iff,
    map_add] at hk
  have := congrArg (fun ψ ↦ (ψ.hom one).2) hk
  rw [ModuleCat.hom_add, LinearMap.add_apply, Prod.snd_add, toSnd_one] at this
  omega

/-- **Lambek's dual test fails for a non-injective cogenerator.** Over `ℤ`, there are a
cogenerator `E` of abelian groups, a left module `F` and a morphism `i : G ⟶ G'` of right modules
such that `i ⊗ F` is a monomorphism, yet not every morphism `G ⟶ F^E` extends along `i`. So the
injectivity hypothesis of `TauCeti.ModCat.mono_tensor_map_iff_surjective_comp_dual` cannot be
dropped. -/
theorem exists_isCoseparator_mono_tensor_map_not_surjective_comp_dual :
    ∃ (E : ModuleCat.{0} ℤ) (F : ModCat.{0} (SingleObj ℤᵐᵒᵖ))
      (G G' : ModCat.{0} (SingleObj ℤᵐᵒᵖ)ᵒᵖ) (i : G ⟶ G'),
      IsCoseparator E ∧ Mono ((tensor.map i).app F) ∧
        ¬ Function.Surjective (fun k : G' ⟶ (dual ℤ E).obj (op F) ↦ i ≫ k) :=
  ⟨coefficients, leftRegular, rightRegular, rightRegular, (2 : ℤ) • 𝟙 rightRegular,
    isCoseparator_coefficients, mono_tensor_map_two_smul_id, not_surjective_comp_dual_two_smul_id⟩

/-- The cogenerator `ℚ ⧸ ℤ × ℤ` of abelian groups is not injective: for injective coefficients,
morphisms into the dual extend along every morphism that stays a monomorphism after tensoring. -/
theorem not_injective_coefficients : ¬ Injective coefficients := fun _ ↦
  have := mono_tensor_map_two_smul_id
  not_surjective_comp_dual_two_smul_id (surjective_comp_dual_of_mono ℤ coefficients _)

/-- With the injective cogenerator `ℚ ⧸ ℤ` as coefficients, every morphism from the right regular
module of `ℤ` into the dual of the left regular module extends along multiplication by `2`. -/
example :
    Function.Surjective
      (fun k : rightRegular ⟶
          (dual ℤ (ModuleCat.of ℤ (ULift.{0} (AddCircle (1 : ℚ))))).obj (op leftRegular) ↦
        ((2 : ℤ) • 𝟙 rightRegular) ≫ k) :=
  have := mono_tensor_map_two_smul_id
  surjective_comp_dual_of_mono ℤ _ _

end TauCeti.LambekDualChecks
