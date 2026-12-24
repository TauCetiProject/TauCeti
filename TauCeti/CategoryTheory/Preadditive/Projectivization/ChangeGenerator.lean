/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic

/-!
# Changing the generator in projectivization

Write `H T = Hom(T, -)`, valued in left modules over the opposite endomorphism ring.
When `T` and `U` have the same additive closure, changing the generator gives an
equivalence on **all** modules, intertwining `H T` and `H U` even outside this closure.

The functor takes `N` to the module of linear maps from `H T U` to `N`. Its comparison
on representable functors is postcomposition. The unit evaluates a pair of arrows
through `U` by their composite acting on `N`. A finite decomposition of the identity
of `T` through `U` proves that this is invertible, with no choice of decomposition
in the definition of the map.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

local notation "H" => preadditiveCoyonedaObj

/-- Change from `T` to `U` by applying `Hom(Hom(T,U), -)` and letting endomorphisms
of `U` act by precomposition with postcomposition on `Hom(T,U)`. -/
noncomputable def changeGenerator (T U : C) :
    ModuleCat.{v} (End T)ᵐᵒᵖ ⥤ ModuleCat.{v} (End U)ᵐᵒᵖ :=
  H ((H T).obj U) ⋙ ModuleCat.restrictScalars ((H T).mapEndRingHom U).op

/-- The linear map represented by an element of the changed module. -/
noncomputable def changeGeneratorHom {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x : (changeGenerator T U).obj N) : (H T).obj U ⟶ N := x

/-- Every linear map out of `Hom(T,U)` represents a unique element of the changed module. -/
theorem changeGeneratorHom_bijective (T U : C) (N : ModuleCat.{v} (End T)ᵐᵒᵖ) :
    Function.Bijective (changeGeneratorHom (T := T) (U := U) (N := N)) :=
  Function.bijective_id

/-- Test equality in the changed module on arrows from the original generator. -/
@[ext]
theorem changeGenerator_ext {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    {x y : (changeGenerator T U).obj N}
    (h : ∀ a : T ⟶ U, changeGeneratorHom x a = changeGeneratorHom y a) : x = y :=
  ModuleCat.hom_ext (LinearMap.ext h)

/-- The new action precomposes with postcomposition. -/
@[simp]
theorem changeGeneratorHom_smul {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (r : (End U)ᵐᵒᵖ) (x : (changeGenerator T U).obj N) :
    changeGeneratorHom (r • x) = (H T).map r.unop.asHom ≫ changeGeneratorHom x := by
  change ((H T).mapEndRingHom U r.unop).asHom ≫ _ = _
  rw [Functor.mapEndRingHom_apply_asHom]
  rfl

variable (T U : C)

instance : (changeGenerator T U).Additive := by
  unfold changeGenerator
  infer_instance

/-- Postcomposition with an arrow out of `U`, viewed as a map between modules
over the opposite endomorphism ring of `U`. -/
noncomputable def changeGeneratorComparison : H U ⟶ H T ⋙ changeGenerator T U where
  app X := ModuleCat.ofHom (X := U ⟶ X) (Y := (changeGenerator T U).obj ((H T).obj X))
    { toFun := fun f ↦ (H T).map f
      map_add' := fun f g ↦ (H T).map_add
      map_smul' := by
        intro r f
        refine changeGenerator_ext fun a ↦ ?_
        erw [changeGeneratorHom_smul]
        exact (Category.assoc a r.unop.asHom f).symm }
  naturality X Y g := by
    ext1
    apply LinearMap.ext
    intro f
    exact (H T).map_comp f g

/-- The round trip on an arbitrary module, given by evaluation on composites. -/
noncomputable def changeGeneratorUnit :
    𝟭 (ModuleCat.{v} (End T)ᵐᵒᵖ) ⟶ changeGenerator T U ⋙ changeGenerator U T where
  app N := ModuleCat.ofHom (X := N) (Y := (changeGenerator U T).obj ((changeGenerator T U).obj N))
    { toFun := fun x ↦ ModuleCat.ofHom (X := U ⟶ T) (Y := (changeGenerator T U).obj N)
        { toFun := fun b ↦ ModuleCat.ofHom (X := T ⟶ U) (Y := N)
            { toFun := fun a ↦ MulOpposite.op (End.of (a ≫ b)) • x
              map_add' := by
                intro a a'
                rw [Preadditive.add_comp]
                exact add_smul (MulOpposite.op (End.of (a ≫ b)))
                  (MulOpposite.op (End.of (a' ≫ b))) x
              map_smul' := by
                intro r a
                rw [End.smul_left, Category.assoc]
                exact mul_smul r (MulOpposite.op (End.of (a ≫ b))) x }
          map_add' := by
            intro b b'
            refine changeGenerator_ext fun a ↦ ?_
            exact (congrArg (fun f : T ⟶ T ↦ MulOpposite.op (End.of f) • x)
              (Preadditive.comp_add _ _ _ a b b')).trans
              (add_smul (MulOpposite.op (End.of (a ≫ b)))
                (MulOpposite.op (End.of (a ≫ b'))) x)
          map_smul' := by
            intro r b
            refine changeGenerator_ext fun a ↦ ?_
            erw [changeGeneratorHom_smul]
            exact congrArg (fun f : T ⟶ T ↦ MulOpposite.op (End.of f) • x)
              (Category.assoc a r.unop.asHom b).symm }
      map_add' := by
        intro x y
        refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
        exact smul_add (MulOpposite.op (End.of (a ≫ b))) x y
      map_smul' := by
        intro r x
        refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
        erw [changeGeneratorHom_smul]
        simp only [← mul_smul]
        exact congrArg (fun f : T ⟶ T ↦ MulOpposite.op (End.of f) • x)
          (Category.assoc a b r.unop.asHom) }
  naturality N P f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
    exact (f.hom.map_smul (MulOpposite.op (End.of (a ≫ b))) x).symm

/-- Evaluating a changed module map amounts to applying the original map. -/
@[simp]
theorem changeGeneratorHom_map {T U : C} {N P : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (f : N ⟶ P) (x : (changeGenerator T U).obj N) :
    changeGeneratorHom ((changeGenerator T U).map f x) = changeGeneratorHom x ≫ f := (rfl)

/-- On an arrow out of `U`, the comparison acts by postcomposition. -/
@[simp]
theorem changeGeneratorHom_comparison_app (X : C) (f : U ⟶ X) :
    dsimp% changeGeneratorHom ((changeGeneratorComparison T U).app X f) = (H T).map f := (rfl)

/-- Evaluation of the unit on a pair of arrows through the intermediate object. -/
@[simp]
theorem changeGeneratorUnit_app_apply (N : ModuleCat.{v} (End T)ᵐᵒᵖ) (x : N)
    (b : U ⟶ T) (a : T ⟶ U) :
    dsimp% changeGeneratorHom (changeGeneratorHom ((changeGeneratorUnit T U).app N x) b) a =
      MulOpposite.op (End.of (a ≫ b)) • x := (rfl)

/-- Applying the two comparisons successively recovers the round trip. -/
theorem changeGeneratorComparison_comp (X : C) :
    (changeGeneratorComparison U T).app X ≫
      (changeGenerator U T).map ((changeGeneratorComparison T U).app X) =
        (changeGeneratorUnit T U).app ((H T).obj X) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
  refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
  exact (Category.assoc a b f).symm

variable {T U}

private theorem roundTrip_apply {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (z : (changeGenerator U T).obj ((changeGenerator T U).obj N))
    (a c : T ⟶ U) (b d : U ⟶ T) :
    MulOpposite.op (End.of (a ≫ b)) • changeGeneratorHom (changeGeneratorHom z d) c =
      changeGeneratorHom (changeGeneratorHom z (b ≫ c ≫ d)) a := by
  have h := (changeGeneratorHom z).hom.map_smul (MulOpposite.op (End.of (b ≫ c))) d
  replace h := congrArg changeGeneratorHom h
  rw [changeGeneratorHom_smul] at h
  rw [← Category.assoc]
  refine Eq.trans ?_ (congrArg (fun y ↦ y.hom a) h.symm)
  refine Eq.trans ((changeGeneratorHom (changeGeneratorHom z d)).hom.map_smul
    (MulOpposite.op (End.of (a ≫ b))) c).symm ?_
  exact congrArg (fun f ↦ changeGeneratorHom (changeGeneratorHom z d) f) (Category.assoc a b c)

variable [HasFiniteBiproducts C]

/-- The round trip is invertible as soon as the original generator is in the
additive closure of the intermediate one. -/
theorem isIso_changeGeneratorUnit (hT : additiveClosure U T) :
    IsIso (changeGeneratorUnit T U) := by
  obtain ⟨n, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp hT
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  rw [ConcreteCategory.isIso_iff_bijective, Function.bijective_iff_has_inverse]
  refine ⟨fun z ↦ ∑ i, changeGeneratorHom (changeGeneratorHom z (b i)) (a i), ?_, ?_⟩
  · intro x
    change ∑ i, MulOpposite.op (End.of (a i ≫ b i)) • x = x
    rw [← Finset.sum_smul]
    have h : ∑ i, MulOpposite.op (End.of (a i ≫ b i)) = (1 : (End T)ᵐᵒᵖ) := by
      apply MulOpposite.unop_injective
      ext
      simpa using hab
    rw [h, one_smul]
  · intro z
    refine changeGenerator_ext fun d ↦ changeGenerator_ext fun c ↦ ?_
    change MulOpposite.op (End.of (c ≫ d)) •
      (∑ i, changeGeneratorHom (changeGeneratorHom z (b i)) (a i)) =
      changeGeneratorHom (changeGeneratorHom z d) c
    rw [Finset.smul_sum]
    simp_rw [roundTrip_apply]
    let ev : (U ⟶ T) →+ N :=
      { toFun := fun f ↦ changeGeneratorHom (changeGeneratorHom z f) c
        map_zero' := congrArg (fun y ↦ changeGeneratorHom y c)
          (map_zero (changeGeneratorHom z).hom)
        map_add' := fun f g ↦ congrArg (fun y ↦ changeGeneratorHom y c)
          (map_add (changeGeneratorHom z).hom f g) }
    change ∑ i, ev (d ≫ a i ≫ b i) = ev d
    rw [← map_sum, ← Preadditive.comp_sum, hab, Category.comp_id]

/-- The comparison is invertible on every object, with no restriction on its target. -/
theorem isIso_changeGeneratorComparison (hU : additiveClosure T U) :
    IsIso (changeGeneratorComparison T U) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [ConcreteCategory.isIso_iff_bijective]
  exact preadditiveCoyonedaObj_map_bijective hU X

/-- The natural comparison under change of generator. Only the membership of
`U` in the additive closure of `T` is needed for this direction. -/
noncomputable def changeGeneratorIso (hU : additiveClosure T U) :
    H U ≅ H T ⋙ changeGenerator T U :=
  have := isIso_changeGeneratorComparison hU
  asIso (changeGeneratorComparison T U)

/-- The comparison sends an arrow to postcomposition with it. -/
@[simp]
theorem changeGeneratorIso_hom_app (hU : additiveClosure T U) (X : C) :
    (changeGeneratorIso hU).hom.app X = (changeGeneratorComparison T U).app X := (rfl)

/-- The Morita equivalence associated to two generators of the same additive closure. -/
@[expose, simps! functor inverse unitIso_hom counitIso_inv]
noncomputable def changeGeneratorEquivalence
    (hT : additiveClosure U T) (hU : additiveClosure T U) :
    ModuleCat.{v} (End T)ᵐᵒᵖ ≌ ModuleCat.{v} (End U)ᵐᵒᵖ where
  functor := changeGenerator T U
  inverse := changeGenerator U T
  unitIso := by
    have := isIso_changeGeneratorUnit hT
    exact asIso (changeGeneratorUnit T U)
  counitIso := by
    have := isIso_changeGeneratorUnit hU
    exact (asIso (changeGeneratorUnit U T)).symm
  functor_unitIso_comp N := by
    have := isIso_changeGeneratorUnit hU
    apply (Iso.comp_inv_eq ((asIso (changeGeneratorUnit U T)).app _)).2
    rw [Category.id_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine changeGenerator_ext fun a ↦ changeGenerator_ext fun b ↦ ?_
    refine changeGenerator_ext fun c ↦ ?_
    change MulOpposite.op (End.of (c ≫ b)) • changeGeneratorHom x a =
      changeGeneratorHom (MulOpposite.op (End.of (b ≫ a)) • x) c
    rw [changeGeneratorHom_smul]
    exact ((changeGeneratorHom x).hom.map_smul (MulOpposite.op (End.of (c ≫ b))) a).symm.trans
      (congrArg (fun f ↦ changeGeneratorHom x f) (Category.assoc c b a))

/-- The two comparison isomorphisms compose to the unit on `Hom(T,X)`. -/
theorem changeGeneratorIso_comp_unit (hT : additiveClosure U T) (hU : additiveClosure T U)
    (X : C) :
    (changeGeneratorIso hT).hom.app X ≫
      (changeGeneratorEquivalence hT hU).inverse.map ((changeGeneratorIso hU).hom.app X) =
        (changeGeneratorEquivalence hT hU).unitIso.hom.app ((H T).obj X) :=
  changeGeneratorComparison_comp T U X

/-- The counit cancels the two comparisons on `Hom(U,X)`. -/
@[reassoc]
theorem changeGeneratorIso_comp_counit (hT : additiveClosure U T) (hU : additiveClosure T U)
    (X : C) :
    (changeGeneratorIso hU).hom.app X ≫
      (changeGeneratorEquivalence hT hU).functor.map ((changeGeneratorIso hT).hom.app X) ≫
        (changeGeneratorEquivalence hT hU).counitIso.hom.app ((H U).obj X) =
          𝟙 ((H U).obj X) := by
  erw [← Category.assoc]
  apply (Iso.comp_hom_eq_id ((changeGeneratorEquivalence hT hU).counitIso.app _)).2
  exact changeGeneratorIso_comp_unit hU hT X

end TauCeti
