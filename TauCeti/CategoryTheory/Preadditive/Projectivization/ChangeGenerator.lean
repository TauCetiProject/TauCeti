/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic
import TauCeti.CategoryTheory.Linear.Endomorphism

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

/-- Elements of the changed module identify additively with linear maps out of
`Hom(T,U)`. The inverse constructs an element from its representing linear map. -/
noncomputable def changeGeneratorHomEquiv {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ} :
    (changeGenerator T U).obj N ≃+ ((H T).obj U ⟶ N) :=
  AddEquiv.refl _

/-- Test equality in the changed module on arrows from the original generator. -/
@[ext]
theorem changeGenerator_ext {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    {x y : (changeGenerator T U).obj N}
    (h : ∀ a : T ⟶ U, changeGeneratorHomEquiv x a = changeGeneratorHomEquiv y a) : x = y :=
  changeGeneratorHomEquiv.injective (ModuleCat.hom_ext (LinearMap.ext h))

/-- The new action precomposes with postcomposition. -/
@[simp]
theorem changeGeneratorHomEquiv_smul {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (r : (End U)ᵐᵒᵖ) (x : (changeGenerator T U).obj N) :
    changeGeneratorHomEquiv (r • x) = (H T).map r.unop.asHom ≫ changeGeneratorHomEquiv x := by
  -- The additive equivalence is the identity on the restricted coyoneda module.
  -- Its action therefore reduces to restrictScalars.smul_def followed by End.smul_left.
  refine (ModuleCat.restrictScalars.smul_def ((H T).mapEndRingHom U).op
    (M := (H ((H T).obj U)).obj N) r x).trans ?_
  refine (End.smul_left (r := MulOpposite.op ((H T).mapEndRingHom U r.unop))
    (f := changeGeneratorHomEquiv x)).trans ?_
  exact congrArg (· ≫ changeGeneratorHomEquiv x) ((H T).mapEndRingHom_apply_asHom U r.unop)

private theorem changeGeneratorHomEquiv_smul_apply {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (r : (End U)ᵐᵒᵖ) (x : (changeGenerator T U).obj N) (a : T ⟶ U) :
    changeGeneratorHomEquiv (r • x) a = changeGeneratorHomEquiv x (a ≫ r.unop.asHom) := by
  rw [changeGeneratorHomEquiv_smul]
  -- The coyoneda map acts on a by postcomposition with r.unop.asHom.
  exact ModuleCat.comp_apply ((H T).map r.unop.asHom) (changeGeneratorHomEquiv x) a

private noncomputable def evalAt {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (a : T ⟶ U) : (changeGenerator T U).obj N →+ N :=
  (LinearMap.evalAddMonoidHom (M := (H T).obj U) a).comp
    (changeGeneratorHomEquiv.trans ModuleCat.homAddEquiv).toAddMonoidHom

private theorem evalAt_apply {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (a : T ⟶ U) (x : (changeGenerator T U).obj N) :
    evalAt a x = changeGeneratorHomEquiv x a :=
  rfl

private theorem changeGeneratorHomEquiv_add_apply {T U : C} {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x y : (changeGenerator T U).obj N) (a : T ⟶ U) :
    changeGeneratorHomEquiv (x + y) a = changeGeneratorHomEquiv x a + changeGeneratorHomEquiv y a :=
  by simpa only [evalAt_apply] using map_add (evalAt a) x y

variable (T U : C)

instance : (changeGenerator T U).Additive := by
  unfold changeGenerator
  infer_instance

/-- Evaluating a changed module map amounts to applying the original map. -/
@[simp]
theorem changeGeneratorHomEquiv_map {T U : C} {N P : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (f : N ⟶ P) (x : (changeGenerator T U).obj N) :
    changeGeneratorHomEquiv ((changeGenerator T U).map f x) =
      changeGeneratorHomEquiv x ≫ f := (rfl)

private theorem changeGeneratorHomEquiv_map_apply {T U : C} {N P : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (f : N ⟶ P) (x : (changeGenerator T U).obj N) (a : T ⟶ U) :
    changeGeneratorHomEquiv ((changeGenerator T U).map f x) a =
      f (changeGeneratorHomEquiv x a) := by
  rw [changeGeneratorHomEquiv_map]
  exact ModuleCat.comp_apply (changeGeneratorHomEquiv x) f a

/-- The natural transformation from `Hom(U, -)` to `Hom(T, -)` followed by
`changeGenerator T U`. Its component at `X` is the `(End U)ᵐᵒᵖ`-linear map sending
`f : U ⟶ X` to postcomposition with `f`, an `(End T)ᵐᵒᵖ`-linear map from `Hom(T,U)`
to `Hom(T,X)`. -/
noncomputable def changeGeneratorComparison : H U ⟶ H T ⋙ changeGenerator T U where
  app X := ModuleCat.ofHom (X := U ⟶ X) (Y := (changeGenerator T U).obj ((H T).obj X))
    { toFun := fun f ↦ changeGeneratorHomEquiv.symm ((H T).map f)
      map_add' := by
        intro f g
        rw [Functor.map_add, map_add]
      map_smul' := by
        intro r f
        apply changeGeneratorHomEquiv.injective
        refine Eq.trans ?_ (changeGeneratorHomEquiv_smul r _).symm
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, End.smul_left, Functor.map_comp] }
  naturality X Y g := by
    ext1
    apply LinearMap.ext
    intro f
    -- The components are defined here by ofHom with the inverse additive equivalence.
    -- The coyoneda action on f is postcomposition with g.
    apply changeGeneratorHomEquiv.injective
    refine (changeGeneratorHomEquiv.apply_symm_apply ((H T).map (f ≫ g))).trans ?_
    refine Eq.trans ?_ (changeGeneratorHomEquiv_map ((H T).map g)
      (changeGeneratorHomEquiv.symm ((H T).map f))).symm
    rw [AddEquiv.apply_symm_apply]
    exact (H T).map_comp f g

private noncomputable def unitAtArrow {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x : N) (b : U ⟶ T) : (changeGenerator T U).obj N :=
  changeGeneratorHomEquiv.symm <| ModuleCat.ofHom (X := T ⟶ U) (Y := N)
    { toFun := fun a ↦ MulOpposite.op (End.of (a ≫ b)) • x
      map_add' := by
        intro a a'
        rw [Preadditive.add_comp, End.of_add, MulOpposite.op_add, add_smul]
      map_smul' := by
        intro r a
        -- End.of reconstructs r.unop from its sole field by structure eta.
        rw [End.smul_left, Category.assoc, End.of_comp, MulOpposite.op_mul, mul_smul]
        rfl }

private theorem unitAtArrow_apply {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x : N) (b : U ⟶ T) (a : T ⟶ U) :
    changeGeneratorHomEquiv (unitAtArrow T U x b) a = MulOpposite.op (End.of (a ≫ b)) • x :=
  rfl

private noncomputable def unitAt {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x : N) : (changeGenerator U T).obj ((changeGenerator T U).obj N) :=
  changeGeneratorHomEquiv.symm <| ModuleCat.ofHom (X := U ⟶ T) (Y := (changeGenerator T U).obj N)
    { toFun := unitAtArrow T U x
      map_add' := by
        intro b b'
        refine changeGenerator_ext fun a ↦ ?_
        simp only [changeGeneratorHomEquiv_add_apply, unitAtArrow_apply,
          Preadditive.comp_add, End.of_add, MulOpposite.op_add, add_smul]
      map_smul' := by
        intro r b
        refine changeGenerator_ext fun a ↦ ?_
        refine Eq.trans ?_ (changeGeneratorHomEquiv_smul_apply r (unitAtArrow T U x b) a).symm
        rw [End.smul_left, unitAtArrow_apply, unitAtArrow_apply, Category.assoc] }

private theorem unitAt_apply {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x : N) (b : U ⟶ T) :
    changeGeneratorHomEquiv (unitAt T U x) b = unitAtArrow T U x b :=
  rfl

/-- The natural map from a module to its round trip through `U`. It sends `x` to
the function `(b, a) ↦ op (a ≫ b) • x`. -/
noncomputable def changeGeneratorUnit :
    𝟭 (ModuleCat.{v} (End T)ᵐᵒᵖ) ⟶ changeGenerator T U ⋙ changeGenerator U T where
  app N := ModuleCat.ofHom (X := N) (Y := (changeGenerator U T).obj ((changeGenerator T U).obj N))
    { toFun := unitAt T U
      map_add' := by
        intro x y
        refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
        simp only [changeGeneratorHomEquiv_add_apply, unitAt_apply,
          unitAtArrow_apply, smul_add]
      map_smul' := by
        intro r x
        refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
        refine Eq.trans ?_ (congrArg (fun y ↦ changeGeneratorHomEquiv y a)
          (changeGeneratorHomEquiv_smul_apply r (unitAt T U x) b)).symm
        -- Associate to expose the product of endomorphisms. As above, End.of
        -- reconstructs r.unop from its underlying arrow.
        rw [unitAt_apply, unitAt_apply, unitAtArrow_apply, unitAtArrow_apply,
          ← Category.assoc a b r.unop.asHom, End.of_comp, MulOpposite.op_mul, mul_smul]
        rfl }
  naturality N P f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
    -- The components reduce to unitAt through ofHom. Evaluate the two mapped
    -- morphisms in turn.
    refine Eq.trans ?_ (congrArg (fun y ↦ changeGeneratorHomEquiv y a)
      (changeGeneratorHomEquiv_map_apply ((changeGenerator T U).map f) (unitAt T U x) b)).symm
    refine Eq.trans ?_ (changeGeneratorHomEquiv_map_apply f
      (changeGeneratorHomEquiv (unitAt T U x) b) a).symm
    -- The remaining composite applies f to the value at a.
    refine (congrArg (fun y ↦ changeGeneratorHomEquiv y a) (unitAt_apply T U (f x) b)).trans ?_
    refine (unitAtArrow_apply T U (f x) b a).trans ?_
    refine Eq.trans ?_ (congrArg (fun y ↦ f (changeGeneratorHomEquiv y a))
      (unitAt_apply T U x b)).symm
    rw [unitAtArrow_apply]
    exact (f.hom.map_smul (MulOpposite.op (End.of (a ≫ b))) x).symm

/-- On an arrow out of `U`, the comparison acts by postcomposition. -/
@[simp]
theorem changeGeneratorHomEquiv_changeGeneratorComparison_app (X : C) (f : U ⟶ X) :
    dsimp% changeGeneratorHomEquiv ((changeGeneratorComparison T U).app X f) = (H T).map f := (rfl)

/-- Evaluation of the unit on a pair of arrows through the intermediate object. -/
@[simp]
theorem changeGeneratorUnit_app_apply (N : ModuleCat.{v} (End T)ᵐᵒᵖ) (x : N)
    (b : U ⟶ T) (a : T ⟶ U) :
    dsimp% only [Functor.id_obj, Functor.comp_obj] changeGeneratorHomEquiv
      (changeGeneratorHomEquiv ((changeGeneratorUnit T U).app N x) b) a =
      MulOpposite.op (End.of (a ≫ b)) • x := (rfl)

/-- Applying the two comparisons successively recovers the unit map. -/
theorem changeGeneratorComparison_app_comp_map_app (X : C) :
    (changeGeneratorComparison U T).app X ≫
      (changeGenerator U T).map ((changeGeneratorComparison T U).app X) =
        (changeGeneratorUnit T U).app ((H T).obj X) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (f : T ⟶ X) ↦ ?_)
  refine changeGenerator_ext fun b ↦ changeGenerator_ext fun a ↦ ?_
  have h := changeGeneratorHomEquiv_map_apply ((changeGeneratorComparison T U).app X)
    ((changeGeneratorComparison U T).app X f) b
  refine (congrArg (fun y ↦ changeGeneratorHomEquiv y a) h).trans ?_
  refine (congrArg (fun y ↦ changeGeneratorHomEquiv ((changeGeneratorComparison T U).app X
    (y.hom b)) a) (changeGeneratorHomEquiv_changeGeneratorComparison_app U T X f)).trans ?_
  -- Composition applies the comparison to b ≫ f, by the coyoneda action on b.
  refine (congrArg (fun y ↦ y.hom a)
    (changeGeneratorHomEquiv_changeGeneratorComparison_app T U X (b ≫ f))).trans ?_
  refine Eq.trans ?_ (changeGeneratorUnit_app_apply T U ((H T).obj X) f b a).symm
  -- Postcomposition sends a to a ≫ b ≫ f. The scalar acts by precomposition.
  exact (Category.assoc a b f).symm.trans
    (End.smul_left (r := MulOpposite.op (End.of (a ≫ b))) (f := f)).symm

variable {T U}

private theorem smul_changeGeneratorHomEquiv_apply {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (x : (changeGenerator T U).obj N) (a c : T ⟶ U) (b : U ⟶ T) :
    MulOpposite.op (End.of (a ≫ b)) • changeGeneratorHomEquiv x c =
      changeGeneratorHomEquiv x (a ≫ b ≫ c) := by
  refine ((changeGeneratorHomEquiv x).hom.map_smul
    (MulOpposite.op (End.of (a ≫ b))) c).symm.trans ?_
  exact congrArg (fun f ↦ changeGeneratorHomEquiv x f)
    ((End.smul_left (r := MulOpposite.op (End.of (a ≫ b))) (f := c)).trans (Category.assoc a b c))

private theorem roundTrip_apply {N : ModuleCat.{v} (End T)ᵐᵒᵖ}
    (z : (changeGenerator U T).obj ((changeGenerator T U).obj N))
    (a c : T ⟶ U) (b d : U ⟶ T) :
    MulOpposite.op (End.of (a ≫ b)) • changeGeneratorHomEquiv (changeGeneratorHomEquiv z d) c =
      changeGeneratorHomEquiv (changeGeneratorHomEquiv z (b ≫ c ≫ d)) a := by
  have h := (changeGeneratorHomEquiv z).hom.map_smul (MulOpposite.op (End.of (b ≫ c))) d
  -- On Hom(U,T), the action of the opposite endomorphism is precomposition.
  have hd : MulOpposite.op (End.of (b ≫ c)) • d = b ≫ c ≫ d :=
    (End.smul_left (r := MulOpposite.op (End.of (b ≫ c))) (f := d)).trans (Category.assoc b c d)
  refine Eq.trans ?_ (congrArg (fun y ↦ changeGeneratorHomEquiv y a)
    (h.symm.trans (congrArg (fun g ↦ changeGeneratorHomEquiv z g) hd)))
  rw [changeGeneratorHomEquiv_smul_apply]
  -- The underlying arrow of End.of (b ≫ c) is b ≫ c by definition.
  exact smul_changeGeneratorHomEquiv_apply _ a c b

variable [HasFiniteBiproducts C]

/-- The unit map is invertible as soon as the original generator is in the
additive closure of the intermediate one. -/
theorem isIso_changeGeneratorUnit (hT : additiveClosure U T) :
    IsIso (changeGeneratorUnit T U) := by
  obtain ⟨n, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp hT
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  rw [ConcreteCategory.isIso_iff_bijective, Function.bijective_iff_has_inverse]
  refine ⟨fun z ↦ ∑ i,
    changeGeneratorHomEquiv (changeGeneratorHomEquiv z (b i)) (a i), ?_, ?_⟩
  · intro x
    refine (Finset.sum_congr rfl fun i _ ↦
      changeGeneratorUnit_app_apply T U N x (b i) (a i)).trans ?_
    rw [← Finset.sum_smul]
    have h : ∑ i, MulOpposite.op (End.of (a i ≫ b i)) = (1 : (End T)ᵐᵒᵖ) := by
      apply MulOpposite.unop_injective
      ext
      simpa using hab
    rw [h, one_smul]
  · intro z
    refine changeGenerator_ext fun d ↦ changeGenerator_ext fun c ↦ ?_
    rw [changeGeneratorUnit_app_apply]
    rw [Finset.smul_sum]
    simp_rw [roundTrip_apply]
    let ev : (U ⟶ T) →+ N := (evalAt c).comp (changeGeneratorHomEquiv z).hom.toAddMonoidHom
    have he := (map_sum ev (fun i ↦ d ≫ a i ≫ b i) Finset.univ).symm
    rw [← Preadditive.comp_sum, hab, Category.comp_id] at he
    have hev (g : U ⟶ T) : ev g = changeGeneratorHomEquiv (changeGeneratorHomEquiv z g) c := by
      exact (AddMonoidHom.comp_apply _ _ g).trans (evalAt_apply c _)
    simpa only [hev] using he

/-- If `U` belongs to the additive closure of `T`, the comparison is invertible at every
object `X`, including those outside the closure. -/
theorem isIso_changeGeneratorComparison (hU : additiveClosure T U) :
    IsIso (changeGeneratorComparison T U) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [ConcreteCategory.isIso_iff_bijective]
  refine (Function.Bijective.of_comp_iff'
    (changeGeneratorHomEquiv (T := T) (U := U) (N := (H T).obj X)).bijective _).mp ?_
  have h : changeGeneratorHomEquiv ∘ ⇑((changeGeneratorComparison T U).app X) =
      ((H T).map : (U ⟶ X) → _) :=
    funext (changeGeneratorHomEquiv_changeGeneratorComparison_app T U X)
  rw [h]
  exact preadditiveCoyonedaObj_map_bijective hU X

/-- The natural comparison under change of generator. Only the membership of
`U` in the additive closure of `T` is needed for this direction. -/
noncomputable def changeGeneratorIso (hU : additiveClosure T U) :
    H U ≅ H T ⋙ changeGenerator T U :=
  have := isIso_changeGeneratorComparison hU
  asIso (changeGeneratorComparison T U)

/-- The forward components of `changeGeneratorIso` are those of `changeGeneratorComparison`. -/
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
    -- The forward maps of both asIso terms reduce to the unit components.
    -- Evaluating the composite of the ofHom maps first at a and then at b and c
    -- lets the scalar action move from the argument to the value.
    have h := changeGeneratorHomEquiv_map_apply ((changeGeneratorUnit T U).app N) x a
    refine (congrArg (fun y ↦
      changeGeneratorHomEquiv (changeGeneratorHomEquiv y b) c) h).trans ?_
    refine (changeGeneratorUnit_app_apply T U N (changeGeneratorHomEquiv x a) b c).trans ?_
    refine (smul_changeGeneratorHomEquiv_apply x c a b).trans ?_
    refine (changeGeneratorHomEquiv_smul_apply
      (MulOpposite.op (End.of (b ≫ a))) x c).symm.trans ?_
    exact congrArg (fun y ↦ changeGeneratorHomEquiv y c)
      (changeGeneratorUnit_app_apply U T _ x a b).symm

/-- The two comparison isomorphisms compose to the unit on `Hom(T,X)`. -/
theorem changeGeneratorIso_hom_app_comp_inverse_map
    (hT : additiveClosure U T) (hU : additiveClosure T U)
    (X : C) :
    (changeGeneratorIso hT).hom.app X ≫
      (changeGeneratorEquivalence hT hU).inverse.map ((changeGeneratorIso hU).hom.app X) =
        (changeGeneratorEquivalence hT hU).unitIso.hom.app ((H T).obj X) := by
  -- Rewriting the inverse functor alone changes the dependent endpoints of map.
  -- Its defining field reduces to changeGenerator U T in the comparison identity.
  simp only [changeGeneratorIso_hom_app, changeGeneratorEquivalence_unitIso_hom]
  exact changeGeneratorComparison_app_comp_map_app T U X

/-- The counit cancels the two comparisons on `Hom(U,X)`. -/
@[reassoc]
theorem changeGeneratorIso_hom_app_comp_functor_map_comp_counitIso_hom_app
    (hT : additiveClosure U T) (hU : additiveClosure T U)
    (X : C) :
    (changeGeneratorIso hU).hom.app X ≫
      (changeGeneratorEquivalence hT hU).functor.map ((changeGeneratorIso hT).hom.app X) ≫
        (changeGeneratorEquivalence hT hU).counitIso.hom.app ((H U).obj X) =
          𝟙 ((H U).obj X) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  apply (Iso.comp_hom_eq_id ((changeGeneratorEquivalence hT hU).counitIso.app _)).2
  -- The map endpoints again depend on the functor, so use its defining field
  -- changeGenerator T U while rewriting the counit and comparison components.
  simp only [Iso.app_inv, changeGeneratorIso_hom_app, changeGeneratorEquivalence_counitIso_inv]
  exact changeGeneratorComparison_app_comp_map_app U T X

end TauCeti
