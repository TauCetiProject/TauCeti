/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Semisimple
public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid
public import TauCeti.CategoryTheory.Preadditive.Projective.FiniteProducts
public import TauCeti.CategoryTheory.Semisimple.Object

/-!
# Exact actions on external Deligne products

Let `C` and `D` be finite tensor categories over a perfect field and let `M` and `N` be
exact module categories over them.  Douglas--Schommer-Pries--Snyder prove that the ordinary
Deligne product `M ⊠ N` is exact over `C ⊠ D` [DSPS, Lemma 2.3.6 and Theorem 2.3.7].

The additive matrix category currently called `DeligneProduct` in Tau Ceti is the concrete
split-semisimple product.  The general finite abelian completion has several constructions.
Accordingly, this file states the theorem against the precise data used in the proof:

* a pure bifunctor and exact descent for *every* separately epi-preserving linear functor to
  finite-dimensional vector spaces (`OrdinaryDeligneExactDescent`);
* the natural Hom comparison supplied by the componentwise action and the dual-action
  adjunction (`ExternalDeligneActionData.pureActionHomIsoLeft` and
  `ExternalDeligneActionData.pureActionHomIsoRight`);
* the finite-algebra fact that every projective actor is a retract of a finite sum of pure
  projective actors (`PureProjectivePresentation`).

The descent contract is deliberately independent of the action and of the Hom functor to which
it is later applied.  This prevents the desired projectivity conclusion from being hidden in a
supplier assumption.  The proof first treats a pure projective actor.  The left duals of its two
factors are projective: projective objects are injective in a finite rigid category, and duality
exchanges injectives and projectives.  Exactness of the two input module categories therefore
makes each acted epimorphism split.  Every subsequent functor preserves that splitting, so the
restricted Hom functor preserves epimorphisms separately.  Ordinary Deligne descent then makes
the unrestricted Hom functor preserve epimorphisms, which is projectivity.  Finite biproducts and
retracts finish the argument for an arbitrary projective actor.

Over an imperfect field this conclusion is false in general: for an inseparable finite extension
`l / k`, both copies of `Vect_l` are semisimple, while their Deligne product is modules over
`l ⊗[k] l`, which is not semisimple [DSPS, Remark 2.3.8].  Thus perfectness belongs in a
constructor of `OrdinaryDeligneExactDescent`, not as a removable assumption of the theorem below.

The final section records the concrete split-semisimple specialization for Tau Ceti's native
additive-matrix Deligne product.

## References

* C. L. Douglas, C. Schommer-Pries and N. Snyder, *Dualizable tensor categories*,
  Lemma 2.3.6, Theorem 2.3.7 and Remark 2.3.8.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction

universe w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace TauCeti

/-- The exact-descent part of an ordinary finite abelian Deligne product.

The hypothesis is quantified over an arbitrary additive linear functor `F`; in particular it is
independent of any module action or any future Hom functor.  Preservation of epimorphisms is the
right-exact half needed by the projectivity argument.  Applying the same interface to opposites
gives the left-exact half of the usual separately-exact descent statement. -/
structure OrdinaryDeligneExactDescent (k : Type w) [Field k]
    (M : Type u₁) [Category.{v₁} M] (N : Type u₂) [Category.{v₂} N]
    (X : Type u₃) [Category.{v₃} X] [Preadditive X] [Linear k X] where
  /-- The genuine pure-object bifunctor `M × N → M ⊠ N`. -/
  pure : M ⥤ N ⥤ X
  /-- Separately epi-preserving linear functors descend along the ordinary Deligne product. -/
  preservesEpimorphisms (F : X ⥤ ModuleCat.{v₃} k) [F.Additive] [F.Linear k]
      (left : ∀ n : N, (pure.flip.obj n ⋙ F).PreservesEpimorphisms)
      (right : ∀ m : M, (pure.obj m ⋙ F).PreservesEpimorphisms) :
      F.PreservesEpimorphisms

/-- The finite-algebra presentation used in DSPS Lemma 2.3.6: a projective actor is a retract of
a finite sum of pure tensors of projective actors from the two factors. -/
structure PureProjectivePresentation
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasFiniteBiproducts A]
    (pure : C ⥤ D ⥤ A) (R : A) where
  /-- Number of pure projective summands. -/
  n : ℕ
  /-- Projective actors in the first factor. -/
  left : Fin n → C
  /-- Projective actors in the second factor. -/
  right : Fin n → D
  projective_left : ∀ i, Projective (left i)
  projective_right : ∀ i, Projective (right i)
  /-- The given actor is a retract of the indicated finite pure sum. -/
  retract : Retract R (⨁ fun i ↦ (pure.obj (left i)).obj (right i))

variable
  (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
  (A : Type u₃) [Category.{v₃} A] [MonoidalCategory A] [Preadditive A]
    [HasFiniteBiproducts A]
  (M : Type u₄) [Category.{v₄} M] [MonoidalLeftAction C M]
  (N : Type u₅) [Category.{v₅} N] [MonoidalLeftAction D N]
  (X : Type (max u₄ u₅)) [Category.{max v₄ v₅} X] [Preadditive X] [Linear k X]
    [MonoidalLeftAction A X]

/-- Supplier data for the componentwise action on an ordinary Deligne product.

The two natural isomorphisms are the curried forms of
`Hom((P ⊠ Q) ⊙ Z, m ⊠ n) ≅ Hom(Z, (ᘁP ⊙ m) ⊠ (ᘁQ ⊙ n))`.  Keeping both
curried forms makes naturality in each variable explicit and lets exact descent be applied without
assuming that an arbitrary module object is pure. -/
structure ExternalDeligneActionData where
  /-- Pure actors in the ordinary Deligne product of the tensor categories. -/
  actor : C ⥤ D ⥤ A
  /-- Pure module objects together with ordinary Deligne exact descent. -/
  module : OrdinaryDeligneExactDescent k M N X
  /-- Hom--action adjunction, natural in the first pure module variable. -/
  pureActionHomIsoLeft (P : C) (Q : D) (Z : X) (n : N) :
    module.pure.flip.obj n ⋙ (linearCoyoneda k X).obj (op ((actor.obj P).obj Q ⊙ₗ Z)) ≅
      MonoidalLeftAction.actionLeft M (ᘁP) ⋙
        module.pure.flip.obj (MonoidalLeftAction.actionObj (ᘁQ) n) ⋙
        (linearCoyoneda k X).obj (op Z)
  /-- Hom--action adjunction, natural in the second pure module variable. -/
  pureActionHomIsoRight (P : C) (Q : D) (Z : X) (m : M) :
    module.pure.obj m ⋙ (linearCoyoneda k X).obj (op ((actor.obj P).obj Q ⊙ₗ Z)) ≅
      MonoidalLeftAction.actionLeft N (ᘁQ) ⋙
        module.pure.obj (MonoidalLeftAction.actionObj (ᘁP) m) ⋙
        (linearCoyoneda k X).obj (op Z)
  /-- Finite sums of pure projectives generate all projective actors. -/
  projectivePresentation (R : A) [Projective R] : PureProjectivePresentation actor R

namespace ExternalDeligneActionData

variable {k C D A M N X}
variable [EnoughProjectives C] [EnoughProjectives D]
variable [IsExactModule C M] [IsExactModule D N]

/-- A pure tensor of projective actors acts projectively on every object of the ordinary Deligne
product.  The object `Z` is arbitrary; in particular it need not be pure or projective. -/
theorem projective_pureAction (data : ExternalDeligneActionData k C D A M N X)
    (P : C) [Projective P] (Q : D) [Projective Q] (Z : X) :
    Projective ((data.actor.obj P).obj Q ⊙ₗ Z) := by
  let _ : Injective P := RigidCategory.injective_of_projective P
  let _ : Injective Q := RigidCategory.injective_of_projective Q
  let _ : Projective (ᘁP) := (projective_leftDual_iff P).2 inferInstance
  let _ : Projective (ᘁQ) := (projective_leftDual_iff Q).2 inferInstance
  let homActed := (linearCoyoneda k X).obj (op ((data.actor.obj P).obj Q ⊙ₗ Z))
  let homZ := (linearCoyoneda k X).obj (op Z)
  have left (n : N) : (data.module.pure.flip.obj n ⋙ homActed).PreservesEpimorphisms := by
    rw [Functor.PreservesEpimorphisms.iso_iff (data.pureActionHomIsoLeft P Q Z n)]
    constructor
    intro U V f hf
    let _ : Epi f := hf
    let _ : IsSplitEpi ((MonoidalLeftAction.actionLeft M (ᘁP)).map f) :=
      IsExactModule.isSplitEpi_actionHomRight (ᘁP) f
    change Epi (homZ.map ((data.module.pure.flip.obj
      (MonoidalLeftAction.actionObj (ᘁQ) n)).map
      ((MonoidalLeftAction.actionLeft M (ᘁP)).map f)))
    infer_instance
  have right (m : M) : (data.module.pure.obj m ⋙ homActed).PreservesEpimorphisms := by
    rw [Functor.PreservesEpimorphisms.iso_iff (data.pureActionHomIsoRight P Q Z m)]
    constructor
    intro U V f hf
    let _ : Epi f := hf
    let _ : IsSplitEpi ((MonoidalLeftAction.actionLeft N (ᘁQ)).map f) :=
      IsExactModule.isSplitEpi_actionHomRight (ᘁQ) f
    change Epi (homZ.map ((data.module.pure.obj
      (MonoidalLeftAction.actionObj (ᘁP) m)).map
      ((MonoidalLeftAction.actionLeft N (ᘁQ)).map f)))
    infer_instance
  let _ : homActed.PreservesEpimorphisms :=
    data.module.preservesEpimorphisms homActed left right
  rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
  change (homActed ⋙ forget (ModuleCat.{max v₄ v₅} k)).PreservesEpimorphisms
  infer_instance

variable [HasFiniteBiproducts X]
variable [∀ Z : X, (MonoidalLeftAction.actionRight A Z).Additive]

/-- **External Deligne products of exact actions are exact** (DSPS Theorem 2.3.7).

The pure case is `projective_pureAction`.  A finite sum of those acted objects is projective;
additivity of the action identifies it with the action of the finite sum.  Mapping the supplied
retract through the action then proves the result for every projective actor. -/
theorem isExactModule (data : ExternalDeligneActionData k C D A M N X) :
    IsExactModule A X where
  projective_actionObj R _ Z := by
    let presentation := data.projectivePresentation R
    have projectiveSummand (i : Fin presentation.n) :
        Projective ((data.actor.obj (presentation.left i)).obj (presentation.right i) ⊙ₗ Z) := by
      let _ : Projective (presentation.left i) := presentation.projective_left i
      let _ : Projective (presentation.right i) := presentation.projective_right i
      exact data.projective_pureAction (presentation.left i) (presentation.right i) Z
    let _ (i : Fin presentation.n) :
        Projective ((data.actor.obj (presentation.left i)).obj (presentation.right i) ⊙ₗ Z) :=
      projectiveSummand i
    have hsum : Projective
        (⨁ fun i ↦ (data.actor.obj (presentation.left i)).obj (presentation.right i) ⊙ₗ Z) :=
      Projective.of_isColimit_cofan (biproduct.isColimit _)
    have hactedSum : Projective
        ((⨁ fun i ↦ (data.actor.obj (presentation.left i)).obj (presentation.right i)) ⊙ₗ Z) :=
      Projective.of_iso ((MonoidalLeftAction.actionRight A Z).mapBiproduct _).symm hsum
    exact Retract.projective (p := hactedSum)
      (presentation.retract.map (MonoidalLeftAction.actionRight A Z))

end ExternalDeligneActionData

namespace IsExactModule

variable {k C D A M N X}
variable [EnoughProjectives C] [EnoughProjectives D]
variable [IsExactModule C M] [IsExactModule D N]
variable [HasFiniteBiproducts X]
variable [∀ Z : X, (MonoidalLeftAction.actionRight A Z).Additive]

/-- The named constructor used by downstream finite-tensor-category developments. -/
theorem of_externalDeligneAction
    (data : ExternalDeligneActionData k C D A M N X) : IsExactModule A X :=
  data.isExactModule

/-- Bimodule specialization of the external theorem.  A right `D₀`-action is written as a left
action of the monoidal opposite `D₀ᴹᵒᵖ`, exactly as in DSPS Definition 2.3.2; no braiding or
ad hoc reversal of the tensor convention is introduced. -/
theorem of_externalDeligneBimodule
    {D₀ : Type u₂} [Category.{v₂} D₀] [MonoidalCategory D₀] [RigidCategory D₀]
    {N₀ : Type u₅} [Category.{v₅} N₀] [MonoidalLeftAction D₀ᴹᵒᵖ N₀]
    [EnoughProjectives D₀ᴹᵒᵖ] [IsExactModule D₀ᴹᵒᵖ N₀]
    (data : ExternalDeligneActionData k C D₀ᴹᵒᵖ A M N₀ X) : IsExactModule A X :=
  data.isExactModule

end IsExactModule

section Semisimple

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {Y : Type u₂} [Category.{v₂} Y] [Abelian Y] [IsFiniteSemisimpleCategory Y]
  [MonoidalLeftAction B Y]

/-- Every object of a finite semisimple abelian category is projective. -/
theorem IsFiniteSemisimpleCategory.projective (y : Y) : Projective y where
  factors f e _ := by
    let _ : IsSplitEpi e :=
      (IsFiniteSemisimpleCategory.isSemisimpleObject _).isSplitEpi e
    exact ⟨f ≫ section_ e, by simp⟩

/-- Every action on a finite semisimple abelian category is exact: every target object is
projective.  This is the concrete specialization used for the native additive-matrix Deligne
product. -/
theorem IsExactModule.of_finiteSemisimple : IsExactModule B Y where
  projective_actionObj R _ y := IsFiniteSemisimpleCategory.projective (R ⊙ₗ y)

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasFiniteBiproducts C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tau Ceti's split additive-matrix Deligne product carries its actual regular action exactly.
This uses the landed abelian and finite-semisimple instances, not an unmerged ordinary-lift API. -/
theorem DeligneProduct.isExactModule_regular :
    IsExactModule (DeligneProduct k C C) (DeligneProduct k C C) :=
  IsExactModule.of_finiteSemisimple

end Semisimple

end TauCeti
