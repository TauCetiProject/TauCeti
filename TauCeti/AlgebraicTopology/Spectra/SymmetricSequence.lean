/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed
public import TauCeti.CategoryTheory.FiniteBijection.Shuffle
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Braided
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Closed
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Colimits

/-!
# Symmetric sequences of pointed simplicial sets

A symmetric sequence of pointed simplicial sets is a functor `X` from the finite-bijection
groupoid to pointed simplicial sets: a sequence of pointed simplicial sets `X_n`, the value at
the standard finite set `Fin n`, with a based action of the symmetric group `Σ_n` on each.

Symmetric sequences carry the Day convolution product along the block sum of finite sets. Its
`n`-th level is the left Kan extension
`(X ⊗ Y)_n = colim_{Fin p ⊕ Fin q ≃ Fin n} X_p ∧ Y_q`,
which Hovey, Shipley and Smith write as the wedge `⋁_{p+q=n} (Σ_n)₊ ∧_{Σ_p × Σ_q} (X_p ∧ Y_q)`
of induced representations. This wedge formula is `DayFunctor.isColimitShuffleCofan`: the level
`(X ⊗ Y)_n` is the wedge over the subsets `S` of `Fin n` of `X_{#S} ∧ Y_{#Sᶜ}`, included along the
shuffles of `S`, which represent the cosets `Σ_n / (Σ_p × Σ_q)`. We define
`SymmetricSequence` as Mathlib's type synonym `FiniteBijection ⊛⥤ PointedSSet` carrying the Day
convolution monoidal structure, and check that the hypotheses of Mathlib's construction hold:

* pointed simplicial sets have all small colimits, as an undercategory of simplicial sets, so
  the Day convolution and its unit exist as pointwise left Kan extensions;
* the smash product of pointed simplicial sets is closed and symmetric, so smashing with a fixed
  pointed simplicial set on either side preserves colimits.

As the block sum on finite sets and the smash product are symmetric, Day convolution makes
symmetric sequences a symmetric monoidal category. Its unit is the zero sphere `S⁰` in level
zero and the point in every positive level: the instance `DayFunctor.isIso_ν` identifies level
zero with `S⁰`, and `SymmetricSequence.isInitialUnitObj` shows that each positive level, which
receives no bijection from `Fin 0`, is initial, that is, isomorphic to the one-point pointed
simplicial set.

Pointed simplicial sets are complete and closed, so this symmetric monoidal structure is closed:
the internal hom of symmetric sequences has levels
`Hom(X, Y)_n = ∫_k Map_*(X_k, Y_(k+n))`, the end over the finite-bijection groupoid. Hovey, Shipley
and Smith write it as the product `∏_k Map_{Σ_k}(X_k, Y_(k+n))` of equivariant mapping spaces; that
identification is not formalized here.

Symmetric spectra are the modules over the commutative monoid of spheres in this symmetric
monoidal category. Limits and colimits of symmetric sequences are computed levelwise, using the
equivalence `DayFunctor.equiv` with the underlying functor category. Day convolution preserves
colimits separately in each variable.

## Main definitions

* `SymmetricSequence`: symmetric sequences of pointed simplicial sets, with the Day convolution
  product.
* The symmetric monoidal structure on `SymmetricSequence`, the instance
  `DayFunctor.symmetricCategory`, and its closed structure, the instance
  `DayFunctor.monoidalClosed`.

## Main statements

* `SymmetricSequence.isInitialUnitObj`: the unit symmetric sequence is initial in every positive
  level.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Section 2.1.
-/

public section

universe v w u

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

open scoped DayFunctor

/-- Symmetric sequences of pointed simplicial sets: functors from the finite-bijection groupoid
to pointed simplicial sets, with the Day convolution product along the block sum. -/
abbrev SymmetricSequence := FiniteBijection ⊛⥤ PointedSSet.{u}

/-- Limits of symmetric sequences are the limits of their underlying functors. -/
noncomputable instance SymmetricSequence.hasLimitsOfShape (J : Type w) [Category.{v} J]
    [HasLimitsOfShape J PointedSSet.{u}] : HasLimitsOfShape J SymmetricSequence.{u} :=
  Adjunction.hasLimitsOfShape_of_equivalence
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor

/-- Symmetric sequences of small pointed simplicial sets have all small limits. -/
noncomputable instance SymmetricSequence.hasLimits : HasLimits SymmetricSequence.{u} where
  has_limits_of_shape := inferInstance

/-- Colimits of symmetric sequences are the colimits of their underlying functors. -/
noncomputable instance SymmetricSequence.hasColimitsOfShape (J : Type w) [Category.{v} J]
    [HasColimitsOfShape J PointedSSet.{u}] : HasColimitsOfShape J SymmetricSequence.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor

/-- Symmetric sequences have all colimits small in the universe of their simplices. -/
noncomputable instance SymmetricSequence.hasColimits : HasColimits SymmetricSequence.{u} where
  has_colimits_of_shape := inferInstance

/-- Day convolution with a fixed symmetric sequence preserves levelwise colimits. -/
instance SymmetricSequence.preservesColimitsOfShape_tensorLeft
    (J : Type w) [Category.{v} J] [HasColimitsOfShape J PointedSSet.{u}]
    (X : SymmetricSequence.{u}) : PreservesColimitsOfShape J (tensorLeft X) := by
  have : PreservesColimitsOfShape J
      (LawfulDayConvolutionMonoidalCategoryStruct.ι
        FiniteBijection PointedSSet.{u} SymmetricSequence.{u}) :=
    inferInstanceAs (PreservesColimitsOfShape J
      (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor)
  have : ReflectsColimitsOfShape J
      (LawfulDayConvolutionMonoidalCategoryStruct.ι
        FiniteBijection PointedSSet.{u} SymmetricSequence.{u}) :=
    inferInstanceAs (ReflectsColimitsOfShape J
      (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor)
  exact LawfulDayConvolutionMonoidalCategoryStruct.preservesColimitsOfShape_tensorLeft
    FiniteBijection PointedSSet.{u} SymmetricSequence.{u} X

/-- Day convolution preserves all colimits small in the simplex universe. -/
instance SymmetricSequence.preservesColimits_tensorLeft (X : SymmetricSequence.{u}) :
    PreservesColimits (tensorLeft X) where
  preservesColimitsOfShape := inferInstance

/-- Day convolution with a fixed symmetric sequence on the right also preserves colimits small in
the simplex universe, by the braiding. -/
instance SymmetricSequence.preservesColimits_tensorRight (X : SymmetricSequence.{u}) :
    PreservesColimits (tensorRight X) where
  preservesColimitsOfShape := { preservesColimit := inferInstance }

/- Day convolution makes symmetric sequences of pointed simplicial sets a symmetric monoidal
category, through the instance `DayFunctor.symmetricCategory`. -/
noncomputable example : SymmetricCategory SymmetricSequence.{u} := inferInstance

/- The wedge formula `DayFunctor.isColimitShuffleCofan` applies to symmetric sequences. -/
noncomputable example (X Y : SymmetricSequence.{u}) (n : FiniteBijection) :=
  DayFunctor.isColimitShuffleCofan X Y n

/- The Day convolution of symmetric sequences is closed, through the instance
`DayFunctor.monoidalClosed`, with the internal hom `DayFunctor.internalHom`. -/
noncomputable example : MonoidalClosed SymmetricSequence.{u} := inferInstance

/-- The unit symmetric sequence is initial, the point, in every positive level `n + 1`: no
bijection reaches `Fin (n + 1)` from `Fin 0`. -/
noncomputable def SymmetricSequence.isInitialUnitObj (n : ℕ) :
    Limits.IsInitial ((𝟙_ SymmetricSequence.{u}).functor.obj (FiniteBijection.mk (n + 1))) :=
  letI := LawfulDayConvolutionMonoidalCategoryStruct.convolutionUnit
    FiniteBijection PointedSSet.{u} SymmetricSequence.{u}
  DayFunctor.ι_obj (𝟙_ SymmetricSequence.{u}) ▸ Functor.isInitialDayConvolutionUnitObj _

open MorphismProperty

/-- Convolution with a fixed symmetric sequence preserves a left lifting property levelwise
if cotensoring by its levels preserves the class of right maps. -/
lemma SymmetricSequence.llp_whiskerLeft_level {W : MorphismProperty PointedSSet.{u}}
    (X : SymmetricSequence.{u})
    (hX : ∀ (n : ℕ) ⦃E B : PointedSSet.{u}⦄ (p : E ⟶ B), W p →
      W ((PointedSSet.ihom (X.functor.obj (FiniteBijection.mk n))).map p))
    {Y Z : SymmetricSequence.{u}} {i : Y ⟶ Z}
    (hi : ∀ n : ℕ, W.llp (i.natTrans.app (FiniteBijection.mk n))) (m : ℕ) :
    W.llp ((X ◁ i).natTrans.app (FiniteBijection.mk m)) := by
  let M := FiniteBijection.mk m
  have hs (S : Finset (Fin m)) :
      W.llp (X.functor.obj (FiniteBijection.mk S.card) ◁
        i.natTrans.app (FiniteBijection.mk Sᶜ.card)) := by
    intro E B p hp
    exact ((CategoryTheory.ihom.adjunction _).hasLiftingProperty_iff _ _).2
      (hi _ _ (hX _ _ hp))
  refine IsStableUnderColimitsOfShape.condition (W := W.llp) _ _ _ _
    (DayFunctor.isColimitShuffleCofan X Y M) (DayFunctor.isColimitShuffleCofan X Z M)
    (Discrete.natTrans fun S ↦ X.functor.obj (FiniteBijection.mk S.as.card) ◁
      i.natTrans.app (FiniteBijection.mk S.asᶜ.card)) (fun S ↦ hs S.as) _ ?_
  rintro ⟨S⟩
  -- The shuffle cofan legs are the Day units followed by the respective shuffle maps.
  -- Work with these composites directly so that rewriting never transports the cofan point.
  let σ := FiniteBijection.shuffle (n := M) S
  let r := FiniteBijection.mk S.card
  let t := FiniteBijection.mk Sᶜ.card
  -- The colimit condition presents each injection as the corresponding cocone component.
  change (DayFunctor.shuffleCofan X Y M).inj S ≫ (X ◁ i).natTrans.app M =
    X.functor.obj r ◁ i.natTrans.app t ≫ (DayFunctor.shuffleCofan X Z M).inj S
  dsimp only [DayFunctor.shuffleCofan_inj, DayFunctor.shuffleCofan_pt]
  rw [Category.assoc, NatTrans.naturality]
  exact DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc X i r t ((X ⊗ Z).functor.map σ)

end TauCeti
