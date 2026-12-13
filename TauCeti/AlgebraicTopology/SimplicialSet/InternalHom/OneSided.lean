/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Mapping spaces into left and right fibrations

For a left fibration `p : E ⟶ S`, the simplicial set of lifts of any diagram `f : K ⟶ S`
is Kan. Restriction along a monomorphism is a Kan fibration. For a left anodyne
extension it is a trivial fibration, so a prescribed partial lift extends with a
contractible space of choices. Conversely, testing this last property detects left
fibrations. The dual results hold for right fibrations.

These are relative mapping spaces over a fixed diagram, so the base itself need not
be a quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, §2.1.2.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed MorphismProperty Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace SSet

open modelCategoryQuillen

variable {E S K L : SSet.{u}} {p : E ⟶ S} {f : K ⟶ S}

namespace ihomOver

/-- Relative maps into a left fibration form a Kan complex. -/
instance kanComplex_of_leftFibration [LeftFibration p] : KanComplex (ihomOver p f : SSet) := by
  rw [ihomOver_eq_fiber]
  infer_instance

/-- Relative maps into a right fibration form a Kan complex. -/
instance kanComplex_of_rightFibration [RightFibration p] : KanComplex (ihomOver p f : SSet) := by
  rw [ihomOver_eq_fiber]
  infer_instance

/-- Relative maps into a left fibration restrict along a monomorphism by a Kan fibration. -/
instance fibration_pre_of_leftFibration (i : L ⟶ K) [Mono i] [LeftFibration p] :
    Fibration (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : LeftFibration (pre (p := p) (f := f) i) :=
    ⟨leftFibrations.of_isPullback (isPullback_pre sq) (leftFibration_pullbackObjObjπ sq).mem⟩
  exact LeftFibration.fibration_of_kanComplex _

/-- Relative maps into a right fibration restrict along a monomorphism by a Kan fibration. -/
instance fibration_pre_of_rightFibration (i : L ⟶ K) [Mono i] [RightFibration p] :
    Fibration (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : RightFibration (pre (p := p) (f := f) i) :=
    ⟨rightFibrations.of_isPullback (isPullback_pre sq) (rightFibration_pullbackObjObjπ sq).mem⟩
  exact RightFibration.fibration_of_kanComplex _

/-- If every pushout-product of `i` with a monomorphism has the left lifting property
against `p`, then restriction `pre i` over any diagram `f : K ⟶ S` has the right lifting
property against all monomorphisms. -/
lemma rlp_pre_of_pushoutObjObjι {i : L ⟶ K}
    (h : ∀ ⦃A B : SSet.{u}⦄ {j : A ⟶ B} [Mono j]
      (t : (curriedTensor SSet).PushoutObjObj i j), HasLiftingProperty t.ι p) :
    (monomorphisms SSet.{u}).rlp (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  refine (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_pre sq) ?_
  intro A B j (_ : Mono j)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  exact (internalHomAdjunction₂.hasLiftingProperty_iff t sq).mp (h t)

/-- If restriction along `i` is surjective on vertices over every diagram `f : K ⟶ S`,
then `i` has the left lifting property against `p`. -/
lemma hasLiftingProperty_of_surjective_pre {i : L ⟶ K}
    (h : ∀ f : K ⟶ S, Function.Surjective ((pre (p := p) (f := f) i).app (op ⦋0⦌))) :
    HasLiftingProperty i p where
  sq_hasLift {a b} sq := by
    obtain ⟨x, hx⟩ := h b (obj₀Equiv.symm ⟨a, sq.w⟩)
    refine ⟨⟨{ l := (obj₀Equiv x).val, fac_left := ?_, fac_right := (obj₀Equiv x).property }⟩⟩
    rw [← obj₀Equiv_pre_app_coe, hx, Equiv.apply_symm_apply]

end ihomOver

/-- The left fibration condition is equivalent to triviality of the restriction fibrations
on spaces of lifts along all left anodyne extensions. -/
theorem leftFibration_iff_rlp_ihomOver_pre (p : E ⟶ S) :
    LeftFibration p ↔ ∀ ⦃L K : SSet.{u}⦄ (i : L ⟶ K), leftAnodyneExtensions i →
      ∀ f : K ⟶ S, (monomorphisms SSet.{u}).rlp (ihomOver.pre (p := p) (f := f) i) := by
  constructor
  · intro hp L K i hi f
    exact ihomOver.rlp_pre_of_pushoutObjObjι fun {_ _ _} _ t ↦
      (leftAnodyneExtensions_pushoutObjObjι' t hi).hasLiftingProperty p
  · intro h
    rw [leftFibration_iff_hasLiftingProperty]
    intro n i hi
    exact ihomOver.hasLiftingProperty_of_surjective_pre fun f ↦
      exists_app_eq_of_rlp (h _ (leftAnodyneExtensions.horn_ι hi) f)

/-- A right fibration is characterized by trivial restriction fibrations on spaces of
lifts along right anodyne extensions. -/
theorem rightFibration_iff_rlp_ihomOver_pre (p : E ⟶ S) :
    RightFibration p ↔ ∀ ⦃L K : SSet.{u}⦄ (i : L ⟶ K), rightAnodyneExtensions i →
      ∀ f : K ⟶ S, (monomorphisms SSet.{u}).rlp (ihomOver.pre (p := p) (f := f) i) := by
  constructor
  · intro hp L K i hi f
    exact ihomOver.rlp_pre_of_pushoutObjObjι fun {_ _ _} _ t ↦
      (rightAnodyneExtensions_pushoutObjObjι' t hi).hasLiftingProperty p
  · intro h
    rw [rightFibration_iff_hasLiftingProperty]
    intro n i hi
    exact ihomOver.hasLiftingProperty_of_surjective_pre fun f ↦
      exists_app_eq_of_rlp (h _ (rightAnodyneExtensions.horn_ι hi) f)

end SSet
