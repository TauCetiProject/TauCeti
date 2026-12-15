/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Approximation
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal

/-!
# Special approximations from relative generators and cogenerators

Write `Y` for the positive right Ext orthogonal of `W` and `X` for the positive left Ext
orthogonal of `Y`. Suppose every object of `Y` is a quotient of an object of `W` with kernel
in `Y`. The Auslander–Buchweitz sequences of an object with a finite `Y`-coresolution
give a special right `X`-approximation and a special left `Y`-approximation.

If `W` is closed under retracts, a length-`n` coresolution of `M` by `Y` can be replaced
by one of the same length by `W` whenever `Ext¹(M, Y)` vanishes on `Y`. In particular this
applies to every object of `X`, even without self-orthogonality of `W`. The dual assertions
concern resolutions and relative cogenerators.

## References

* M. Auslander and R.-O. Buchweitz, *The homological theory of maximal Cohen-Macaulay
  approximations*, Mémoires de la Société Mathématique de France 38 (1989), Theorem 1.1.
* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Opposite TauCeti ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (W : ObjectProperty C) {M : C} {n : ℕ}

section Generator

variable (hstep : ∀ ⦃Y⦄, W.positiveExtRightOrthogonal.{w} Y →
  ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ W.positiveExtRightOrthogonal.{w} (kernel p))

include hstep

/-- A finite coresolution by the right orthogonal gives a special right approximation by
its left orthogonal. -/
theorem exists_shortExact_isRightApproximation_of_hasFiniteCoresolution
    (hM : W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolution (op M)) :
    ∃ (X Y : C) (i : Y ⟶ X) (p : X ⟶ M) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
        W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal.IsRightApproximation p ∧
        W.positiveExtRightOrthogonal.{w} Y := by
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := h.exists_shortExact_of_epi hstep
  have hx := W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{w}
    X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX)
  exact ⟨X, Y, i, p, w, hS, hS.isRightApproximation hx
    (W.positiveExtRightOrthogonal.le_extRightOrthogonal_positiveExtLeftOrthogonal 0 Y hY), hY⟩

/-- A finite coresolution by the right orthogonal gives a special left approximation by
that orthogonal. -/
theorem exists_shortExact_isLeftApproximation_of_hasFiniteCoresolution
    (hM : W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolution (op M)) :
    ∃ (X Y : C) (i : M ⟶ Y) (p : Y ⟶ X) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ W.positiveExtRightOrthogonal.{w}.IsLeftApproximation i ∧
        W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal X := by
  obtain ⟨n, h⟩ := hasFiniteResolution_iff.1 hM
  cases n with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property, op_iff, Opposite.unop_op] at h
    exact ⟨0, M, 𝟙 M, 0, by simp,
      (ExactStructure.abelian_conflation _).1 ((ExactStructure.abelian C).conflation_id_zero M),
      isLeftApproximation_id h,
      W.positiveExtRightOrthogonal.positiveExtLeftOrthogonal_of_projective 0⟩
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := h.exists_shortExact_of_epi_succ hstep
    have hx := W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX)
    exact ⟨X, Y, i, p, w, hS, hS.isLeftApproximation hY
      (positiveExtLeftOrthogonal_iff.1 hx 0), hx⟩

variable [W.IsStableUnderRetracts]

/-- For a retract-closed relative generator `W` of its right orthogonal, degree-one left
orthogonality to that class suffices to replace a coresolution by one of the same length by `W`. -/
theorem hasFiniteCoresolutionOfLength_of_extLeftOrthogonal_one
    (hX : W.positiveExtRightOrthogonal.{w}.extLeftOrthogonal 1 M)
    (hM : W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolutionOfLength n (op M)) :
    W.op.hasFiniteResolutionOfLength n (op M) := by
  have hle := W.extLeftOrthogonal_one_inf_le_of_exists_epi hstep
  cases n with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property, op_iff, Opposite.unop_op] at hM
    exact .zero _ (hle M ⟨hX, hM⟩)
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX', hY⟩ := hM.exists_shortExact_of_epi_succ hstep
    have hx := W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX')
    have h := (W.positiveExtRightOrthogonal.extLeftOrthogonal 1).prop_X₂_of_shortExact
      hS hX (positiveExtLeftOrthogonal_iff.1 hx 0)
    exact .succ _ n hS.op (hle Y ⟨h, hY⟩) hX'

/-- If objects of the double orthogonal have finite coresolutions by the right
orthogonal, then finite coresolutions by its retract-closed relative generator describe
the double orthogonal. -/
theorem hasFiniteCoresolution_eq_positiveExtLeftOrthogonal
    (hfin : W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal ≤
      W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolution.unop) :
    W.op.hasFiniteResolution.unop = W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal := by
  refine le_antisymm W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal
    fun M hX ↦ ?_
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 (hfin M hX)
  exact hasFiniteResolutionOfLength.le_hasFiniteResolution _
    (W.hasFiniteCoresolutionOfLength_of_extLeftOrthogonal_one hstep
      (positiveExtLeftOrthogonal_iff.1 hX 0) h)

end Generator

section Cogenerator

variable (hstep : ∀ ⦃Y⦄, W.positiveExtLeftOrthogonal.{w} Y →
  ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ W.positiveExtLeftOrthogonal.{w} (cokernel i))

include hstep

/-- A finite resolution by the left orthogonal gives a special left approximation by
its right orthogonal. -/
theorem exists_shortExact_isLeftApproximation_of_hasFiniteResolution
    (hM : W.positiveExtLeftOrthogonal.{w}.hasFiniteResolution M) :
    ∃ (X Y : C) (i : M ⟶ Y) (p : Y ⟶ X) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
        W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal.IsLeftApproximation i ∧
        W.positiveExtLeftOrthogonal.{w} X := by
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := h.exists_shortExact_of_mono hstep
  have hx := W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{w}
    X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX)
  exact ⟨Y, X, i, p, w, hS, hS.isLeftApproximation hx
    (W.positiveExtLeftOrthogonal.le_extLeftOrthogonal_positiveExtRightOrthogonal 0 Y hY), hY⟩

/-- A finite resolution by the left orthogonal gives a special right approximation by
that orthogonal. -/
theorem exists_shortExact_isRightApproximation_of_hasFiniteResolution
    (hM : W.positiveExtLeftOrthogonal.{w}.hasFiniteResolution M) :
    ∃ (X Y : C) (i : Y ⟶ X) (p : X ⟶ M) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ W.positiveExtLeftOrthogonal.{w}.IsRightApproximation p ∧
        W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal Y := by
  obtain ⟨n, h⟩ := hasFiniteResolution_iff.1 hM
  cases n with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property] at h
    exact ⟨M, 0, 0, 𝟙 M, by simp,
      (ExactStructure.abelian_conflation _).1 ((ExactStructure.abelian C).conflation_zero_id M),
      isRightApproximation_id h,
      W.positiveExtLeftOrthogonal.positiveExtRightOrthogonal_of_injective 0⟩
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := h.exists_shortExact_of_mono_succ hstep
    have hx := W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX)
    exact ⟨Y, X, i, p, w, hS, hS.isRightApproximation hY
      (positiveExtRightOrthogonal_iff.1 hx 0), hx⟩

variable [W.IsStableUnderRetracts]

/-- For a retract-closed relative cogenerator `W` of its left orthogonal, degree-one right
orthogonality to that class suffices to replace a resolution by one of the same length by `W`. -/
theorem hasFiniteResolutionOfLength_of_extRightOrthogonal_one
    (hX : W.positiveExtLeftOrthogonal.{w}.extRightOrthogonal 1 M)
    (hM : W.positiveExtLeftOrthogonal.{w}.hasFiniteResolutionOfLength n M) :
    W.hasFiniteResolutionOfLength n M := by
  have hle := W.extRightOrthogonal_one_inf_le_of_exists_mono hstep
  cases n with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property] at hM
    exact .zero _ (hle M ⟨hX, hM⟩)
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX', hY⟩ := hM.exists_shortExact_of_mono_succ hstep
    have hx := W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX')
    have h := (W.positiveExtLeftOrthogonal.extRightOrthogonal 1).prop_X₂_of_shortExact
      hS (positiveExtRightOrthogonal_iff.1 hx 0) hX
    exact .succ _ n hS (hle Y ⟨h, hY⟩) hX'

/-- If objects of the double orthogonal have finite resolutions by the left
orthogonal, then finite resolutions by its retract-closed relative cogenerator describe
the double orthogonal. -/
theorem hasFiniteResolution_eq_positiveExtRightOrthogonal
    (hfin : W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal ≤
      W.positiveExtLeftOrthogonal.{w}.hasFiniteResolution) :
    W.hasFiniteResolution = W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal := by
  refine le_antisymm W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal
    fun M hX ↦ ?_
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 (hfin M hX)
  exact hasFiniteResolutionOfLength.le_hasFiniteResolution _
    (W.hasFiniteResolutionOfLength_of_extRightOrthogonal_one hstep
      (positiveExtRightOrthogonal_iff.1 hX 0) h)

end Cogenerator

end CategoryTheory.ObjectProperty
