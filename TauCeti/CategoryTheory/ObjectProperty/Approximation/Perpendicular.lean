/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Approximation
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Special approximations from relative generators and cogenerators

Write `Y` for the positive right Ext orthogonal of `W` and `X` for the positive left Ext
orthogonal of `Y`. Suppose every object of `Y` is a quotient of an object of `W` with kernel
in `Y`. The Auslander–Buchweitz sequences of an object with a finite `Y`-coresolution
give a special right `X`-approximation and a special left `Y`-approximation.

If `W` is closed under retracts, each object of `X` with a length-`n` coresolution by `Y`
has one of the same length by `W`. In particular this direction does not require
self-orthogonality of `W`. The dual assertions concern resolutions and relative cogenerators.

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

/-- A relative generator contains the Ext-projectives of the class it generates when it
is closed under retracts. Only degree one is needed. -/
theorem extLeftOrthogonal_one_inf_le_of_exists_epi [W.IsStableUnderRetracts]
    {P : ObjectProperty C}
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ P (kernel p)) :
    P.extLeftOrthogonal.{w} 1 ⊓ P ≤ W := by
  rintro Y ⟨hX, hY⟩
  obtain ⟨B, p, hB, _, hK⟩ := hstep hY
  obtain ⟨s, hs⟩ := (kernelSequence_shortExact p).extClass_eq_zero_iff_exists_section.1
    (extLeftOrthogonal_iff.1 hX hK _)
  exact W.prop_of_retract ⟨s, p, hs⟩ hB

/-- A relative cogenerator closed under retracts contains the Ext-injectives of the class
it cogenerates. -/
theorem extRightOrthogonal_one_inf_le_of_exists_mono [W.IsStableUnderRetracts]
    {P : ObjectProperty C}
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ P (cokernel i)) :
    P.extRightOrthogonal.{w} 1 ⊓ P ≤ W := by
  rintro Y ⟨hX, hY⟩
  obtain ⟨B, i, hB, _, hK⟩ := hstep hY
  obtain ⟨r, hr⟩ := (cokernelSequence_shortExact i).exists_f_comp_eq_of_ext_eq_zero
    (extRightOrthogonal_iff.1 hX hK) (𝟙 Y)
  exact W.prop_of_retract ⟨i, r, hr⟩ hB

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
    let S := ShortComplex.mk (𝟙 M) (0 : M ⟶ 0) (by simp)
    have hS := ShortComplex.Splitting.ofIsIsoOfIsZero S
      (inferInstanceAs (IsIso (𝟙 M))) (isZero_zero C)
    exact ⟨0, M, 𝟙 M, 0, S.zero, hS.shortExact, isLeftApproximation_id h,
      W.positiveExtRightOrthogonal.positiveExtLeftOrthogonal_of_projective 0⟩
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := h.exists_shortExact_of_epi_succ hstep
    have hx := W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX)
    exact ⟨X, Y, i, p, w, hS, hS.isLeftApproximation hY
      (positiveExtLeftOrthogonal_iff.1 hx 0), hx⟩

variable [W.IsStableUnderRetracts]

/-- Inside the double orthogonal, a coresolution by the right orthogonal can be replaced by
one of the same length by `W`. -/
theorem hasFiniteCoresolutionOfLength_of_positiveExtLeftOrthogonal
    (hX : W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal M)
    (hM : W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolutionOfLength n (op M)) :
    W.op.hasFiniteResolutionOfLength n (op M) := by
  have hle := W.extLeftOrthogonal_one_inf_le_of_exists_epi hstep
  cases n with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property, op_iff, Opposite.unop_op] at hM
    exact .zero _ (hle M ⟨positiveExtLeftOrthogonal_iff.1 hX 0, hM⟩)
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX', hY⟩ := hM.exists_shortExact_of_epi_succ hstep
    have hx := W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX')
    have h := W.positiveExtRightOrthogonal.positiveExtLeftOrthogonal.prop_X₂_of_shortExact hS hX hx
    exact .succ _ n hS.op (hle Y ⟨positiveExtLeftOrthogonal_iff.1 h 0, hY⟩) hX'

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
    let S := ShortComplex.mk (0 : 0 ⟶ M) (𝟙 M) (by simp)
    have hS := ShortComplex.Splitting.ofIsZeroOfIsIso S
      (isZero_zero C) (inferInstanceAs (IsIso (𝟙 M)))
    exact ⟨M, 0, 0, 𝟙 M, S.zero, hS.shortExact, isRightApproximation_id h,
      W.positiveExtLeftOrthogonal.positiveExtRightOrthogonal_of_injective 0⟩
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX, hY⟩ := h.exists_shortExact_of_mono_succ hstep
    have hx := W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX)
    exact ⟨Y, X, i, p, w, hS, hS.isRightApproximation hY
      (positiveExtRightOrthogonal_iff.1 hx 0), hx⟩

variable [W.IsStableUnderRetracts]

/-- Inside the double orthogonal, a resolution by the left orthogonal can be replaced by
one of the same length by `W`. -/
theorem hasFiniteResolutionOfLength_of_positiveExtRightOrthogonal
    (hX : W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal M)
    (hM : W.positiveExtLeftOrthogonal.{w}.hasFiniteResolutionOfLength n M) :
    W.hasFiniteResolutionOfLength n M := by
  have hle := W.extRightOrthogonal_one_inf_le_of_exists_mono hstep
  cases n with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property] at hM
    exact .zero _ (hle M ⟨positiveExtRightOrthogonal_iff.1 hX 0, hM⟩)
  | succ n =>
    obtain ⟨X, Y, i, p, w, hS, hX', hY⟩ := hM.exists_shortExact_of_mono_succ hstep
    have hx := W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{w}
      X (hasFiniteResolutionOfLength.le_hasFiniteResolution _ hX')
    have h := W.positiveExtLeftOrthogonal.positiveExtRightOrthogonal.prop_X₂_of_shortExact hS hx hX
    exact .succ _ n hS (hle Y ⟨positiveExtRightOrthogonal_iff.1 h 0, hY⟩) hX'

end Cogenerator

end CategoryTheory.ObjectProperty
