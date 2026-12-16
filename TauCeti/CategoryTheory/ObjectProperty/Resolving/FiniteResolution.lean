/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal

/-!
# Finite (co)resolutions by objects in Ext orthogonals

For a resolving property `P`, a finite coresolution by objects in `P` and its positive
right Ext orthogonal gives membership in `P` and vanishing of Ext from `P` in degree one
higher than the length. If every object of `P` embeds into such an orthogonal object with
cokernel in `P`, this vanishing also characterizes existence of a coresolution of the given
length. Under a uniform projective dimension bound, these coresolutions recover the
resolving property. Its Ext-injectives are uniquely determined among summand-closed
self-orthogonal properties with this finite coresolution class.

If every object admits a special epimorphism from the resolving property, its Ext-injectives
also recover the property by double orthogonality. This gives an order comparison by reverse
inclusion of right orthogonals. The dual results use resolutions by Ext-projectives.

## References

* Maurice Auslander and Idun Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

section Resolving

variable [P.IsARResolving]

/-- A length-`n` coresolution by objects in a resolving property `P` and in its positive
right Ext orthogonal implies membership in `P` and right Ext orthogonality in degree `n + 1`. -/
theorem prop_and_extRightOrthogonal_of_hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal
    {n : ℕ} {M : Cᵒᵖ}
    (h : (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n M) :
    P M.unop ∧ P.extRightOrthogonal.{w} (n + 1) M.unop := by
  induction h with
  | zero M hM =>
    rw [op_iff, prop_inf_iff] at hM
    exact ⟨hM.1, positiveExtRightOrthogonal_iff.1 hM.2 0⟩
  | succ S n hS h₂ _ ih =>
    rw [op_iff, prop_inf_iff] at h₂
    refine ⟨IsARResolving.prop_X₁_of_shortExact hS.unop h₂.1 ih.1, ?_⟩
    rw [extRightOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₁ X hS.unop e
      (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 h₂.2 (n + 1)) hX _)
      (n₀ := n + 1) rfl
    rw [extRightOrthogonal_iff.1 ih.2 hX a, Ext.zero_comp]

variable
  (hstep : ∀ M, P M → ∃ (X Y : C) (f : M ⟶ Y) (g : Y ⟶ X) (zero : f ≫ g = 0),
    (ShortComplex.mk f g zero).ShortExact ∧ P.positiveExtRightOrthogonal.{w} Y ∧ P X)

include hstep

/-- If every object of a resolving property `P` embeds into an object of its positive right
Ext orthogonal with cokernel in `P`, a length-`n` coresolution by the intersection exists
exactly for the objects of `P` that are right Ext orthogonal in degree `n + 1`. -/
theorem hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_iff
    (n : ℕ) (M : C) :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n (op M) ↔
      P M ∧ P.extRightOrthogonal.{w} (n + 1) M := by
  refine Iff.intro
    P.prop_and_extRightOrthogonal_of_hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal ?_
  induction n generalizing M with
  | zero =>
    rintro ⟨hM, h⟩
    exact .zero _ ⟨hM, P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal ▸ h⟩
  | succ n ih =>
    rintro ⟨hM, h⟩
    obtain ⟨X, Y, f, g, zero, hS, hY, hX⟩ := hstep M hM
    exact .succ (ShortComplex.mk f g zero).op n hS.op
      ⟨P.prop_X₂_of_shortExact hS hM hX, hY⟩
      (ih X ⟨hX, extRightOrthogonal_prop_X₃_of_shortExact hS h
        (positiveExtRightOrthogonal_iff.1 hY n)⟩)

variable {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n)

include hd

/-- If every object of `P` has projective dimension at most `n`, then `P` consists exactly
of the objects admitting a length-`n` coresolution by its Ext-injectives. -/
theorem hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_eq :
    ((P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n).unop = P := by
  ext M
  rw [unop_iff, hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_iff P hstep]
  refine and_iff_left_of_imp fun _ ↦ extRightOrthogonal_iff.2 ?_
  intro X hX e
  have := hd X hX
  exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl

/-- Under a uniform projective dimension bound, allowing arbitrary finite coresolution
lengths by the Ext-injectives of `P` recovers exactly `P`. -/
theorem hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolution.unop = P := by
  refine le_antisymm ?_
    ((hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_eq P hstep hd).ge.trans
      (unop_monotone hasFiniteResolutionOfLength.le_hasFiniteResolution))
  intro M hM
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  exact And.left <|
    P.prop_and_extRightOrthogonal_of_hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal h

/-- Under a uniform projective dimension bound, `P` and its Ext-injectives have
the same positive right Ext orthogonal. -/
theorem positiveExtRightOrthogonal_inf_positiveExtRightOrthogonal_eq :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).positiveExtRightOrthogonal =
      P.positiveExtRightOrthogonal := by
  rw [← positiveExtRightOrthogonal_hasFiniteCoresolution,
    hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq P hstep hd]

/-- The Ext-injectives are the unique summand-closed self-orthogonal class whose finite
coresolutions give `P`. -/
theorem hasFiniteCoresolution_eq_iff_eq_inf_positiveExtRightOrthogonal
    (Q : ObjectProperty C) [Q.IsStableUnderRetracts]
    (hQ : Q ≤ Q.positiveExtRightOrthogonal.{w}) :
    Q.op.hasFiniteResolution.unop = P ↔ Q = P ⊓ P.positiveExtRightOrthogonal.{w} := by
  constructor
  · intro h
    rw [← h, positiveExtRightOrthogonal_hasFiniteCoresolution,
      Q.hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq_self hQ]
  · intro h
    rw [h]
    exact hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq P hstep hd

variable
  (hepi : ∀ M : C, ∃ (X : C) (p : X ⟶ M),
    P X ∧ Epi p ∧ P.positiveExtRightOrthogonal.{w} (kernel p))

include hepi

/-- If every object admits a special epimorphism from `P`, the positive double Ext
orthogonal of its Ext-injectives recovers `P` under a uniform projective dimension bound. -/
theorem positiveExtLeftOrthogonal_positiveExtRightOrthogonal_inf_eq :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).positiveExtRightOrthogonal.positiveExtLeftOrthogonal =
      P := by
  rw [positiveExtRightOrthogonal_inf_positiveExtRightOrthogonal_eq P hstep hd,
    P.positiveExtLeftOrthogonal_positiveExtRightOrthogonal_eq_of_exists_epi hepi]

/-- Inclusion in a bounded resolving subcategory can be tested by reverse inclusion
of right orthogonals, using just its Ext-injectives on the left of the test. -/
theorem le_iff_positiveExtRightOrthogonal_inf_le
    (Q : ObjectProperty C) :
    Q ≤ P ↔ (P ⊓ P.positiveExtRightOrthogonal.{w}).positiveExtRightOrthogonal ≤
      Q.positiveExtRightOrthogonal := by
  conv_lhs =>
    rw [← positiveExtLeftOrthogonal_positiveExtRightOrthogonal_inf_eq P hstep hd hepi]
  exact (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal Q (OrderDual.toDual _)).symm

end Resolving

section Coresolving

variable [P.IsARCoresolving]

/-- A length-`n` resolution by objects in a coresolving property `P` and in its positive
left Ext orthogonal implies membership in `P` and left Ext orthogonality in degree `n + 1`. -/
theorem prop_and_extLeftOrthogonal_of_hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal
    {n : ℕ} {M : C}
    (h : (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n M) :
    P M ∧ P.extLeftOrthogonal.{w} (n + 1) M := by
  induction h with
  | zero M hM => exact ⟨hM.1, positiveExtLeftOrthogonal_iff.1 hM.2 0⟩
  | succ S n hS h₂ _ ih =>
    refine ⟨IsARCoresolving.prop_X₃_of_shortExact hS ih.1 h₂.1, ?_⟩
    rw [extLeftOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X e
      (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 h₂.2 (n + 1)) hX _)
      (Nat.one_add (n + 1))
    rw [extLeftOrthogonal_iff.1 ih.2 hX a, Ext.comp_zero]

variable
  (hstep : ∀ M, P M → ∃ (X Y : C) (f : Y ⟶ X) (g : X ⟶ M) (zero : f ≫ g = 0),
    (ShortComplex.mk f g zero).ShortExact ∧ P.positiveExtLeftOrthogonal.{w} X ∧ P Y)

include hstep

/-- If every object of a coresolving property `P` is a quotient of an object of its positive
left Ext orthogonal with kernel in `P`, a length-`n` resolution by the intersection exists
exactly for the objects of `P` that are left Ext orthogonal in degree `n + 1`. -/
theorem hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_iff
    (n : ℕ) (M : C) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n M ↔
      P M ∧ P.extLeftOrthogonal.{w} (n + 1) M := by
  refine Iff.intro
    P.prop_and_extLeftOrthogonal_of_hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal ?_
  induction n generalizing M with
  | zero =>
    rintro ⟨hM, h⟩
    exact .zero _ ⟨hM, P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal ▸ h⟩
  | succ n ih =>
    rintro ⟨hM, h⟩
    obtain ⟨X, Y, f, g, zero, hS, hX, hY⟩ := hstep M hM
    exact .succ (ShortComplex.mk f g zero) n hS
      ⟨P.prop_X₂_of_shortExact hS hY hM, hX⟩
      (ih Y ⟨hY, extLeftOrthogonal_prop_X₁_of_shortExact hS
        (positiveExtLeftOrthogonal_iff.1 hX n) h⟩)

variable {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n)

include hd

/-- If every object of `P` has injective dimension at most `n`, then `P` consists exactly
of the objects admitting a length-`n` resolution by its Ext-projectives. -/
theorem hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_eq :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n = P := by
  ext M
  rw [hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_iff P hstep]
  refine and_iff_left_of_imp fun _ ↦ extLeftOrthogonal_iff.2 ?_
  intro X hX e
  have := hd X hX
  exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl

/-- Under a uniform injective dimension bound, allowing arbitrary finite resolution
lengths by the Ext-projectives of `P` recovers exactly `P`. -/
theorem hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolution = P := by
  refine le_antisymm ?_
    ((hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_eq P hstep hd).ge.trans
      hasFiniteResolutionOfLength.le_hasFiniteResolution)
  intro M hM
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  exact And.left <|
    P.prop_and_extLeftOrthogonal_of_hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal h

/-- Under a uniform injective dimension bound, `P` and its Ext-projectives have
the same positive left Ext orthogonal. -/
theorem positiveExtLeftOrthogonal_inf_positiveExtLeftOrthogonal_eq :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).positiveExtLeftOrthogonal =
      P.positiveExtLeftOrthogonal := by
  rw [← positiveExtLeftOrthogonal_hasFiniteResolution,
    hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq P hstep hd]

/-- The Ext-projectives are the unique summand-closed self-orthogonal class whose finite
resolutions give `P`. -/
theorem hasFiniteResolution_eq_iff_eq_inf_positiveExtLeftOrthogonal
    (Q : ObjectProperty C) [Q.IsStableUnderRetracts]
    (hQ : Q ≤ Q.positiveExtLeftOrthogonal.{w}) :
    Q.hasFiniteResolution = P ↔ Q = P ⊓ P.positiveExtLeftOrthogonal.{w} := by
  constructor
  · intro h
    rw [← h, positiveExtLeftOrthogonal_hasFiniteResolution,
      Q.hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq_self hQ]
  · intro h
    rw [h]
    exact hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq P hstep hd

variable
  (hmono : ∀ M : C, ∃ (X : C) (i : M ⟶ X),
    P X ∧ Mono i ∧ P.positiveExtLeftOrthogonal.{w} (cokernel i))

include hmono

/-- If every object admits a special monomorphism into `P`, the positive double Ext
orthogonal of its Ext-projectives recovers `P` under a uniform injective dimension bound. -/
theorem positiveExtRightOrthogonal_positiveExtLeftOrthogonal_inf_eq :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).positiveExtLeftOrthogonal.positiveExtRightOrthogonal =
      P := by
  rw [positiveExtLeftOrthogonal_inf_positiveExtLeftOrthogonal_eq P hstep hd,
    P.positiveExtRightOrthogonal_positiveExtLeftOrthogonal_eq_of_exists_mono hmono]

/-- Inclusion in a bounded coresolving subcategory can be tested by reverse inclusion
of left orthogonals, using just its Ext-projectives on the left of the test. -/
theorem le_iff_positiveExtLeftOrthogonal_inf_le
    (Q : ObjectProperty C) :
    Q ≤ P ↔ (P ⊓ P.positiveExtLeftOrthogonal.{w}).positiveExtLeftOrthogonal ≤
      Q.positiveExtLeftOrthogonal := by
  conv_lhs =>
    rw [← positiveExtRightOrthogonal_positiveExtLeftOrthogonal_inf_eq P hstep hd hmono]
  exact gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal _ (OrderDual.toDual Q)

end Coresolving

end CategoryTheory.ObjectProperty
