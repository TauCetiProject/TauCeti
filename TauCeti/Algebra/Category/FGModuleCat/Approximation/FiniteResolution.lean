/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Category.FGModuleCat.Approximation.Special
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.FiniteResolution

/-!
# Bounded coresolutions in resolving subcategories of finite modules

Let `P` be a contravariantly finite resolving subcategory and let `W` be its
intersection with its positive right Ext orthogonal. In the induced exact structure on `P`,
the objects of `W` are precisely the injectives. Given enough ambient injectives, the
special approximation sequences supply a short exact sequence
`0 ⟶ M ⟶ Y ⟶ X ⟶ 0` for every `M` in `P`, with `Y` in `W` and `X` in `P`.

The length of a coresolution by `W` is detected by vanishing of Ext from `P`. If every
object of `P` has projective dimension at most `n`, then `P` consists precisely of the
objects admitting a length-`n` coresolution by `W`. The same holds for coresolutions of
arbitrary finite length. In particular `W` determines both the right orthogonal of `P`
and `P` itself. Conversely, `W` is the only summand-closed self-orthogonal class with this
finite coresolution property. The order comparison tests inclusion in `P` by reverse
inclusion of right orthogonals. These results give the coresolution step in the inverse
Auslander–Reiten correspondence, before choosing a finite additive generator for `W`.

The dual results concern covariantly finite coresolving subcategories and a uniform
injective dimension bound. Both sets of results apply to Artin algebras. In a module
universe containing the algebra and the coefficient ring, use
`TauCeti.FGModuleCat.enoughInjectives_of_artinAlgebra` from `MatlisDuality.Injective`
and `FGModuleCat.enoughProjectives` from `FGModuleCat.Projective`.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
* O. Iyama and X. Zhang, *Tilting modules over Auslander–Gorenstein algebras*,
  Pacific Journal of Mathematics 298 (2019), 399–416, Theorem 2.1, for right modules
  over finite-dimensional algebras over an algebraically closed field.
* H. Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  Remark 7.1.9(1), for the terms of the special approximation sequences.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.ObjectProperty Opposite

universe u v w

variable {A : Type u} [Ring A] [IsArtinianRing A] [HasExt.{w} (FGModuleCat.{v} A)]
  (P : ObjectProperty (FGModuleCat.{v} A))

section Resolving

variable [EnoughInjectives (FGModuleCat.{v} A)] [P.IsARResolving]

/-- A finite module has a length-`n` coresolution by the Ext-injectives of `P` exactly when
it belongs to `P` and has vanishing Ext from `P` in degree `n + 1`. -/
theorem hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_iff
    (hP : P.IsContravariantlyFinite) (n : ℕ) (M : FGModuleCat.{v} A) :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n (op M) ↔
      P M ∧ P.extRightOrthogonal.{w} (n + 1) M := by
  refine P.hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_iff ?_ n M
  intro N _
  obtain ⟨X, Y, f, g, zero, hS, hY, hX⟩ :=
    exists_shortExact_isLeftApproximation_positiveExtRightOrthogonal P hP N
  exact ⟨X, Y, f, g, zero, hS, hY.prop, hX⟩

/-- A uniform projective dimension bound on `P` bounds the length of coresolutions
by its Ext-injectives. This bound concerns all objects of `P`, including the objects
against which Ext is tested. -/
theorem hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_eq
    (hP : P.IsContravariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n) :
    ((P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n).unop = P := by
  ext M
  rw [unop_iff, hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_iff P hP]
  refine and_iff_left_of_imp fun _ ↦ extRightOrthogonal_iff.2 ?_
  intro X hX e
  have := hd X hX
  exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl

/-- Under a uniform projective dimension bound, allowing arbitrary finite coresolution
lengths by the Ext-injectives of `P` recovers exactly `P`. -/
theorem hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq
    (hP : P.IsContravariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolution.unop = P := by
  refine le_antisymm ?_
    ((hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_eq P hP hd).ge.trans
      (unop_monotone hasFiniteResolutionOfLength.le_hasFiniteResolution))
  intro M hM
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  exact (P.hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal h).1

/-- The Ext-injectives of a contravariantly finite resolving subcategory of bounded
projective dimension have the same positive right Ext orthogonal as the whole subcategory. -/
theorem positiveExtRightOrthogonal_inf_positiveExtRightOrthogonal_eq
    (hP : P.IsContravariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).positiveExtRightOrthogonal =
      P.positiveExtRightOrthogonal := by
  rw [← positiveExtRightOrthogonal_hasFiniteCoresolution,
    hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq P hP hd]

/-- Recover a bounded resolving subcategory as the positive double Ext orthogonal
of its Ext-injectives. -/
theorem positiveExtLeftOrthogonal_positiveExtRightOrthogonal_inf_eq
    (hP : P.IsContravariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).positiveExtRightOrthogonal.positiveExtLeftOrthogonal =
      P := by
  rw [positiveExtRightOrthogonal_inf_positiveExtRightOrthogonal_eq P hP hd,
    positiveExtLeftOrthogonal_positiveExtRightOrthogonal_eq P hP]

/-- The Ext-injectives are the unique summand-closed self-orthogonal class whose finite
coresolutions give `P`. In particular any candidate for the additive closure of a tilting
module can be tested against this intersection. -/
theorem hasFiniteCoresolution_eq_iff_eq_inf_positiveExtRightOrthogonal
    (hP : P.IsContravariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n)
    (Q : ObjectProperty (FGModuleCat.{v} A)) [Q.IsStableUnderRetracts]
    (hQ : Q ≤ Q.positiveExtRightOrthogonal.{w}) :
    Q.op.hasFiniteResolution.unop = P ↔ Q = P ⊓ P.positiveExtRightOrthogonal.{w} := by
  constructor
  · intro h
    rw [← h, positiveExtRightOrthogonal_hasFiniteCoresolution,
      Q.hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq_self hQ]
  · intro h
    rw [h]
    exact hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq P hP hd

/-- Inclusion in a bounded resolving subcategory can be tested by reverse inclusion
of right orthogonals, using just its Ext-injectives on the left of the test. -/
theorem le_iff_positiveExtRightOrthogonal_inf_le
    (hP : P.IsContravariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasProjectiveDimensionLE X n)
    (Q : ObjectProperty (FGModuleCat.{v} A)) :
    Q ≤ P ↔ (P ⊓ P.positiveExtRightOrthogonal.{w}).positiveExtRightOrthogonal ≤
      Q.positiveExtRightOrthogonal := by
  conv_lhs => rw [← positiveExtLeftOrthogonal_positiveExtRightOrthogonal_inf_eq P hP hd]
  exact (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal Q (OrderDual.toDual _)).symm

end Resolving

section Coresolving

variable [EnoughProjectives (FGModuleCat.{v} A)] [P.IsARCoresolving]

/-- A finite module has a length-`n` resolution by the Ext-projectives of `P` exactly when
it belongs to `P` and has vanishing Ext into `P` in degree `n + 1`. -/
theorem hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_iff
    (hP : P.IsCovariantlyFinite) (n : ℕ) (M : FGModuleCat.{v} A) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n M ↔
      P M ∧ P.extLeftOrthogonal.{w} (n + 1) M := by
  refine P.hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_iff ?_ n M
  intro N _
  obtain ⟨X, Y, f, g, zero, hS, hX, hY⟩ :=
    exists_shortExact_isRightApproximation_positiveExtLeftOrthogonal P hP N
  exact ⟨X, Y, f, g, zero, hS, hX.prop, hY⟩

/-- A uniform injective dimension bound on `P` bounds the length of resolutions
by its Ext-projectives. -/
theorem hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_eq
    (hP : P.IsCovariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n = P := by
  ext M
  rw [hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_iff P hP]
  refine and_iff_left_of_imp fun _ ↦ extLeftOrthogonal_iff.2 ?_
  intro X hX e
  have := hd X hX
  exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl

/-- Under a uniform injective dimension bound, allowing arbitrary finite resolution
lengths by the Ext-projectives of `P` recovers exactly `P`. -/
theorem hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq
    (hP : P.IsCovariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolution = P := by
  refine le_antisymm ?_
    ((hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_eq P hP hd).ge.trans
      hasFiniteResolutionOfLength.le_hasFiniteResolution)
  intro M hM
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  exact (P.hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal h).1

/-- The Ext-projectives of a covariantly finite coresolving subcategory of bounded
injective dimension have the same positive left Ext orthogonal as the whole subcategory. -/
theorem positiveExtLeftOrthogonal_inf_positiveExtLeftOrthogonal_eq
    (hP : P.IsCovariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).positiveExtLeftOrthogonal =
      P.positiveExtLeftOrthogonal := by
  rw [← positiveExtLeftOrthogonal_hasFiniteResolution,
    hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq P hP hd]

/-- Recover a bounded coresolving subcategory as the positive double Ext orthogonal
of its Ext-projectives. -/
theorem positiveExtRightOrthogonal_positiveExtLeftOrthogonal_inf_eq
    (hP : P.IsCovariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).positiveExtLeftOrthogonal.positiveExtRightOrthogonal =
      P := by
  rw [positiveExtLeftOrthogonal_inf_positiveExtLeftOrthogonal_eq P hP hd,
    positiveExtRightOrthogonal_positiveExtLeftOrthogonal_eq P hP]

/-- The Ext-projectives are the unique summand-closed self-orthogonal class whose finite
resolutions give `P`. In particular any candidate for the additive closure of a cotilting
module can be tested against this intersection. -/
theorem hasFiniteResolution_eq_iff_eq_inf_positiveExtLeftOrthogonal
    (hP : P.IsCovariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n)
    (Q : ObjectProperty (FGModuleCat.{v} A)) [Q.IsStableUnderRetracts]
    (hQ : Q ≤ Q.positiveExtLeftOrthogonal.{w}) :
    Q.hasFiniteResolution = P ↔ Q = P ⊓ P.positiveExtLeftOrthogonal.{w} := by
  constructor
  · intro h
    rw [← h, positiveExtLeftOrthogonal_hasFiniteResolution,
      Q.hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq_self hQ]
  · intro h
    rw [h]
    exact hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq P hP hd

/-- Inclusion in a bounded coresolving subcategory can be tested by reverse inclusion
of left orthogonals, using just its Ext-projectives on the left of the test. -/
theorem le_iff_positiveExtLeftOrthogonal_inf_le
    (hP : P.IsCovariantlyFinite) {n : ℕ} (hd : ∀ X, P X → HasInjectiveDimensionLE X n)
    (Q : ObjectProperty (FGModuleCat.{v} A)) :
    Q ≤ P ↔ (P ⊓ P.positiveExtLeftOrthogonal.{w}).positiveExtLeftOrthogonal ≤
      Q.positiveExtLeftOrthogonal := by
  conv_lhs => rw [← positiveExtRightOrthogonal_positiveExtLeftOrthogonal_inf_eq P hP hd]
  exact gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal _ (OrderDual.toDual Q)

end Coresolving

end FGModuleCat
