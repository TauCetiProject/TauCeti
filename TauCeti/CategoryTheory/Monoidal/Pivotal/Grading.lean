/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grading.Classification
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Torsor

/-!
# Classifying pivotal structures by universal grading characters

Fix a pivotal structure `P` on a finite semisimple rigid linear monoidal category over a field `k`,
with bilinear tensor product, in which every endomorphism of a simple object is a scalar. The tensor
unit need not be simple. Every other pivotal structure is uniquely the twist of `P` by a character
of the universal grading group. The equivalence `PivotalCategory.characterEquiv` sends `Q` to the
character of the monoidal automorphism `Q /ₛ P`; its inverse twists `P` by a character.

Concretely, twisting a pivotal structure by a character `χ` multiplies its component at each
simple object `X` by `χ (degree [X])`
(`PivotalCategory.characterMonoidalAut_smul_pivotalIso_hom_app_of_simple`), and the
character of `Q` is computed from its components by `PivotalCategory.characterEquiv_degree_smul`.

Equivalently, the pivotal structures are parametrized by the functors from the universal grading
groupoid to `kˣ`, as a category with one object (`PivotalCategory.gradingFunctorEquiv`). The value
of the functor of `Q` on the degree of a simple object `X` is the scalar by which the component of
`Q` at `X` differs from that of `P` (`PivotalCategory.gradingFunctorEquiv_map_toHom_smul`).

The base pivotal structure is explicit: this does not assert that every fusion category has
a pivotal structure. No finiteness assumption on the set of simple classes or characteristic
assumption on the field is needed.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*,
  Selecta Math. **16** (2010), §2.3
* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  [arXiv:1808.00323](https://arxiv.org/abs/1808.00323), Remark 2.5 and Lemma 3.19 with the paragraph
  after it (p. 14), for the parametrization by functors from the universal grading groupoid
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.7, 4.14
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti.PivotalCategory

section Twist

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
  [IsFiniteSemisimpleCategory C] [RigidCategory C]

/-- Twisting a pivotal structure by a character `χ` of the universal grading group multiplies
its component at a simple object `X` by `χ (degree [X])`. -/
theorem characterMonoidalAut_smul_pivotalIso_hom_app_of_simple
    (χ : universalGradingGroup C →* Rˣ) (P : PivotalCategory C) (X : C) [Simple X] :
    (characterMonoidalAut R χ • P).pivotalIso.hom.app X =
      (χ (universalGradingGroup.degree (SimpleClasses.classOf X)) : R) •
        P.pivotalIso.hom.app X := by
  rw [smul_pivotalIso, Iso.trans_hom, NatTrans.comp_app, characterMonoidalAut_app_of_simple,
    Linear.smul_comp]
  -- The identity sits on `(LaxMonoidalFunctor.of (𝟭 C)).obj X`, which is `X` only up to
  -- unfolding, so `Category.id_comp` is applied up to definitional equality.
  exact congrArg _ (Category.id_comp _)

end Twist

section Classification

variable {k : Type*} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C]
  (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap k (End X)))

/-- Relative to a chosen pivotal structure `P`, pivotal structures are parametrized by the
characters of the universal grading group. -/
def characterEquiv (P : PivotalCategory C) :
    PivotalCategory C ≃ (universalGradingGroup C →* kˣ) :=
  equivOfMulEquiv (monoidalAutCharacterEquiv hS) P

/-- The character of `Q` relative to `P` is that of the automorphism `Q /ₛ P`. -/
@[simp]
theorem characterEquiv_apply (P Q : PivotalCategory C) :
    characterEquiv hS P Q =
      monoidalAutCharacter hS (Q /ₛ P) := by
  simp [characterEquiv]

/-- A character parametrizes the pivotal structure obtained by twisting the base structure. -/
@[simp]
theorem characterEquiv_symm_apply (P : PivotalCategory C)
    (χ : universalGradingGroup C →* kˣ) :
    (characterEquiv hS P).symm χ = characterMonoidalAut k χ • P := by
  simp [characterEquiv]

/-- The component of `Q` at a simple object `X` is the component of `P` multiplied by the value of
the character of `Q` relative to `P` at the degree of `X`. -/
theorem characterEquiv_degree_smul (P Q : PivotalCategory C) (X : C) [Simple X] :
    (characterEquiv hS P Q (universalGradingGroup.degree (SimpleClasses.classOf X)) : k) •
        P.pivotalIso.hom.app X = Q.pivotalIso.hom.app X := by
  have h : characterMonoidalAut k (characterEquiv hS P Q) • P = Q := by
    rw [← characterEquiv_symm_apply hS, Equiv.symm_apply_apply]
  rw [← characterMonoidalAut_smul_pivotalIso_hom_app_of_simple, h]

include hS in
/-- Any two pivotal structures differ by exactly one universal grading character. -/
theorem existsUnique_character_smul_eq (P Q : PivotalCategory C) :
    ∃! χ : universalGradingGroup C →* kˣ, characterMonoidalAut k χ • P = Q := by
  simpa using existsUnique_smul_eq (monoidalAutCharacterEquiv hS) P Q

/-- Relative to a chosen pivotal structure `P`, pivotal structures are parametrized by the functors
from the universal grading groupoid to `kˣ`, as a category with one object. -/
def gradingFunctorEquiv (P : PivotalCategory C) :
    PivotalCategory C ≃ (UniversalGradingGroupoid C ⥤ SingleObj kˣ) :=
  equivOfMulEquiv (monoidalAutFunctorEquiv hS) P

/-- The functor of `Q` relative to `P` is that of the automorphism `Q /ₛ P`. -/
@[simp]
theorem gradingFunctorEquiv_apply (P Q : PivotalCategory C) :
    gradingFunctorEquiv hS P Q = monoidalAutFunctorEquiv hS (Q /ₛ P) := by
  simp [gradingFunctorEquiv]

/-- A functor parametrizes the pivotal structure obtained by twisting the base structure with the
automorphism which it defines. -/
@[simp]
theorem gradingFunctorEquiv_symm_apply (P : PivotalCategory C)
    (F : UniversalGradingGroupoid C ⥤ SingleObj kˣ) :
    (gradingFunctorEquiv hS P).symm F = (monoidalAutFunctorEquiv hS).symm F • P := by
  simp [gradingFunctorEquiv]

/-- The component of `Q` at a simple object `X` is the component of `P` multiplied by the value of
the functor of `Q` relative to `P` on the generator of the class of `X`. -/
theorem gradingFunctorEquiv_map_toHom_smul (P Q : PivotalCategory C) (X : C) [Simple X] :
    (Units.val (α := k) ((gradingFunctorEquiv hS P Q).map
      ((UniversalGradingGroupoid.of C).map ((SimpleClasses.classOf X).toHom
        (IsFiniteSemisimpleCategory.isSemisimpleObject (𝟙_ C)))))) •
        P.pivotalIso.hom.app X = Q.pivotalIso.hom.app X := by
  rw [gradingFunctorEquiv_apply, monoidalAutFunctorEquiv_map,
    UniversalGradingGroupoid.toGroup_of_map, SimpleClasses.toHom_coe, ← characterEquiv_apply,
    characterEquiv_degree_smul]

end Classification

end TauCeti.PivotalCategory
