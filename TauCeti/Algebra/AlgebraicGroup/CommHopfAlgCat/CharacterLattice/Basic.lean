/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv

/-!
# Geometric character groups and their Galois action

For a commutative Hopf algebra `H` over a field `k`, its geometric characters are the group-like
elements of its coordinate algebra after extension to an algebraic closure:

```text
X*(H) = GroupLike k̄ (k̄ ⊗[k] H).
```

The generic scalar action from `TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut` specializes to the
absolute Galois group and acts by `σ • (a ⊗ h) = σ(a) ⊗ h`. Its actions on the scalar
extension, the group-like elements, and their additive form are available through the instances
`ScalarAut.instMulSemiringAction`, `ScalarAut.instGroupLikeDistribMulAction`, and
`Additive.distribMulAction`; this module supplies the instance bridges needed for
the opaque `Field.absoluteGaloisGroup` definition.
It also describes the actions of absolute Galois automorphisms, viewed as `k`-algebra
automorphisms of `AlgebraicClosure k` through `Field.absoluteGaloisGroup.toAlgEquiv`, on scalars
and pure tensors.

## Main declarations

* `TauCeti.CommHopfAlgCat.geometricCharacterGroup`: the geometric character group.
* `TauCeti.CommHopfAlgCat.additiveCharacterGroup`: its additive form.
* `TauCeti.CommHopfAlgCat.instMulSemiringActionAlgebraicClosure`: an instance bridge for the
  absolute-Galois action on the algebraic closure.
* `TauCeti.CommHopfAlgCat.instGaloisScalarMulSemiringAction`: an instance bridge for the
  absolute-Galois action on the scalar extension.
* `TauCeti.CommHopfAlgCat.instGeometricCharacterGroupGaloisAction`: an instance bridge for the
  induced action on geometric characters.
* `TauCeti.CommHopfAlgCat.instAdditiveCharacterGroupGaloisAction`: an instance bridge for the
  transported additive action.
* `TauCeti.CommHopfAlgCat.smul_groupLikeBaseChange`: characters defined over `k` are fixed by the
  absolute Galois group.
* `Field.absoluteGaloisGroup.smul_def`: the action on the algebraic closure is evaluation.
* `Field.absoluteGaloisGroup.smul_tmul`: the action on a pure tensor acts on its scalar factor.
* `Field.absoluteGaloisGroup.smul_groupLike_def`: the action on group-like elements is that of the
  underlying algebra automorphism.
* `AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike`: the action on group-like
  elements of an algebra automorphism viewed as an absolute Galois automorphism.
* `TauCeti.CommHopfAlgCat.forall_absoluteGaloisGroup_smul_eq_iff`: a geometric character is fixed
  by the absolute Galois group exactly when it is fixed by every `k`-automorphism of the algebraic
  closure.
* `TauCeti.CommHopfAlgCat.toMulAut_absoluteGaloisGroup`: an absolute Galois automorphism acts on
  geometric characters as the underlying automorphism of the algebraic closure.

## References

For the torus character-module viewpoint motivating this construction, see J. S. Milne,
*Algebraic Groups* (2017), §§12.14--12.17. The scalar-action lemmas themselves are generic
bialgebra facts.
-/

public section

open TensorProduct

namespace TauCeti

universe u v

namespace CommHopfAlgCat

variable {k : Type u} [Field k]

variable (H : _root_.CommHopfAlgCat.{u} k)

/-- The geometric character group of a commutative Hopf algebra: the group-like elements of
its coordinate algebra after extension to an algebraic closure. For a represented affine group,
these are exactly its morphisms over `k̄` to the multiplicative group. -/
abbrev geometricCharacterGroup :=
  GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H)

/-- Bridge the tautological action across the opaque `Field.absoluteGaloisGroup` definition. -/
noncomputable abbrev instMulSemiringActionAlgebraicClosure :
    MulSemiringAction (Field.absoluteGaloisGroup k) (AlgebraicClosure k) := by
  unfold Field.absoluteGaloisGroup
  exact AlgEquiv.applyMulSemiringAction

attribute [instance] instMulSemiringActionAlgebraicClosure

/-- Bridge the generic scalar action across the opaque `Field.absoluteGaloisGroup` definition. -/
noncomputable abbrev instGaloisScalarMulSemiringAction {A : Type v} [Semiring A] [Algebra k A] :
    MulSemiringAction (Field.absoluteGaloisGroup k) (AlgebraicClosure k ⊗[k] A) := by
  unfold Field.absoluteGaloisGroup
  exact ScalarAut.instMulSemiringAction

attribute [instance] instGaloisScalarMulSemiringAction

/-- Bridge the generic group-like action across the opaque absolute-Galois-group definition. -/
noncomputable abbrev instGeometricCharacterGroupGaloisAction {A : Type v}
    [Semiring A] [Bialgebra k A] :
    MulDistribMulAction (Field.absoluteGaloisGroup k)
      (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) := by
  unfold Field.absoluteGaloisGroup
  exact ScalarAut.instGroupLikeDistribMulAction

attribute [instance] instGeometricCharacterGroupGaloisAction

/-- The additive form of the geometric character group of a commutative Hopf algebra. For a
torus its underlying additive group is free of finite rank. -/
abbrev additiveCharacterGroup := Additive (geometricCharacterGroup H)

/-- Bridge the generic additive action across the opaque absolute-Galois-group definition. -/
noncomputable abbrev instAdditiveCharacterGroupGaloisAction {A : Type v}
    [Semiring A] [Bialgebra k A] :
    DistribMulAction (Field.absoluteGaloisGroup k)
      (Additive (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))) := by
  unfold Field.absoluteGaloisGroup
  -- The monoid argument is pinned by the stated type, so the multiplicative action it transports
  -- has to be supplied rather than searched for.
  exact @Additive.distribMulAction _ _ _ _ ScalarAut.instGroupLikeDistribMulAction

attribute [instance] instAdditiveCharacterGroupGaloisAction

/-- The underlying value of the absolute-Galois action on a scalar-extended group-like element. -/
@[simp]
theorem val_smul {A : Type v} [Semiring A] [Bialgebra k A]
    (sigma : Field.absoluteGaloisGroup k)
    (x : _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    (sigma • x).val =
      (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from sigma) • x.val :=
  by
    -- Mathlib exposes `absoluteGaloisGroup` as an opaque `def`, with no conversion lemma to the
    -- underlying algebra equivalence, so this boundary must unfold the wrapper.
    unfold Field.absoluteGaloisGroup at sigma ⊢
    exact ScalarAut.val_smul sigma x

/-- Passing from additive to multiplicative group-like elements commutes with the
absolute-Galois action. -/
@[simp]
theorem toMul_smul {A : Type v} [Semiring A] [Bialgebra k A]
    (sigma : Field.absoluteGaloisGroup k)
    (x : Additive (_root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))) :
    (sigma • x).toMul = sigma • x.toMul :=
  by
    unfold Field.absoluteGaloisGroup at sigma ⊢
    exact @Additive.toMul_smul _ _ _ _ ScalarAut.instGroupLikeDistribMulAction sigma x

/-- A character defined over the ground field is fixed by the absolute Galois group. -/
@[simp]
theorem smul_groupLikeBaseChange {A : Type v} [Semiring A] [Bialgebra k A]
    (σ : Field.absoluteGaloisGroup k) (g : _root_.GroupLike k A) :
    σ • (groupLikeBaseChange g :
      _root_.GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) =
      groupLikeBaseChange g := by
  apply _root_.GroupLike.val_injective
  rw [val_smul, val_groupLikeBaseChange, ScalarAut.smul_tmul, map_one]

end CommHopfAlgCat

end TauCeti

namespace Field.absoluteGaloisGroup

open scoped TensorProduct

variable {k : Type u} [Field k]

/-- The absolute-Galois action on the algebraic closure is evaluation of its automorphisms. -/
theorem smul_def (σ : Field.absoluteGaloisGroup k) (a : AlgebraicClosure k) :
    σ • a = toAlgEquiv σ a := rfl

/-- The absolute-Galois action on a pure tensor acts on its scalar factor. -/
@[simp]
theorem smul_tmul {A : Type*} [Semiring A] [Algebra k A]
    (σ : Field.absoluteGaloisGroup k) (a : AlgebraicClosure k) (x : A) :
    σ • (a ⊗ₜ[k] x) = (σ • a) ⊗ₜ[k] x :=
  TauCeti.ScalarAut.smul_tmul (toAlgEquiv σ) a x

/-- An absolute Galois automorphism acts on characters over the algebraic closure as its underlying
algebra automorphism. -/
theorem smul_groupLike_def {A : Type*} [Semiring A] [Bialgebra k A]
    (σ : Field.absoluteGaloisGroup k)
    (x : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    σ • x = toAlgEquiv σ • x := (rfl)

end Field.absoluteGaloisGroup

namespace AlgEquiv

open scoped TensorProduct

variable {k : Type u} [Field k]

/-- An algebra automorphism of the algebraic closure, viewed as an absolute Galois
automorphism, acts on scalar-extended group-like elements by its scalar action. -/
@[simp]
theorem absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike {A : Type*} [Semiring A]
    [Bialgebra k A] (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (x : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    Field.absoluteGaloisGroup.toAlgEquiv.symm σ • x = σ • x := rfl

end AlgEquiv

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k]

/-- Being fixed by the absolute Galois group is being fixed by every automorphism of the
algebraic closure, `Field.absoluteGaloisGroup k` being these automorphisms. -/
theorem forall_absoluteGaloisGroup_smul_eq_iff {A : Type*} [Semiring A] [Bialgebra k A]
    (χ : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    (∀ σ : Field.absoluteGaloisGroup k, σ • χ = χ) ↔
      ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, σ • χ = χ := by
  refine ⟨fun h σ ↦ ?_, fun h τ ↦ ?_⟩
  · rw [← AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, h]
  · rw [← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply τ,
      AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, h]

/-- On characters over the algebraic closure, an absolute Galois automorphism acts as the underlying
automorphism of the algebraic closure. -/
theorem toMulAut_absoluteGaloisGroup {A : Type*} [Semiring A] [Bialgebra k A]
    (σ : Field.absoluteGaloisGroup k) :
    MulDistribMulAction.toMulAut (Field.absoluteGaloisGroup k)
        (GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) σ =
      MulDistribMulAction.toMulAut (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) _
        (Field.absoluteGaloisGroup.toAlgEquiv σ) := by
  ext1 χ
  rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulAut_apply,
    MulDistribMulAction.toMulEquiv_apply, MulDistribMulAction.toMulEquiv_apply,
    Field.absoluteGaloisGroup.smul_groupLike_def]

end TauCeti.CommHopfAlgCat
