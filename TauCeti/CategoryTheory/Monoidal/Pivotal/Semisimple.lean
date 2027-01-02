/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Simple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Functional
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfRigid
import TauCeti.CategoryTheory.Semisimple.GrothendieckRing

/-!
# Pivotal structures on finite semisimple categories

In a finite semisimple rigid category every object is a finite biproduct of simple objects, so
pivotal structures and their traces are controlled by what happens on simple objects.

* A pivotal structure is a natural isomorphism out of the identity functor, so two pivotal
  structures whose components agree at every simple object are equal.
* Over an algebraically closed field `k`, two pivotal structures `P` and `Q` differ at a simple
  object `X` by an automorphism of `X`, which is a scalar `c`, and the left dimension of `X` for
  `P` is `c` times its left dimension for `Q`. So two pivotal structures with the same nonzero
  left dimensions at every simple object are equal.
* Every endomorphism of a biproduct of simple objects has trace equal to the sum of the scalars of
  its diagonal components times the dimensions of the summands. So a pivotal structure is spherical
  exactly when the left and right dimensions of every simple object agree. This is the case of the
  identity map in `TauCeti.isSphericalFunctional_iff_map_leftDim_eq`.
* The left trace of a natural endomorphism of the identity functor, for example of a power of a
  twist, on an object `X` is the sum of its left traces on the simple objects, weighted by their
  multiplicities in `X`.

## Main results

* `TauCeti.PivotalCategory.ext_of_simple`: pivotal structures agreeing on simple objects are
  equal.
* `TauCeti.PivotalCategory.ext_of_leftDim`: pivotal structures with the same nonzero left
  dimensions on simple objects are equal.
* `TauCeti.sphericalCategory_iff_leftDim_eq_rightDim`: a pivotal structure is spherical if and
  only if its left and right dimensions agree on simple objects.
* `CategoryTheory.NatTrans.leftTrace_app_eq_sum_simpleMultiplicities`: the left trace of a
  natural endomorphism of the identity functor in terms of its left traces on simple objects.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.7, 7.21
* P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. **162** (2005), §2
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C]

namespace PivotalCategory

/-- In a finite semisimple rigid category, two pivotal structures whose pivotal isomorphisms agree
at every simple object are equal. -/
theorem ext_of_simple {P Q : PivotalCategory C}
    (h : ∀ (X : C) [Simple X],
      (@pivotalIsoApp C _ _ _ P X).hom = (@pivotalIsoApp C _ _ _ Q X).hom) :
    P = Q := by
  ext : 1
  refine Iso.ext (natTrans_ext_of_simple fun X _ ↦ ?_)
  rw [@pivotalIso_hom_app C _ _ _ P, @pivotalIso_hom_app C _ _ _ Q, h]

variable (k : Type w) [Field k] [IsAlgClosed k] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] [∀ (X : C) [Simple X], FiniteDimensional k (X ⟶ X)]

include k in
/-- Over an algebraically closed field, two pivotal structures `P` and `Q` on a finite semisimple
rigid category are equal if every simple object has the same left dimension for `P` as for `Q`,
and that dimension is nonzero. -/
theorem ext_of_leftDim {P Q : PivotalCategory C}
    (h : ∀ (X : C) [Simple X], @leftDim C _ _ _ P X = @leftDim C _ _ _ Q X)
    (h₀ : ∀ (X : C) [Simple X], @leftDim C _ _ _ Q X ≠ 0) :
    P = Q := by
  refine ext_of_simple fun X _ ↦ ?_
  let _ := Q
  -- The left dimension of `X` for `P` is the scalar `c` of the automorphism `ψ_X ≫ φ_X⁻¹` of `X`
  -- times the left dimension for `Q`, where `φ` and `ψ` are the pivotal isomorphisms of `P` and
  -- `Q`. The hypotheses force `c = 1`.
  have hc : endAlgEquivOfSimple k X
      (End.of ((pivotalIsoApp X).hom ≫ (@pivotalIsoApp C _ _ _ P X).inv)) = 1 := by
    refine smul_left_injective k (h₀ X) ?_
    dsimp only
    rw [one_smul, ← leftTrace_eq_smul_leftDim, ← leftDim_eq_leftTrace, h]
  rw [endAlgEquivOfSimple_apply_eq_iff, one_smul] at hc
  exact ((Iso.comp_inv_eq_id _).1 hc).symm

end PivotalCategory

section Spherical

variable (k : Type w) [Field k] [IsAlgClosed k] [PivotalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [∀ (X : C) [Simple X], FiniteDimensional k (X ⟶ X)]

include k in
/-- Over an algebraically closed field, a pivotal structure on a finite semisimple rigid category
is spherical if and only if the left and right dimensions of every simple object agree. -/
theorem sphericalCategory_iff_leftDim_eq_rightDim :
    SphericalCategory C ↔ ∀ (X : C) [Simple X], leftDim X = rightDim X := by
  rw [← isSphericalFunctional_iff_sphericalCategory (ψ := (LinearMap.id : End (𝟙_ C) →ₗ[k] _))
      Function.injective_id,
    isSphericalFunctional_iff_map_leftDim_eq IsFiniteSemisimpleCategory.isSemisimpleObject
      fun X _ ↦ (bijective_algebraMap_end_of_simple k X).surjective]
  simp

end Spherical

section NaturalEndomorphism

variable [PivotalCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The left trace of a natural endomorphism `z` of the identity functor of a finite semisimple
pivotal category on an object `X` is the sum of the left traces of `z` on the simple objects,
weighted by their multiplicities in `X`. -/
theorem _root_.CategoryTheory.NatTrans.leftTrace_app_eq_sum_simpleMultiplicities (z : 𝟭 C ⟶ 𝟭 C)
    (X : C) :
    leftTrace (X := X) (z.app X) =
      (simpleMultiplicities X).sum fun S n ↦ n • leftTrace (X := S.repr) (z.app S.repr) := by
  have : MonoidalPreadditive C := monoidalPreadditive_of_rightRigid C
  have : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  -- Here and in `a`, the components of `z` at `Y` are endomorphisms of `(𝟭 C).obj Y`, which is `Y`
  -- by definition.
  have hcomp {Y Z : C} (a : Y ⟶ Z) (b : Z ⟶ Y) : a ≫ z.app Z ≫ b = z.app Y ≫ a ≫ b := by
    simpa only [Functor.id_map] using z.naturality_assoc a b
  have hretract {Y Z : C} (a : Y ⟶ Z) (b : Z ⟶ Y) (h : a ≫ b = 𝟙 Y) :
      leftTrace (X := Y) (a ≫ z.app Z ≫ b) = leftTrace (X := Y) (z.app Y) := by
    rw [hcomp, h]
    -- `(𝟭 C).obj Y` is `Y` by definition, which `rw` does not see.
    exact congrArg leftTrace (Category.comp_id _)
  let a : SplitK0.AdditiveInvariant C (𝟙_ C ⟶ 𝟙_ C) :=
    { obj := fun Y ↦ leftTrace (X := Y) (z.app Y)
      map_iso := fun Y Z e ↦
        (leftTrace_conj e _).symm.trans (hretract e.inv e.hom e.inv_hom_id)
      map_biprod := fun Y Z ↦ by
        rw [leftTrace_biprod]
        exact congrArg₂ (· + ·) (hretract _ _ biprod.inl_fst) (hretract _ _ biprod.inr_snd) }
  -- By definition `a.obj Y` is `leftTrace (z.app Y)`.
  have h := congrArg (SplitK0.lift a) (SplitK0.of_eq_sum X)
  simpa only [map_finsuppSum, map_nsmul, SplitK0.lift_of] using h

end NaturalEndomorphism

end TauCeti
