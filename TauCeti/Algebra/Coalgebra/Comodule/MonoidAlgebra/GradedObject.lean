/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import Mathlib.CategoryTheory.GradedObject
public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal
public import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Comodules over a monoid algebra are graded modules

Let `R` be a commutative semiring and `G` a type. A right comodule over the coalgebra `R[G]` is the
internal direct sum of its weight submodules. A linear map between two such comodules is
a morphism of comodules exactly when it preserves the weight submodules
(`TauCeti.Comodule.Hom.ofMapWeightSpace`, `TauCeti.Comodule.Hom.map_mem_weightSpace`). This file
deduces that taking weight submodules is an equivalence from the category of comodules over `R[G]`
to the category of `G`-graded `R`-modules.

On objects this is `TauCeti.Comodule.addMonoidAlgebraEquiv` (in additive notation), the bijection
between the comodule structures on a fixed module and its internal decompositions. New here are the
morphisms and the equivalence of categories.

For a commutative group `G`, a comodule over `R[G]` is a representation of the diagonalizable group
scheme with character group `G`; for `G` infinite cyclic, this is the multiplicative group.

## Main definitions and results

* `TauCeti.ComoduleCat.weightFunctor`: the functor sending a comodule over `R[G]` to the family of
  its weight submodules.
* `TauCeti.ComoduleCat.ofGradedObject`: the comodule `⨁ g, X g` with weight submodules `X g`
  (`TauCeti.ComoduleCat.weightFunctorOfGradedObjectIso`).
* `TauCeti.ComoduleCat.weightEquivalence`: the weight functor is an equivalence of categories.
* `TauCeti.ComoduleCat.weightEquivalenceInverseObjIso`: its inverse sends `X` to `⨁ g, X g`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

open CategoryTheory DirectSum

universe u v w

namespace TauCeti

namespace ComoduleCat

open Comodule

variable (R : Type u) (G : Type v) [CommSemiring R]

/-- The functor sending a comodule over `R[G]` to the family of its weight submodules. -/
@[expose, implicit_reducible]
noncomputable def weightFunctor :
    ComoduleCat.{u, max u v, w} R (MonoidAlgebra R G) ⥤ GradedObject G (SemimoduleCat.{w} R) where
  obj M g := SemimoduleCat.of R (weightSpace R G M g)
  map f g := SemimoduleCat.ofHom (f.toLinearMap.restrict fun _ hv => f.map_mem_weightSpace hv)

variable {R G}

@[simp]
theorem coe_weightFunctor_map_apply {M N : ComoduleCat.{u, max u v, w} R (MonoidAlgebra R G)}
    (f : M ⟶ N) (g : G) (v : weightSpace R G M g) :
    Subtype.val (p := (· ∈ weightSpace R G N g)) (((weightFunctor R G).map f g).hom v) = f v :=
  (rfl)

instance : (weightFunctor.{u, v, w} R G).Faithful where
  map_injective {M N f f'} h := by
    have h' : f.toLinearMap = f'.toLinearMap :=
      Submodule.hom_ext_of_iSup_eq_top (iSup_weightSpace_eq_top R G M) fun g v hv =>
        (coe_weightFunctor_map_apply f g ⟨v, hv⟩).symm.trans <|
          (congrArg (fun φ => Subtype.val (p := (· ∈ weightSpace R G N g)) ((φ g).hom ⟨v, hv⟩))
            h).trans (coe_weightFunctor_map_apply f' g ⟨v, hv⟩)
    exact hom_ext R (MonoidAlgebra R G) fun m => LinearMap.congr_fun h' m

instance : (weightFunctor.{u, v, w} R G).Full where
  map_surjective {M N} φ := by
    classical
    let _ := (isInternal_weightSpace R G M).chooseDecomposition
    let f : M →ₗ[R] N := _root_.DirectSum.homogeneousExtend (weightSpace R G M) fun g =>
      (weightSpace R G N g).subtype ∘ₗ (φ g).hom
    have hf (g : G) (v : weightSpace R G M g) :
        f v = Subtype.val (p := (· ∈ weightSpace R G N g)) ((φ g).hom v) :=
      _root_.DirectSum.homogeneousExtend_coe (weightSpace R G M) _ v
    refine ⟨Hom.ofMapWeightSpace f fun g v hv => ?_, ?_⟩
    · rw [hf g ⟨v, hv⟩]
      exact Subtype.property (p := (· ∈ weightSpace R G N g)) _
    · funext g
      exact SemimoduleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
        (coe_weightFunctor_map_apply _ g v).trans <|
          (LinearMap.congr_fun (Hom.ofMapWeightSpace_toLinearMap f _)
            (Subtype.val (p := (· ∈ weightSpace R G M g)) v)).trans (hf g v)

open scoped Classical in
/-- The direct sum `⨁ g, X g` of a family of modules, as a comodule over `R[G]` with `X g` in
weight `g`. -/
@[expose]
noncomputable def ofGradedObject (X : GradedObject G (SemimoduleCat.{max v w} R)) :
    ComoduleCat.{u, max u v, max v w} R (MonoidAlgebra R G) :=
  letI : Comodule R (MonoidAlgebra R G) (⨁ g, X g) :=
    (DirectSum.isInternal_summand (R := R) (M := fun g => X g)).monoidAlgebraComodule
  ComoduleCat.of R (MonoidAlgebra R G) (⨁ g, X g)

open scoped Classical in
/-- The weight submodules of `⨁ g, X g` are the summands `X g`. -/
noncomputable def weightFunctorOfGradedObjectIso (X : GradedObject G (SemimoduleCat.{max v w} R)) :
    (weightFunctor.{u, v, max v w} R G).obj (ofGradedObject.{u, v, w} X) ≅ X :=
  GradedObject.isoMk _ _ fun g =>
    have hA := DirectSum.isInternal_summand (R := R) (M := fun g => X g)
    ((LinearEquiv.ofEq _ _
      ((hA.weightSpace_monoidAlgebraComodule g).trans (DirectSum.summand_def R _ g))).trans
        (LinearEquiv.ofInjective _
          (DirectSum.of_injective (β := fun g => X g) g)).symm).toModuleIsoₛ

open scoped Classical in
/-- The isomorphism of `X g` with the weight submodule of `⨁ g, X g` is the inclusion of the
summand. -/
@[simp]
theorem coe_weightFunctorOfGradedObjectIso_inv_apply
    (X : GradedObject G (SemimoduleCat.{max v w} R)) (g : G) (x : X g) :
    Subtype.val (p := (· ∈ weightSpace R G (ofGradedObject.{u, v, w} X) g))
      (((weightFunctorOfGradedObjectIso.{u, v, w} X).inv g).hom x) =
        DirectSum.lof R G (fun g => X g) g x :=
  (rfl)

instance : (weightFunctor.{u, v, max v w} R G).EssSurj where
  mem_essImage X := ⟨ofGradedObject X, ⟨weightFunctorOfGradedObjectIso X⟩⟩

/-- Taking weight submodules is an equivalence of categories. -/
instance : (weightFunctor.{u, v, max v w} R G).IsEquivalence where

variable (R G)

/-- **Comodules over `R[G]` are `G`-graded `R`-modules**: taking weight submodules is an equivalence
of categories. -/
@[expose]
noncomputable def weightEquivalence :
    ComoduleCat.{u, max u v, max v w} R (MonoidAlgebra R G) ≌
      GradedObject G (SemimoduleCat.{max v w} R) :=
  (weightFunctor R G).asEquivalence

@[simp]
theorem weightEquivalence_functor : (weightEquivalence.{u, v, w} R G).functor = weightFunctor R G :=
  (rfl)

variable {R G}

/-- The inverse of `weightEquivalence` sends a family `X` to the comodule `⨁ g, X g`. -/
noncomputable def weightEquivalenceInverseObjIso
    (X : GradedObject G (SemimoduleCat.{max v w} R)) :
    (weightEquivalence.{u, v, w} R G).inverse.obj X ≅ ofGradedObject.{u, v, w} X :=
  (weightFunctor.{u, v, max v w} R G).preimageIso
    ((weightEquivalence.{u, v, w} R G).counitIso.app X ≪≫ (weightFunctorOfGradedObjectIso X).symm)

/-- On weight submodules, `weightEquivalenceInverseObjIso` is the counit of the equivalence followed
by the inclusions of the summands. -/
@[simp]
theorem weightFunctor_map_weightEquivalenceInverseObjIso_hom
    (X : GradedObject G (SemimoduleCat.{max v w} R)) :
    (weightFunctor.{u, v, max v w} R G).map (weightEquivalenceInverseObjIso.{u, v, w} X).hom =
      (weightEquivalence.{u, v, w} R G).counitIso.hom.app X ≫
        (weightFunctorOfGradedObjectIso.{u, v, w} X).inv :=
  (weightFunctor.{u, v, max v w} R G).map_preimage _

end ComoduleCat

end TauCeti
