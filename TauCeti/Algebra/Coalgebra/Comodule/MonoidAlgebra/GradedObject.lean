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
import TauCeti.Algebra.DirectSum.Internal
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
* `TauCeti.ComoduleCat.weightEquivalence`: this functor is an equivalence of categories.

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
        congrArg Subtype.val (congrArg (fun φ => (φ g).hom ⟨v, hv⟩) h)
    exact hom_ext R (MonoidAlgebra R G) fun m => LinearMap.congr_fun h' m

instance : (weightFunctor.{u, v, w} R G).Full where
  map_surjective {M N} φ := by
    classical
    let _ := (isInternal_weightSpace R G M).chooseDecomposition
    let f : M →ₗ[R] N := DirectSum.toModule R G N
      (fun g => (weightSpace R G N g).subtype ∘ₗ (φ g).hom) ∘ₗ
        (DirectSum.decomposeLinearEquiv (weightSpace R G M)).toLinearMap
    have hf (g : G) (v : weightSpace R G M g) :
        f v = Subtype.val (p := (· ∈ weightSpace R G N g)) ((φ g).hom v) := by
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
        decompose_coe]
      exact DirectSum.toModule_lof R g v
        (φ := fun g => (weightSpace R G N g).subtype ∘ₗ (φ g).hom)
    refine ⟨Hom.ofMapWeightSpace f fun g v hv => ?_, ?_⟩
    · rw [hf g ⟨v, hv⟩]
      exact Subtype.property (p := (· ∈ weightSpace R G N g)) _
    · funext g
      exact SemimoduleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
        (LinearMap.congr_fun (Hom.ofMapWeightSpace_toLinearMap f _)
          (Subtype.val (p := (· ∈ weightSpace R G M g)) v)).trans (hf g v)

instance : (weightFunctor.{u, v, max v w} R G).EssSurj where
  mem_essImage X := by
    classical
    have hA := DirectSum.isInternal_summand (R := R) (M := fun g => X g)
    let _ : Comodule R (MonoidAlgebra R G) (⨁ g, X g) := hA.monoidAlgebraComodule
    refine ⟨ComoduleCat.of R (MonoidAlgebra R G) (⨁ g, X g), ⟨GradedObject.isoMk _ _ fun g => ?_⟩⟩
    exact ((LinearEquiv.ofEq _ _
      ((hA.weightSpace_monoidAlgebraComodule g).trans (DirectSum.summand_def R _ g))).trans
        (LinearEquiv.ofInjective _
          (DirectSum.of_injective (β := fun g => X g) g)).symm).toModuleIsoₛ

variable (R G)

/-- **Comodules over `R[G]` are `G`-graded `R`-modules**: taking weight submodules is an equivalence
of categories. -/
noncomputable def weightEquivalence :
    ComoduleCat.{u, max u v, max v w} R (MonoidAlgebra R G) ≌
      GradedObject G (SemimoduleCat.{max v w} R) :=
  haveI : (weightFunctor.{u, v, max v w} R G).IsEquivalence := { }
  (weightFunctor R G).asEquivalence

@[simp]
theorem weightEquivalence_functor : (weightEquivalence.{u, v, w} R G).functor = weightFunctor R G :=
  (rfl)

end ComoduleCat

end TauCeti
