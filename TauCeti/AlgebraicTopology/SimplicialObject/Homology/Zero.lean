/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.DoldKan.ModuleCat

/-!
# The homology in degree zero of a simplicial module

Every element of `G_0`, for a simplicial module `G`, is a cycle of the alternating face map complex
of `G`, so it has a homology class in degree zero. Every homology class is the class of an element
of `G_0`, and the class of `x` is zero exactly when `x` is the difference `δ₀ y - δ₁ y` of the two
faces of some `y` in `G_1`.

## Main declarations

* `CategoryTheory.SimplicialObject.homologyZeroClass`: the class of an element of `G_0`;
* `CategoryTheory.SimplicialObject.homologyZeroClass_surjective`,
  `CategoryTheory.SimplicialObject.homologyZeroClass_eq_zero_iff`: the homology in degree zero is
  the quotient of `G_0` by the differences of the faces of the elements of `G_1`;
* `CategoryTheory.SimplicialObject.homologyMap_homologyZeroClass`: naturality.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u

namespace CategoryTheory.SimplicialObject

variable {R : Type*} [Ring R] (G : SimplicialObject (ModuleCat.{u} R))

/-- The homology class in degree zero of the alternating face map complex of an element of
`G_0`. -/
def homologyZeroClass :
    G _⦋0⦌ →ₗ[R] ((alternatingFaceMapComplex (ModuleCat R)).obj G).homology 0 :=
  ((alternatingFaceMapComplex (ModuleCat R)).obj G).moduleCatHomologyClass (m := 0)
    ChainComplex.next_nat_zero LinearMap.id fun z ↦ by
      rw [HomologicalComplex.shape _ 0 0 (by simp)]
      simp

variable {G} in
/-- The class of an element `x` of `G_0` is the homology class of any cycle with underlying element
`x`. -/
theorem homologyZeroClass_eq_homologyπ {x : G _⦋0⦌}
    {c : ((alternatingFaceMapComplex (ModuleCat R)).obj G).cycles 0}
    (hc : ((alternatingFaceMapComplex (ModuleCat R)).obj G).iCycles 0 c = x) :
    G.homologyZeroClass x = ((alternatingFaceMapComplex (ModuleCat R)).obj G).homologyπ 0 c := by
  rw [homologyZeroClass, HomologicalComplex.moduleCatHomologyClass_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hc, LinearMap.id_apply]

/-- Every homology class in degree zero is the class of an element of `G_0`. -/
theorem homologyZeroClass_surjective : Function.Surjective G.homologyZeroClass :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x _ ↦ ⟨x, rfl⟩

/-- The class of an element of `G_0` vanishes exactly when the element is the difference of the two
faces of an element of `G_1`. -/
theorem homologyZeroClass_eq_zero_iff {x : G _⦋0⦌} :
    G.homologyZeroClass x = 0 ↔ ∃ y : G _⦋1⦌, G.δ 0 y - G.δ 1 y = x := by
  refine (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
    (ChainComplex.prev ℕ 0) x).trans (exists_congr fun y ↦ ?_)
  rw [LinearMap.id_apply, alternatingFaceMapComplex_d_apply]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- The class of an element of `G_0` is natural for morphisms of simplicial modules. -/
@[simp]
theorem homologyMap_homologyZeroClass {G G' : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ G')
    (x : G _⦋0⦌) :
    HomologicalComplex.homologyMap ((alternatingFaceMapComplex (ModuleCat R)).map f) 0
        (G.homologyZeroClass x) = G'.homologyZeroClass (f.app _ x) :=
  HomologicalComplex.homologyMap_moduleCatHomologyClass _ _ _ _ _ _ (f.app _).hom
    (fun _ ↦ by simp) x

end CategoryTheory.SimplicialObject
