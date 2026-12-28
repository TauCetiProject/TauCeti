/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.CubicalModule.Normalized

/-!
# The homology in degree zero of a cubical module

Every `0`-cube of a cubical module `A` is a normalized cycle, so it has a class in the homology in
degree zero of the normalized complex of `A`. Every homology class is the class of a `0`-cube, and
the class of `x` is zero exactly when `x` is the difference `∂⁰ y - ∂^∞ y` of the two faces of a
`1`-cube `y`. The cube `y` need not be normalized: its normalization has the same face difference.

## Main declarations

* `TauCeti.CubicalModule.homologyZeroClass`: the class of a `0`-cube;
* `TauCeti.CubicalModule.homologyZeroClass_surjective`,
  `TauCeti.CubicalModule.homologyZeroClass_eq_zero_iff`: the homology in degree zero is the quotient
  of the `0`-cubes by the face differences of the `1`-cubes;
* `TauCeti.CubicalModule.homologyMap_homologyZeroClass`: naturality.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti.CubicalModule

variable {R : Type u} [Ring R] (A : CubicalModule.{v} R)

/-- The class of a `0`-cube in the homology in degree zero of the normalized complex. -/
def homologyZeroClass : A.X 0 →ₗ[R] A.normalizedComplex.homology 0 :=
  A.normalizedComplex.moduleCatHomologyClass (m := 0) ChainComplex.next_nat_zero
    (LinearEquiv.ofTop _ A.normalized_zero).symm.toLinearMap (by simp)

/-- The class of a `0`-cube `x` is the homology class of the cycle `x` of the normalized complex. -/
theorem homologyZeroClass_apply (x : A.X 0) :
    A.homologyZeroClass x = A.normalizedComplex.homologyπ 0
      (A.normalizedComplex.moduleCatCyclesMk (n := 0)
        ((LinearEquiv.ofTop _ A.normalized_zero).symm x) 0 ChainComplex.next_nat_zero
        (by rw [A.normalizedComplex.shape 0 0 (by simp)]; exact LinearMap.zero_apply _)) :=
  A.normalizedComplex.moduleCatHomologyClass_apply _ _ _ x

/-- Every homology class in degree zero is the class of a `0`-cube. -/
theorem homologyZeroClass_surjective : Function.Surjective A.homologyZeroClass :=
  A.normalizedComplex.moduleCatHomologyClass_surjective _ _ _ fun x _ ↦
    -- `A.normalizedComplex.X 0` is by definition the module of normalized `0`-cubes
    ⟨x.val, (LinearEquiv.ofTop _ A.normalized_zero).symm_apply_apply x⟩

/-- The class of a `0`-cube vanishes exactly when the cube is the difference of the two faces of a
`1`-cube, which need not be normalized. -/
theorem homologyZeroClass_eq_zero_iff {x : A.X 0} :
    A.homologyZeroClass x = 0 ↔ ∃ y : A.X 1, A.faceDiff 0 y = x := by
  refine (A.normalizedComplex.moduleCatHomologyClass_eq_zero_iff _ _ _
    (ChainComplex.prev ℕ 0) x).trans ?_
  constructor
  -- the terms of `A.normalizedComplex` are by definition the modules of normalized cubes
  · rintro ⟨(y : A.normalized 1), hy⟩
    refine ⟨y.val, ?_⟩
    rw [← boundary_zero, ← coe_normalizedBoundary_apply]
    exact congrArg Subtype.val ((A.normalizedComplex_d_apply 0 y).symm.trans hy)
  · rintro ⟨y, rfl⟩
    refine ⟨⟨A.normalize 1 y, A.normalize_mem_normalized 1 y⟩,
      (A.normalizedComplex_d_apply 0 _).trans (Subtype.ext ?_)⟩
    rw [coe_normalizedBoundary_apply, ← normalize_boundary, normalize_zero, boundary_zero,
      one_apply_eq_self]
    exact (LinearEquiv.coe_ofTop_symm_apply _ _).symm

/-- The class of a `0`-cube is natural for morphisms of cubical modules. -/
@[simp]
theorem homologyMap_homologyZeroClass {A B : CubicalModule.{v} R} (φ : A ⟶ B) (x : A.X 0) :
    HomologicalComplex.homologyMap (normalizedComplexFunctor.map φ) 0 (A.homologyZeroClass x) =
      B.homologyZeroClass (φ.f 0 x) :=
  -- the inverse of `LinearEquiv.ofTop` sends `x` to `⟨x, _⟩` by definition
  HomologicalComplex.homologyMap_moduleCatHomologyClass _ _ _ _ _ _ (φ.f 0)
    (fun x ↦ normalizedComplexFunctor_map_f_apply φ 0 ⟨x, by simp⟩) x

end TauCeti.CubicalModule
