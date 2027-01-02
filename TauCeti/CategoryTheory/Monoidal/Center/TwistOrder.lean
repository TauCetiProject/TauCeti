/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.CategoryTheory.Monoidal.Center.Ribbon
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.FiniteOrder
import TauCeti.CategoryTheory.Preadditive.Schur

/-!
# The twist of the centre of a spherical fusion category has finite order

Let `C` be a spherical fusion category over an algebraically closed field `k`: a finite semisimple
`k`-linear spherical category with `k`-bilinear tensor product of morphisms, finite-dimensional
morphism spaces, finitely many simple classes and simple unit. Assume that its global dimension is
not zero; this holds if `k` has characteristic zero. Its Drinfeld centre is a finite semisimple
ribbon category, so its twist `θ` has finite order. Hence there is an integer `N > 0` with
`θ_X ^ N = 1` for all objects `X` of the centre, which is the hypothesis for the periodicity of the
generalized Frobenius–Schur indicators of `C` with values in all `X`.

The twist is the one of the canonical braiding and pivotal structure of the centre,
`TauCeti.balancedOfBraidedPivotal (Center C)`.

## Main results

* `CategoryTheory.Center.isOfFinOrder_twist_of_globalDim_ne_zero`: the twist of the centre has
  finite order if `globalDim C ≠ 0`;
* `CategoryTheory.Center.isOfFinOrder_twist_of_charZero`: the twist of the centre has finite order
  in characteristic zero;
* `CategoryTheory.Center.exists_forall_twist_app_pow_eq_one_of_globalDim_ne_zero` and
  `CategoryTheory.Center.exists_forall_twist_app_pow_eq_one_of_charZero`: under the same hypotheses
  there is one integer `N > 0` with `θ_X ^ N = 1` for every object `X` of the centre.

## References

* S.-H. Ng, P. Schauenburg, *Frobenius–Schur indicators and exponents of spherical categories*,
  Adv. Math. **211** (2007), 34–71, [arXiv:math/0601012](https://arxiv.org/abs/math/0601012), §4
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace CategoryTheory.Center

variable (k : Type*) [Field k] [IsAlgClosed k]
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [SphericalCategory C] [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

include k

/-- The twist of the centre of a spherical fusion category of nonzero global dimension, over an
algebraically closed field, has finite order. -/
theorem isOfFinOrder_twist_of_globalDim_ne_zero [Fintype (SimpleClasses C)]
    (hdim : globalDim C ≠ 0) :
    IsOfFinOrder (Aut.of (balancedOfBraidedPivotal (Center C)).twist) := by
  have := isFiniteSemisimpleCategory_of_globalDim_ne_zero k hdim
  have : Finite (SimpleClasses (Center C)) := finite_simpleClasses k
  let := balancedOfBraidedPivotal (Center C)
  have := ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero k hdim
  exact RibbonCategory.isOfFinOrder_twist fun S _ ↦
    (bijective_algebraMap_end_of_simple k S).surjective

/-- For a spherical fusion category of nonzero global dimension, over an algebraically closed field,
there is one positive integer `N` with `θ_X ^ N = 1` for every object `X` of the centre. -/
theorem exists_forall_twist_app_pow_eq_one_of_globalDim_ne_zero [Fintype (SimpleClasses C)]
    (hdim : globalDim C ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Center C,
      (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1 :=
  -- The component at `X` is an automorphism of `(𝟭 (Center C)).obj X`, which is `X` by definition.
  (Aut.isOfFinOrder_of_iff_exists_forall_app _).1 (isOfFinOrder_twist_of_globalDim_ne_zero k C hdim)

variable [CharZero k] [Finite (SimpleClasses C)]

/-- The twist of the centre of a spherical fusion category over an algebraically closed field of
characteristic zero has finite order. -/
theorem isOfFinOrder_twist_of_charZero :
    IsOfFinOrder (Aut.of (balancedOfBraidedPivotal (Center C)).twist) := by
  let := Fintype.ofFinite (SimpleClasses C)
  exact isOfFinOrder_twist_of_globalDim_ne_zero k C (TauCeti.globalDim_ne_zero k C)

/-- For a spherical fusion category over an algebraically closed field of characteristic zero there
is one positive integer `N` with `θ_X ^ N = 1` for every object `X` of the centre. -/
theorem exists_forall_twist_app_pow_eq_one_of_charZero :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Center C,
      (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ N = 1 :=
  -- The component at `X` is an automorphism of `(𝟭 (Center C)).obj X`, which is `X` by definition.
  (Aut.isOfFinOrder_of_iff_exists_forall_app _).1 (isOfFinOrder_twist_of_charZero k C)

end CategoryTheory.Center
