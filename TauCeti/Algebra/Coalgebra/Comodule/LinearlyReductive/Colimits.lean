/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Functor
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Reynolds
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact

/-!
# Invariants of linearly reductive groups preserve colimits

Let `H` be a linearly reductive bialgebra over a field `k`, for instance the coordinate Hopf
algebra of a linearly reductive affine group `G`. The functor `M ↦ M^G` of invariants on
`H`-comodules is a right adjoint in general, so it preserves limits. This file proves that it
preserves all colimits.

The Reynolds operator is a projection `M → M^G` that is natural in `M`. So the functor of
invariants is a retract of the functor that forgets the coaction. The forgetful functor has a right
adjoint, the cofree comodule, and a retract of a functor that preserves a colimit preserves this
colimit.

Conversely, a commutative Hopf algebra is linearly reductive if its invariants preserve finite
colimits, because then they preserve surjections.

## Main declarations

* `TauCeti.ComoduleCat.fixedFunctorRetract`: the functor of invariants as a retract of the
  forgetful functor to `k`-modules.
* `TauCeti.ComoduleCat.preservesColimitsOfSize_fixedFunctor_of_isLinearlyReductive`: the functor of
  invariants preserves colimits.
* `TauCeti.ComoduleCat.preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive`: it preserves
  finite colimits, for comodules in every universe.
* `TauCeti.Coalgebra.isLinearlyReductive_iff_preservesFiniteColimits_fixedFunctor`: linear
  reductivity of a commutative Hopf algebra as right exactness of the functor of invariants.

## References

* D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, third edition, Chapter 1,
  §1.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ComoduleCat

universe u v w a b

section Bialgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)

/-- The functor of invariants of a linearly reductive bialgebra is a retract of the forgetful
functor to `k`-modules: the inclusion is `M^H ⊆ M`, and the retraction is the Reynolds operator. -/
noncomputable def fixedFunctorRetract :
    Retract (fixedFunctor.{u, v, w} k H)
      (forget₂ (ComoduleCat.{u, v, w} k H) (ModuleCat.{w} k)) where
  i :=
    { app := fun M ↦ (ModuleCat.homLinearEquiv (S := k)).symm
        (Comodule.fixedSubcomodule k H M).toSubmodule.subtype
      naturality := fun _ _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
        coe_fixedFunctor_map_hom_apply k H f m }
  r :=
    { app := fun M ↦ (ModuleCat.homLinearEquiv (S := k)).symm (hH.isProj_reynolds M).codRestrict
      naturality := fun M _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
        Subtype.ext <| (hH.map_reynolds f m).symm.trans (coe_fixedFunctor_map_hom_apply k H f
          ⟨hH.reynolds M m, hH.reynolds_mem_fixedSubcomodule (M := M) m⟩).symm }
  retract := by
    ext M m
    exact (hH.isProj_reynolds M).codRestrict_apply_cod m

/-- The inclusion of `fixedFunctorRetract` is the inclusion of the invariant vectors. -/
@[simp]
theorem fixedFunctorRetract_i_app_hom_apply (M : ComoduleCat.{u, v, w} k H)
    (m : (fixedFunctor k H).obj M) :
    ((fixedFunctorRetract hH).i.app M).hom m = Subtype.val m :=
  (rfl)

/-- The retraction of `fixedFunctorRetract` is the Reynolds operator. -/
@[simp]
theorem coe_fixedFunctorRetract_r_app_hom_apply (M : ComoduleCat.{u, v, w} k H) (m : M) :
    Subtype.val (((fixedFunctorRetract hH).r.app M).hom m) = hH.reynolds M m :=
  (rfl)

include hH in
/-- **The invariants of a linearly reductive bialgebra preserve colimits.** -/
theorem preservesColimitsOfSize_fixedFunctor_of_isLinearlyReductive :
    PreservesColimitsOfSize.{a, b} (fixedFunctor.{u, v, max v w} k H) where
  preservesColimitsOfShape {J} _ :=
    have := (cofreeAdjunction.{u, v, w} k H).leftAdjoint_preservesColimits
    (ObjectProperty.preservesColimitsOfShape J).prop_of_retract (fixedFunctorRetract hH)
      (inferInstanceAs (PreservesColimitsOfShape J
        (forget₂ (ComoduleCat.{u, v, max v w} k H) (ModuleCat.{max v w} k))))

include hH in
/-- The invariants of a linearly reductive bialgebra preserve finite colimits, for comodules in
every universe. -/
theorem preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive :
    PreservesFiniteColimits (fixedFunctor.{u, v, w} k H) :=
  ObjectProperty.preservesFiniteColimits.prop_of_retract (fixedFunctorRetract hH)
    (inferInstanceAs (PreservesFiniteColimits
      (forget₂ (ComoduleCat.{u, v, w} k H) (ModuleCat.{w} k))))

end Bialgebra

end TauCeti.ComoduleCat

namespace TauCeti.Coalgebra

open ComoduleCat

/-- A commutative Hopf algebra over a field is linearly reductive exactly when the functor of
invariants preserves finite colimits. It is enough to test comodules in the universe of the
field. -/
theorem isLinearlyReductive_iff_preservesFiniteColimits_fixedFunctor {k : Type u} [Field k]
    {H : Type v} [CommRing H] [HopfAlgebra k H] :
    IsLinearlyReductive.{u, v, u} k H ↔
      PreservesFiniteColimits (fixedFunctor.{u, v, u} k H) := by
  refine ⟨fun hH ↦ preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive hH, fun _ ↦ ?_⟩
  refine isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective.2
    fun M N f hf ↦ ?_
  let g : ComoduleCat.of k H M ⟶ ComoduleCat.of k H N := f.hom
  have : Epi g := ConcreteCategory.epi_of_surjective g hf
  exact (ModuleCat.epi_iff_surjective ((fixedFunctor k H).map g)).1 inferInstance

end TauCeti.Coalgebra
