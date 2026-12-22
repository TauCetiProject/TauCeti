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
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Exact
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Fixed

/-!
# Invariants of linearly reductive groups preserve colimits

Let `H` be a linearly reductive bialgebra over a field `k`, for instance the coordinate Hopf
algebra of a linearly reductive affine group `G`. The functor `M ↦ M^G` of invariants on
`H`-comodules is a right adjoint in general, so it preserves limits. This file proves that it
preserves colimits, for comodules in a universe that contains the universe of `H`. It preserves
finite colimits for comodules in every universe, and for this `H` can be a linearly reductive
coalgebra with a distinguished element `1`.

The Reynolds operator is a projection `M → M^G` that is natural in `M`. So the functor of
invariants is a retract of the functor that forgets the coaction. The forgetful functor has a right
adjoint, the cofree comodule, and a retract of a functor that preserves a colimit preserves this
colimit. For finite colimits, it is enough that invariants preserve exact pairs and surjections.

Conversely, a commutative Hopf algebra is linearly reductive if its invariants preserve finite
colimits, because then they preserve surjections.

## Main declarations

* `TauCeti.ComoduleCat.fixedFunctorRetract`: the functor of invariants as a retract of the
  forgetful functor to `k`-modules.
* `TauCeti.ComoduleCat.preservesColimitsOfSize_fixedFunctor_of_isLinearlyReductive`: the functor of
  invariants preserves colimits, for comodules in a universe that contains the universe of `H`.
* `TauCeti.ComoduleCat.preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive`: it preserves
  finite colimits, for comodules in every universe over a linearly reductive coalgebra.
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

section Coalgebra

variable {k : Type u} [Field k] {H : Type v} [AddCommMonoid H] [Module k H] [Coalgebra k H] [One H]

/-- The invariants of a linearly reductive coalgebra with a distinguished element `1` preserve
finite colimits, for comodules in every universe. -/
theorem preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    PreservesFiniteColimits (fixedFunctor.{u, v, w} k H) := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦ ⟨?_, ?_⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (Comodule.Hom.exact_fixedMap_of_isLinearlyReductive S.f S.g hH
        (S.comoduleCat_exact_iff_function_exact.1 hS.exact))
  · exact (ModuleCat.epi_iff_surjective _).2
      (Comodule.Hom.fixedMap_surjective_of_isLinearlyReductive S.g hH hS.comoduleCat_surjective_g)

end Coalgebra

section Bialgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
  (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)

/-- The functor of invariants of a linearly reductive bialgebra is a retract of the forgetful
functor to `k`-modules: the inclusion is `M^H ⊆ M`, and the retraction is the Reynolds operator. -/
noncomputable def fixedFunctorRetract :
    Retract (fixedFunctor.{u, v, w} k H)
      (forget₂ (ComoduleCat.{u, v, w} k H) (ModuleCat.{w} k)) where
  -- `(fixedFunctor k H).obj M` and `(forget₂ _ _).obj M` are `ModuleCat.of k _` only by definition,
  -- so `simp` cannot evaluate the composites below. The `exact` steps use these definitions.
  i :=
    { app := fun M ↦ ModuleCat.ofHom (X := Comodule.fixedSubcomodule k H M) (Y := M)
        (Comodule.fixedSubcomodule k H M).toSubmodule.subtype
      naturality := fun _ _ f ↦ by
        ext m
        exact coe_fixedFunctor_map_hom_apply k H f m }
  r :=
    { app := fun M ↦ ModuleCat.ofHom (X := M) (Y := Comodule.fixedSubcomodule k H M)
        (hH.isProj_reynolds M).codRestrict
      naturality := fun M _ f ↦ by
        ext m
        exact Subtype.ext <| (hH.map_reynolds f m).symm.trans (coe_fixedFunctor_map_hom_apply k H f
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

end Bialgebra

/-- **The invariants of a linearly reductive bialgebra preserve colimits**, for comodules in a
universe that contains the universe of `H`. For finite colimits, the theorem
`preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive` has no condition on the universe. -/
theorem preservesColimitsOfSize_fixedFunctor_of_isLinearlyReductive {k : Type u} [Field k]
    {H : Type v} [Semiring H] [Bialgebra k H] (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) :
    PreservesColimitsOfSize.{a, b} (fixedFunctor.{u, v, max v w} k H) where
  preservesColimitsOfShape {J} _ :=
    -- The Reynolds operator is constructed for a ring.
    let : Ring H := Algebra.semiringToRing k
    have := (cofreeAdjunction.{u, v, w} k H).leftAdjoint_preservesColimits
    (ObjectProperty.preservesColimitsOfShape J).prop_of_retract (fixedFunctorRetract hH)
      (inferInstanceAs (PreservesColimitsOfShape J
        (forget₂ (ComoduleCat.{u, v, max v w} k H) (ModuleCat.{max v w} k))))

end TauCeti.ComoduleCat

namespace TauCeti.Coalgebra

open ComoduleCat

/-- A commutative Hopf algebra over a field is linearly reductive exactly when the functor of
invariants preserves finite colimits. It is enough to test comodules in the universe of the
field. -/
theorem isLinearlyReductive_iff_preservesFiniteColimits_fixedFunctor {k : Type u} [Field k]
    {H : Type v} [CommSemiring H] [HopfAlgebra k H] :
    IsLinearlyReductive.{u, v, u} k H ↔
      PreservesFiniteColimits (fixedFunctor.{u, v, u} k H) := by
  refine ⟨fun hH ↦ preservesFiniteColimits_fixedFunctor_of_isLinearlyReductive hH, fun _ ↦ ?_⟩
  refine isLinearlyReductive_iff_forall_fixedMap_surjective_of_surjective.2
    fun M N f hf ↦ ?_
  -- A morphism of `FGComoduleCat k H` is by definition a morphism of the underlying comodules, so
  -- `f.hom` is also a morphism of `ComoduleCat k H`.
  let g : ComoduleCat.of k H M ⟶ ComoduleCat.of k H N := f.hom
  have : Epi g := ConcreteCategory.epi_of_surjective g hf
  have hg := (ModuleCat.epi_iff_surjective ((fixedFunctor k H).map g)).1 inferInstance
  exact fun y ↦ (hg y).imp fun x hx ↦ (fixedFunctor_map_hom_apply k H g x).symm.trans hx

end TauCeti.Coalgebra
