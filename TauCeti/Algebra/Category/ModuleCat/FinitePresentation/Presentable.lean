/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Ring.Shrink
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Finite presentability in the category of modules over a ring

Via the one-object preadditive category of a ring, finite presentation by generators and
relations agrees with preservation of filtered colimits by the covariant Hom functor. For a ring
that is small in the universe of the modules, restriction of scalars along `Shrink.ringEquiv`
reduces to the case of a ring in that universe. Lifting the modules to the universe of the ring
shows that finitely presented modules are finitely presentable with no smallness assumption.
-/

public section

universe v u

open CategoryTheory Limits Opposite TauCeti

namespace ModuleCat

/-- Finite presentation descends along restriction of scalars by a surjective ring
homomorphism. -/
private theorem finitePresentation_of_restrictScalars {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (M : ModuleCat.{v} S)
    [Module.FinitePresentation R ((restrictScalars f).obj M)] :
    Module.FinitePresentation S M := by
  let : Module R S := Module.compHom S f
  have : IsScalarTower R S S := ⟨fun r s s' ↦ mul_assoc (f r) s s'⟩
  have : IsScalarTower R S ((restrictScalars f).obj M) :=
    ⟨fun r s m ↦ mul_smul (f r) s (show M from m)⟩
  let g : R →ₗ[R] S := { toFun := f, map_add' := map_add f, map_smul' := map_mul f }
  have : Module.Finite R S := .of_surjective g hf
  exact .of_restrictScalars_finitePresentation R S ((restrictScalars f).obj M)

/-- Finite presentation is invariant under restriction of scalars along a ring isomorphism. -/
private theorem finitePresentation_restrictScalars_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (M : ModuleCat.{v} S) :
    Module.FinitePresentation R ((restrictScalars e.toRingHom).obj M) ↔
      Module.FinitePresentation S M := by
  refine ⟨fun _ ↦ finitePresentation_of_restrictScalars e.toRingHom e.surjective M, fun _ ↦ ?_⟩
  have : Module.FinitePresentation S
      ((restrictScalars e.symm.toRingHom).obj ((restrictScalars e.toRingHom).obj M)) :=
    .of_equiv (M := M) ((restrictScalarsEquivalenceOfRingEquiv e).unitIso.app M).toLinearEquiv
  exact finitePresentation_of_restrictScalars e.symm.toRingHom e.symm.surjective _

/-- The comparison for a ring in the universe of its modules. -/
private theorem finitePresentation_iff_isFinitelyPresentable_self {A : Type u} [Ring A]
    (M : ModuleCat.{u} A) :
    Module.FinitePresentation A M ↔ IsFinitelyPresentable.{u} M := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (isFinitelyPresentedFunctor_moduleCatEquivModCat_iff M).symm.trans
    (ModCat.isFinitelyPresentedFunctor_iff_isFinitelyPresentable.trans
      (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0
        (moduleCatEquivModCat A).functor))

/-- A left module over a ring is finitely presented if and only if it is finitely presentable
in the module category, whenever the ring is small in the universe of the modules. -/
theorem finitePresentation_iff_isFinitelyPresentable {A : Type u} [Ring A] [Small.{v} A]
    (M : ModuleCat.{v} A) :
    Module.FinitePresentation A M ↔ IsFinitelyPresentable.{v} M := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  let e := Shrink.ringEquiv.{v} A
  exact (finitePresentation_restrictScalars_iff e M).symm.trans
    ((finitePresentation_iff_isFinitelyPresentable_self _).trans
      (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0 (restrictScalars e.toRingHom)))

/-- A finitely presented left module over a ring is finitely presentable in the module category,
with no smallness assumption on the ring: lifting universes to that of the ring reduces this to
`finitePresentation_iff_isFinitelyPresentable`. -/
theorem isFinitelyPresentable_of_finitePresentation {A : Type u} [Ring A] (M : ModuleCat.{v} A)
    [Module.FinitePresentation A M] : IsFinitelyPresentable.{v} M := by
  let U := uliftFunctor.{u, v} A
  have : Module.FinitePresentation A (U.obj M) := .of_equiv ULift.moduleEquiv.symm
  have := (finitePresentation_iff_isFinitelyPresentable (U.obj M)).1 this
  have := Cardinal.fact_isRegular_aleph0.{v}
  have := Cardinal.fact_isRegular_aleph0.{max v u}
  refine (isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{max v u} M _).2 ?_
  suffices (U ⋙ uliftCoyoneda.{v}.obj (op (U.obj M))).IsCardinalAccessible Cardinal.aleph0.{v}
    from Functor.isCardinalAccessible_of_natIso ((fullyFaithfulUliftFunctor A).homNatIso' M) _
  refine ⟨fun J _ _ ↦ ?_⟩
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{v}
  have : IsCardinalFiltered J Cardinal.aleph0.{max v u} := (isCardinalFiltered_aleph0_iff J).2 this
  have : PreservesColimitsOfShape J (uliftCoyoneda.{v}.obj (op (U.obj M))) :=
    Functor.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall _
      Cardinal.aleph0.{max v u} J
  have : PreservesColimitsOfShape J (U ⋙ forget _) :=
    preservesColimitsOfShape_of_natIso (uliftFunctorForgetIso A).symm
  have : PreservesFilteredColimitsOfSize.{v, v} (forget (ModuleCat.{max v u} A)) :=
    preservesFilteredColimitsOfSize_shrink.{v, u, v, u} _
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{max v u} A)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : PreservesColimitsOfShape J U :=
    preservesColimitsOfShape_of_reflects_of_preserves U (forget _)
  exact comp_preservesColimitsOfShape U (uliftCoyoneda.{v}.obj (op (U.obj M)))

end ModuleCat
