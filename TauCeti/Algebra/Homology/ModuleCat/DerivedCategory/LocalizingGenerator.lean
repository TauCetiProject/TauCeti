/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Compact
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# The regular module generates the derived category under coproducts

The localizing closure of the regular module in degree zero is the whole unbounded derived
category of modules, for any ring and any choice of the small-Hom derived category. This is the
case of the regular module, a compact projective separator of the category of modules, in
`DerivedCategory.localizingClosure_map_singleFunctor_eq_top`.

This is the localizing generation statement for the affine derived category, associated with
the affine case of Stacks, Theorem 36.15.3 (Tag 09IS).
-/

public section

open CategoryTheory Limits DerivedCategory

universe u

namespace TauCeti

variable (R : Type u) [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- The localizing closure of the regular `R`-module in degree zero is the whole unbounded
derived category, for every chosen model with Hom types in the universe of `R`. -/
theorem localizingClosure_singleton_ring_eq_top :
    (ObjectProperty.singleton
      ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))).localizingClosure = ⊤ := by
  have hcomp : IsCompactForCoproducts (ModuleCat.of R R) :=
    (isCompactForCoproducts_iff_preservesColimitsOfShape _).2 fun _ ↦
      preservesColimitsOfShape_of_natIso (moduleCatPreadditiveCoyonedaRingIso R).symm
  -- Instance search for `EssentiallySmall` does not fix the universe of the smallness of `Unit`.
  have : ObjectProperty.Small.{u} (ObjectProperty.singleton (ModuleCat.of R R)) := inferInstance
  have h := localizingClosure_map_singleFunctor_eq_top
    (P := ObjectProperty.singleton (ModuleCat.of R R))
    (ModuleCat.isSeparator_of_isGenerator (ModuleCat.of R R))
    (by rintro _ ⟨⟩; infer_instance) ((ObjectProperty.singleton_le_iff ..).2 hcomp)
  refine top_unique (h.ge.trans (ObjectProperty.localizingClosure_le ?_))
  -- The localizing closure is closed under isomorphisms, so it contains the whole image class.
  rintro _ ⟨_, ⟨⟩, ⟨e⟩⟩
  exact ObjectProperty.prop_of_iso _ e
    (ObjectProperty.le_localizingClosure _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

end TauCeti
