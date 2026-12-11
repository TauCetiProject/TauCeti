/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.FormalScheme.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Flat morphisms of formal schemes

A morphism of formal schemes is flat when its maps on local rings are flat. This condition
is stable under composition, holds for open immersions, and can be checked on an open cover
of the source. On ordinary schemes it agrees with Mathlib's flatness predicate.

Pullback along a flat formal morphism is exact on all sheaves of modules. This applies in
particular to exact sequences of coherent modules, without requiring the modules themselves
to be flat. The pullback used here is Mathlib's sheaf-module pullback along
`TauCeti.FormalScheme.toRingCatSheafHom`, following Mathlib's
`AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom`.
Exactness follows from the ringed-space stalk formula and
`TauCeti.SheafOfModules.preservesHomology_pullback_of_flat`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, §10.
* The Stacks Project, *Sheaves of Modules*, the section on flat morphisms of ringed spaces.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

local instance (f : X ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f)] :
    LocallyRingedSpace.IsOpenImmersion f.hom :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f))

/-- A morphism of formal schemes is flat if its homomorphisms on local rings are flat. -/
@[mk_iff]
class Flat (f : X ⟶ Y) : Prop where
  /-- The induced homomorphism on each local ring is flat. -/
  stalkMap (f) (x : X) : (f.hom.stalkMap x).hom.Flat

namespace Flat

variable (f : X ⟶ Y)

/-- Every open immersion of formal schemes is flat. -/
instance (priority := 900) of_isOpenImmersion
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f)] : Flat f :=
  ⟨fun x ↦ .of_bijective (ConcreteCategory.bijective_of_isIso (f.hom.stalkMap x))⟩

/-- A morphism from the empty formal scheme is flat. -/
instance of_isEmpty [IsEmpty X] : Flat f :=
  ⟨fun x ↦ isEmptyElim x⟩

/-- Composites of flat morphisms of formal schemes are flat. -/
instance comp (g : Y ⟶ Z) [Flat f] [Flat g] : Flat (f ≫ g) := by
  constructor
  intro x
  rw [FormalScheme.stalkMap_comp]
  exact (stalkMap g (f.hom.base x)).comp (stalkMap f x)

/-- Composing with an open immersion of the target does not change flatness. -/
@[simp]
theorem comp_iff_of_isOpenImmersion (g : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map g)] :
    Flat (f ≫ g) ↔ Flat f := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hx := stalkMap (f ≫ g) x
  rw [FormalScheme.stalkMap_comp] at hx
  exact (RingHom.Flat.comp_iff_of_bijective_right
    (ConcreteCategory.bijective_of_isIso (g.hom.stalkMap (f.hom.base x)))).mp hx

/-- Flatness can be checked after precomposition with any jointly surjective family of open
immersions. In particular it can be checked on affine formal charts. -/
theorem iff_of_openCover {ι : Type v} {U : ι → FormalScheme.{u}}
    (j : ∀ i, U i ⟶ X) [∀ i, LocallyRingedSpace.IsOpenImmersion
      (forgetToLocallyRingedSpace.map (j i))]
    (hj : ∀ x : X, ∃ i y, (j i).hom.base y = x) :
    Flat f ↔ ∀ i, Flat (j i ≫ f) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨i, y, rfl⟩ := hj x
  have := h i
  have hy := stalkMap (j i ≫ f) y
  rw [FormalScheme.stalkMap_comp] at hy
  exact (RingHom.Flat.comp_iff_of_bijective_left
    (ConcreteCategory.bijective_of_isIso ((j i).hom.stalkMap y))).mp hy

/-- Flatness is local on the source, expressed using restrictions to an open cover. -/
theorem iff_of_iSup_eq_top {ι : Type v} (U : ι → Opens X) (hU : iSup U = ⊤) :
    Flat f ↔ ∀ i, Flat (X.ofRestrict (U i) ≫ f) := by
  apply iff_of_openCover f (fun i ↦ X.ofRestrict (U i))
  intro x
  have hx : x ∈ iSup U := hU ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hrange := X.range_ofRestrict (U i)
  exact ⟨i, (Set.ext_iff.mp hrange x).mpr hi⟩

end Flat

/-- A morphism of ordinary schemes is flat as a formal morphism exactly when it is flat as a
scheme morphism. -/
@[simp]
theorem flat_ofScheme_map_iff {S T : Scheme.{u}} (f : S ⟶ T) :
    Flat (ofScheme.map f) ↔ AlgebraicGeometry.Flat f := by
  rw [flat_iff, AlgebraicGeometry.Flat.iff_flat_stalkMap]
  rw [← forgetToLocallyRingedSpace_map, forgetToLocallyRingedSpace_map_ofScheme_map]
  unfold Scheme.Hom.stalkMap
  rfl

instance {S T : Scheme.{u}} (f : S ⟶ T) [AlgebraicGeometry.Flat f] : Flat (ofScheme.map f) :=
  (flat_ofScheme_map_iff f).mpr inferInstance

namespace Flat

variable (f : X ⟶ Y) [Flat f]

/-- Pullback along a flat morphism of formal schemes preserves homology of sheaves of modules.
In particular, it preserves short exact sequences of coherent modules. -/
instance preservesHomology_pullback :
    (Modules.pullback f).PreservesHomology := by
  simpa only [Modules.pullback_eq] using
    SheafOfModules.preservesHomology_pullback_of_flat (toRingCatSheafHom f)
      (fun x ↦ by simpa using stalkMap f x)

/-- Pullback along a flat morphism of formal schemes preserves finite limits of sheaves of
modules. -/
instance preservesFiniteLimits_pullback :
    PreservesFiniteLimits (Modules.pullback f) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

end Flat

end TauCeti.FormalScheme
