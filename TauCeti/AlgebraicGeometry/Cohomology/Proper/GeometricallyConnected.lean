/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# The locus of geometrically connected fibres is open

Let `f : X ⟶ S` be a proper flat morphism with geometrically reduced fibres over a locally
Noetherian scheme, for instance a proper smooth morphism. The set of points `s` of `S` whose fibre
`X_s` is geometrically connected is open
(`AlgebraicGeometry.Scheme.Hom.isOpen_setOf_geometricallyConnected_fiberToSpecResidueField`).

A geometrically reduced proper scheme `X_s` over `κ(s)` is geometrically connected exactly when it
is nonempty and `dim H⁰(X_s, 𝒪) ≤ 1`, that is, when its global functions are the constants. The
second condition is open by the semicontinuity theorem, and the first because `f` is open. The
characterization holds for all proper morphisms with geometrically reduced fibres
(`AlgebraicGeometry.Scheme.Hom.geometricallyConnected_fiberToSpecResidueField_iff`).

Consequently, if the fibre of `f` at `s` is geometrically connected, then `f` is geometrically
connected over an open neighbourhood of `s`
(`AlgebraicGeometry.Scheme.Hom.exists_geometricallyConnected_morphismRestrict`).

## References

* [The Stacks Project, Tag 0E0N](https://stacks.math.columbia.edu/tag/0E0N): for a proper flat
  morphism of finite presentation with reduced geometric fibres, the number of geometric connected
  components of the fibres is locally constant.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- If `f` is proper with geometrically reduced fibres, then the fibre of `f` at `s` is
geometrically connected exactly when it is nonempty and its space of global functions has dimension
less than two over `κ(s)`. -/
theorem geometricallyConnected_fiberToSpecResidueField_iff [IsProper f]
    [GeometricallyReduced f] (s : S) :
    GeometricallyConnected (f.fiberToSpecResidueField s) ↔
      Modules.fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 0 s < 2 ∧
        s ∈ Set.range f := by
  let K : Type u := S.residueField s
  let F : Scheme.{u} := f.fiber s
  let : F.Over (Spec (.of K)) := f.fiberOverSpecResidueField s
  have : IsProper (F ↘ Spec (.of K)) := inferInstanceAs (IsProper (f.fiberToSpecResidueField s))
  have : GeometricallyReduced (F ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyReduced (f.fiberToSpecResidueField s))
  have hrank : Modules.fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj f 0 s =
      Module.finrank K (Cohomology (InvertibleSheaf.trivial F).obj 0) := by
    rw [Modules.fiberCohomologyFinrank_def]
    exact Modules.finrank_cohomology_congr K (InvertibleSheaf.pullbackTrivialObjIso (f.fiberι s)) 0
  have hne : s ∈ Set.range f ↔ Nonempty F := by
    rw [← Set.range_nonempty_iff_nonempty (f := f.fiberι s), f.range_fiberι,
      Set.preimage_singleton_nonempty]
  rw [hrank, hne]
  have hmap : Modules.baseRingToGlobalSections K F =
      (F ↘ Spec (.of K)).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom :=
    RingHom.ext fun c ↦ Modules.baseRingToGlobalSections_apply K F c
  constructor
  · intro h
    have : GeometricallyConnected (F ↘ Spec (.of K)) := h
    have : ConnectedSpace F := GeometricallyConnected.connectedSpace_of_subsingleton
      (F ↘ Spec (.of K))
    refine ⟨?_, inferInstance⟩
    rw [finrank_cohomology_zero_trivial_eq_one_of_surjective K
      (F.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
        K).surjective]
    exact one_lt_two
  · rintro ⟨h, _⟩
    have h1 := (finrank_cohomology_zero_trivial_eq_one_iff_bijective K).mp
      (le_antisymm (Nat.lt_succ_iff.mp h) (Modules.finrank_cohomology_zero_trivial_pos K (X := F)))
    rw [hmap, RingHom.coe_comp, Function.Bijective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)] at h1
    have : IsIso (F ↘ Spec (.of K)).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr h1
    exact GeometricallyConnected.of_isIso_appTop (F ↘ Spec (.of K))

/-- **The locus of geometrically connected fibres is open** for a proper flat morphism with
geometrically reduced fibres over a locally Noetherian scheme, in particular for a proper smooth
morphism. -/
theorem isOpen_setOf_geometricallyConnected_fiberToSpecResidueField [IsLocallyNoetherian S]
    [IsProper f] [Flat f] [GeometricallyReduced f] :
    IsOpen {s : S | GeometricallyConnected (f.fiberToSpecResidueField s)} := by
  have : LocallyOfFinitePresentation f := inferInstance
  simp only [geometricallyConnected_fiberToSpecResidueField_iff, Set.ofPred_and]
  refine IsOpen.inter ?_ f.isOpenMap.isOpen_range
  refine (f.upperSemicontinuous_fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj
    (fun x ↦ ?_) 0).isOpen_preimage 2
  algebraize [(f.stalkMap x).hom]
  let := Module.compHom ((InvertibleSheaf.trivial X).obj.presheaf.stalk x) (f.stalkMap x).hom
  have : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      ((InvertibleSheaf.trivial X).obj.presheaf.stalk x) :=
    -- Both the algebra structure and the scalar action on the right are defined through `f_x`.
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  exact Module.Flat.trans _ (X.presheaf.stalk x) _

/-- **Geometrically connected fibres spread out.** Let `f : X ⟶ S` be a proper flat morphism with
geometrically reduced fibres over a locally Noetherian scheme. If the fibre of `f` at `s` is
geometrically connected, for instance if `s` is the generic point of an integral scheme `S` and the
generic fibre of `f` is geometrically connected, then `f` is geometrically connected over an open
neighbourhood of `s`. -/
theorem exists_geometricallyConnected_morphismRestrict [IsLocallyNoetherian S]
    [IsProper f] [Flat f] [GeometricallyReduced f] {s : S}
    (hs : GeometricallyConnected (f.fiberToSpecResidueField s)) :
    ∃ U : S.Opens, s ∈ U ∧ GeometricallyConnected (f ∣_ U) :=
  ⟨⟨_, f.isOpen_setOf_geometricallyConnected_fiberToSpecResidueField⟩, hs,
    (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback
      (isPullback_morphismRestrict f _).flip).mpr fun t ↦ t.property⟩

end Scheme.Hom

end AlgebraicGeometry
