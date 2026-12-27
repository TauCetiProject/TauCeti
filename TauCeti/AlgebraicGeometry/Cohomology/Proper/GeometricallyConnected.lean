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
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Generic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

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

Without assuming the fibres geometrically reduced, the points of `S` whose fibre is smooth and
geometrically connected still form an open set, since the smooth fibres of a proper flat morphism
lie over an open set; see
`Scheme.Hom.isOpen_setOf_smooth_and_geometricallyConnected_fiberToSpecResidueField`. By
generic flatness, if the generic fibre of a proper morphism to an irreducible Noetherian scheme of
dimension at most one is smooth and geometrically connected, then so are all but finitely many
fibres (`Scheme.Hom.finite_setOf_not_smooth_and_geometricallyConnected_fiberToSpecResidueField`).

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
    (fun x ↦ (InvertibleSheaf.trivial X).obj.flat_stalk_over_target f x) 0).isOpen_preimage 2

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

/-- **The locus of smooth geometrically connected fibres is open.** Let `f : X ⟶ S` be a proper flat
morphism to a locally Noetherian scheme. The points of `S` whose fibre is smooth and geometrically
connected form an open set; no condition is imposed on the other fibres. -/
theorem isOpen_setOf_smooth_and_geometricallyConnected_fiberToSpecResidueField
    [IsLocallyNoetherian S] [IsProper f] [Flat f] :
    IsOpen {s : S | Smooth (f.fiberToSpecResidueField s) ∧
      GeometricallyConnected (f.fiberToSpecResidueField s)} := by
  -- The smooth fibres lie over an open set `V`, over which `f` is smooth.
  let V : S.Opens := f.fiberSubsetOpen f.smoothLocus
  have hV (s : S) : Smooth (f.fiberToSpecResidueField s) ↔ s ∈ V := by
    simp only [f.smooth_fiberToSpecResidueField_iff, V, f.mem_fiberSubsetOpen, Set.subset_def,
      Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
  have : Smooth (f ∣_ V) := (f.smooth_restrict_iff_le_fiberSubsetOpen V).mpr le_rfl
  convert V.ι.isOpenEmbedding.isOpenMap _
    (f ∣_ V).isOpen_setOf_geometricallyConnected_fiberToSpecResidueField using 1
  ext s
  have key (t : V) := fiberToSpecResidueField_iff_of_isPullback
    (P := @GeometricallyConnected) (isPullback_morphismRestrict f V).flip t
  constructor
  · exact fun h ↦ ⟨⟨s, (hV s).1 h.1⟩, (key _).2 h.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(hV _).2 t.property, (key t).1 ht⟩

/-- **All but finitely many fibres are smooth and geometrically connected.** Let `f : X ⟶ S` be a
proper morphism to an irreducible Noetherian scheme of dimension at most one. If the generic fibre
is smooth and geometrically connected, then so are all but finitely many fibres. Flatness is not
assumed, since `f` is flat over a dense open subset of the reduction of `S`. -/
theorem finite_setOf_not_smooth_and_geometricallyConnected_fiberToSpecResidueField
    [IsNoetherian S] [IrreducibleSpace S] [IsProper f] (hS : topologicalKrullDim S ≤ 1)
    (hsmooth : Smooth (f.fiberToSpecResidueField (genericPoint S)))
    (hconn : GeometricallyConnected (f.fiberToSpecResidueField (genericPoint S))) :
    {s : S | ¬ (Smooth (f.fiberToSpecResidueField s) ∧
      GeometricallyConnected (f.fiberToSpecResidueField s))}.Finite := by
  let i := S.nilradical.subschemeι
  let g := pullback.snd f i
  have : IsLocallyNoetherian S.nilradical.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hi : IsHomeomorph i := IsUniversalHomeomorphism.isHomeomorph i
  have : IrreducibleSpace S.nilradical.subscheme := hi.homeomorph.symm.surjective.irreducibleSpace
    hi.homeomorph.symm.continuous
  obtain ⟨U, hU, _⟩ := g.exists_dense_open_flat
  let j : U.toScheme ⟶ S := U.ι ≫ i
  have hj : Topology.IsOpenEmbedding j := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact hi.isOpenEmbedding.comp U.ι.isOpenEmbedding
  -- The fibres of `f` over the image of `U` are those of the flat morphism `g ∣_ U`.
  have key (t : U.toScheme) : (Smooth ((g ∣_ U).fiberToSpecResidueField t) ∧
      GeometricallyConnected ((g ∣_ U).fiberToSpecResidueField t)) ↔
      Smooth (f.fiberToSpecResidueField (j t)) ∧
        GeometricallyConnected (f.fiberToSpecResidueField (j t)) := by
    have h : IsPullback _ (g ∣_ U) f j :=
      (isPullback_morphismRestrict g U).flip.paste_horiz (.of_hasPullback f i)
    refine and_congr ?_ (fiberToSpecResidueField_iff_of_isPullback @GeometricallyConnected h t)
    have : Surjective (Spec.map (j.residueFieldMap t)) := ⟨Function.surjective_to_subsingleton _⟩
    exact MorphismProperty.iff_of_isPullback (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (isPullback_fiberToSpecResidueField_of_isPullback h t).flip
      ⟨⟨this, inferInstance⟩, inferInstance⟩
  have hgen : genericPoint S.nilradical.subscheme ∈ U :=
    ((genericPoint_spec _).mem_open_set_iff U.isOpen).2 (by simpa using hU.nonempty)
  have hjgen : j ⟨_, hgen⟩ = genericPoint S := i.genericPoint_eq_of_isDominant
  refine (Scheme.finite_of_isClosed_of_genericPoint_notMem hS (hj.isOpenMap _
    (g ∣_ U).isOpen_setOf_smooth_and_geometricallyConnected_fiberToSpecResidueField).isClosed_compl
    fun h ↦ h ⟨⟨_, hgen⟩, (key _).2 (hjgen ▸ ⟨hsmooth, hconn⟩), hjgen⟩).subset ?_
  rintro _ hs ⟨t, ht, rfl⟩
  exact hs ((key t).1 ht)

end Scheme.Hom

end AlgebraicGeometry
