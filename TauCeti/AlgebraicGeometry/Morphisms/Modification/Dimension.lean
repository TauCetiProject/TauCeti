/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Dimension
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.LocalRing.Spectrum
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Modifications do not raise dimension

A modification from a reduced scheme to an integral scheme is birational, so its source is
integral and its function fields are isomorphic, and the dimension inequality for generically
algebraic morphisms of finite type applies to it
(`AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isAlgebraic`). An arbitrary
modification of an integral scheme is reduced to this case by passing to the underlying reduced
scheme of its source. Hence, for a modification of an integral locally Noetherian scheme, the
codimension of a point is at most that of its image
(`AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isModification`), and a modification
of an integral locally Noetherian scheme of dimension at most `d` has dimension at most `d`
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`). For instance a normal
modification of a two-dimensional regular local ring is a surface, to which Zariski's domination by
point blowups applies.

Over a Noetherian local domain `A` of positive dimension, the closed fibre of a modification
`X ⟶ Spec A` is a proper closed subset of the irreducible scheme `X`: it misses the preimage of
the punctured spectrum, which is a nonempty open since a modification is dominant. So the closed
fibre has dimension below that of `A`
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_fiber_closedPoint_lt`); for
`dim A = 2` it has dimension at most one.

## Main results

* `AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isModification`: a modification of an
  integral locally Noetherian scheme does not lower the codimension of points.
* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`: the source of a modification
  of an integral locally Noetherian scheme has dimension at most that of the target.
* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_fiber_closedPoint_lt`: the closed
  fibre of a modification of a Noetherian local domain of positive dimension has smaller
  dimension than the domain.
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- **A modification does not lower the codimension of points.** The codimension of a point in the
source of a modification of an integral locally Noetherian scheme is at most that of its image. -/
theorem coheight_le_coheight_apply_of_isModification {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsModification f] (x : X) : coheight x ≤ coheight (f x) := by
  -- Codimension is topological, so `X` may be replaced by its underlying reduced scheme.
  let j := X.nilradical.subschemeι
  have hj : IsHomeomorph j := IsUniversalHomeomorphism.isHomeomorph j
  have : Surjective j := ⟨hj.surjective⟩
  have := IsModification.comp_of_isClosedImmersion j f
  have := (IsModification.birational (j ≫ f)).irreducibleSpace
  have : IsIntegral X.nilradical.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨x, rfl⟩ := hj.surjective x
  rw [hj.isOpenEmbedding.coheight_eq j]
  exact (j ≫ f).coheight_le_coheight_apply_of_isAlgebraic
    (j ≫ f).isAlgebraic_functionField_of_isIso x

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **A modification does not raise dimension.** The source of a modification of an integral locally
Noetherian scheme has dimension at most that of the target. -/
theorem topologicalKrullDim_le [IsIntegral Y] [IsLocallyNoetherian Y] [IsModification f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  exact iSup_le fun x ↦
    (WithBot.coe_le_coe.mpr (f.coheight_le_coheight_apply_of_isModification x)).trans
      (TauCeti.coheight_le_topologicalKrullDim (f x))

/-- **The closed fibre of a modification has smaller dimension.** Let `A` be a Noetherian local
domain of positive dimension and `p : X ⟶ Spec A` a modification. Then the
fibre of `p` over the closed point has dimension below that of `A`. -/
theorem topologicalKrullDim_fiber_closedPoint_lt {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] (p : X ⟶ Spec (.of A)) [IsModification p]
    (hA : 0 < ringKrullDim A) :
    topologicalKrullDim (p.fiber (IsLocalRing.closedPoint A)) < ringKrullDim A := by
  have := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p
  have := Scheme.Birational.irreducibleSpace (birational p)
  have hc := (IsLocalRing.isClosed_singleton_closedPoint A).isOpen_compl
  -- The punctured spectrum is nonempty, since `A` has positive dimension.
  have hne : ({IsLocalRing.closedPoint A}ᶜ : Set (Spec (.of A))).Nonempty :=
    (TauCeti.IsLocalRing.dense_compl_singleton_closedPoint_iff.mpr hA).nonempty
  -- Its preimage is a nonempty, hence dense, open of the irreducible scheme `X`, and the closed
  -- fibre is the complement.
  obtain ⟨x, hx⟩ := p.denseRange.exists_mem_open hc hne
  have : Nonempty X := ⟨x⟩
  have hU : IsOpen (p ⁻¹' {IsLocalRing.closedPoint A})ᶜ :=
    ((IsLocalRing.isClosed_singleton_closedPoint A).preimage p.continuous).isOpen_compl
  have hX : topologicalKrullDim X ≤ ringKrullDim A :=
    (topologicalKrullDim_le p).trans_eq (topologicalKrullDim_Spec (.of A))
  have h := hU.topologicalKrullDim_compl_lt (hU.dense ⟨x, hx⟩)
    (ne_top_of_le_ne_top ringKrullDim_ne_top hX)
  rw [compl_compl] at h
  exact ((p.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq).trans_lt (h.trans_le hX)

end TauCeti.AlgebraicGeometry.IsModification
