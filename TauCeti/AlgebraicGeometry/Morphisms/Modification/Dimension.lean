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
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.LocalRing.Spectrum
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Modifications do not raise dimension

A modification from a reduced scheme to an integral scheme is birational, so its source is
integral and its function fields are isomorphic, and the dimension inequality for generically
algebraic morphisms of finite type applies to it
(`AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isAlgebraic`). Hence a modification
from a reduced scheme to an integral locally Noetherian scheme of dimension at most `d` has
dimension at most `d` (`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`). For
instance a normal modification of a two-dimensional regular local ring is a surface, to which
Zariski's domination by point blowups applies.

Over a Noetherian local domain `A` of positive dimension, the closed fibre of a modification
`X ⟶ Spec A` is a proper closed subset of the irreducible scheme `X`: it misses the preimage of
the punctured spectrum, which is a nonempty open since a modification is dominant. So the closed
fibre has dimension below that of `A`
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_fiber_closedPoint_lt`); for
`dim A = 2` it has dimension at most one.

Between schemes locally of finite type over a field, with irreducible target, a modification
preserves the dimension
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_eq_of_locallyOfFiniteType`): a
nonempty open of either scheme has the dimension of the whole.

## Main results

* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_eq_of_locallyOfFiniteType`: over a
  field, the source of a modification has the dimension of the target.
* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`: the source of a modification
  has dimension at most that of the target.
* `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_fiber_closedPoint_lt`: the closed
  fibre of a modification of a Noetherian local domain of positive dimension has smaller
  dimension than the domain.
-/

public section

open CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **A modification does not raise dimension.** The source of a modification from a reduced
scheme to an integral locally Noetherian scheme has dimension at most that of the target. -/
theorem topologicalKrullDim_le [IsReduced X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsModification f] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  have := Scheme.Birational.irreducibleSpace (birational f)
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  f.topologicalKrullDim_le_of_isAlgebraic f.isAlgebraic_functionField_of_isIso

/-- **A modification preserves dimension over a field.** The source of a modification of an
irreducible scheme locally of finite type over a field has the dimension of the target. -/
theorem topologicalKrullDim_eq_of_locallyOfFiniteType {K : Type u} [Field K] [IrreducibleSpace Y]
    [IsModification f] (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  obtain ⟨U, hU, hpre, _⟩ := exists_isIso_morphismRestrict (f := f)
  have := Scheme.Birational.irreducibleSpace (birational f)
  have : Nonempty U := hU.nonempty.to_subtype
  have : Nonempty (f ⁻¹ᵁ U) := hpre.nonempty.to_subtype
  rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (f ≫ g)
      (f ⁻¹ᵁ U).ι.isOpenEmbedding,
    ← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType g U.ι.isOpenEmbedding]
  exact (f ∣_ U).homeomorph.isHomeomorph.topologicalKrullDim_eq

/-- **The closed fibre of a modification has smaller dimension.** Let `A` be a Noetherian local
domain of positive dimension and `p : X ⟶ Spec A` a modification from a reduced scheme. Then the
fibre of `p` over the closed point has dimension below that of `A`. -/
theorem topologicalKrullDim_fiber_closedPoint_lt {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsReduced X] (p : X ⟶ Spec (.of A)) [IsModification p]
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
