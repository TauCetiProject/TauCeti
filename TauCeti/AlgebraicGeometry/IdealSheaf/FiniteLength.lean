/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.AlgebraicGeometry.Artinian
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Quotient
import TauCeti.Topology.KrullDimension.Basic

/-!
# Ideal sheaves with finite colength at every stalk

An ideal sheaf whose stalk quotients have finite length and whose closed subscheme is locally
Noetherian cuts out a locally Artinian closed subscheme. Its support consists of closed points,
and if the support is quasi-compact it is finite. These criteria turn local colength bounds into
finiteness of the centres needed for successive point blowups.

Conversely, on a locally Noetherian scheme, an ideal sheaf whose support is a finite set of closed
points has finite colength at every point: near each point of the support it is cosupported at
that point alone, so its stalk there contains a power of the maximal ideal.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Finite colength at every point of the support makes the closed subscheme locally Artinian. -/
theorem isLocallyArtinian_subscheme_of_length_stalkIdeal_lt_top
    [IsLocallyNoetherian I.subscheme]
    (h : ∀ x ∈ I.support,
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x) < ⊤) :
    IsLocallyArtinian I.subscheme := by
  apply IsLocallyArtinian.of_topologicalKrullDim_le_zero
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun z ↦ ?_
  have hz : I.subschemeι z ∈ I.support := by
    rw [← SetLike.mem_coe, ← I.range_subschemeι]
    exact Set.mem_range_self z
  have hlen : Module.length (I.subscheme.presheaf.stalk z)
      (I.subscheme.presheaf.stalk z) < ⊤ := by
    rw [I.subschemeι.length_stalk_of_isClosedImmersion, I.ker_subschemeι]
    exact h _ hz
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp hlen.ne)).2
  rw [← ringKrullDim_stalk_eq_coheight]
  exact Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 _)

/-- Points of a locally Artinian closed subscheme are closed in the ambient scheme. -/
theorem isClosed_singleton_of_isLocallyArtinian [IsLocallyArtinian I.subscheme]
    {x : X} (hx : x ∈ I.support) : IsClosed ({x} : Set X) := by
  obtain ⟨z, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  simpa only [Set.image_singleton] using
    I.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := z))

/-- **A finite support of closed points gives finite colength.** If the support of an ideal sheaf
on a locally Noetherian scheme is a finite set of closed points, every stalk quotient of the ideal
sheaf has finite length. -/
theorem length_stalkIdeal_lt_top_of_finite_support [IsLocallyNoetherian X]
    (hfin : (I.support : Set X).Finite) (hcl : ∀ x ∈ I.support, IsClosed ({x} : Set X)) (x : X) :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x) < ⊤ := by
  -- On the complement `U` of the other points of the support, `I` is cosupported at `x` alone.
  have hC : IsClosed ((I.support : Set X) \ {x}) := by
    rw [← Set.biUnion_of_singleton ((I.support : Set X) \ {x})]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun y hy ↦ hcl y hy.1
  obtain ⟨U, hU⟩ : ∃ U : X.Opens, (U : Set X) = ((I.support : Set X) \ {x})ᶜ :=
    ⟨⟨_, hC.isOpen_compl⟩, rfl⟩
  obtain ⟨x', rfl⟩ : x ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, hU]
    exact fun h ↦ h.2 rfl
  have hJ : ((I.comap U.ι).support : Set U) ⊆ {x'} := fun y hy ↦ by
    rw [support_comap] at hy
    have hyU : U.ι y ∈ (U : Set X) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨y, rfl⟩
    rw [hU] at hyU
    exact U.ι.isOpenEmbedding.injective (by_contra fun h ↦ hyU ⟨hy, h⟩)
  obtain ⟨n, hn⟩ :=
    (I.comap U.ι).exists_maximalIdeal_pow_le_stalkIdeal_of_support_subset_singleton hJ
  -- The stalk of `I` at `x` is carried isomorphically to the stalk of its restriction to `U`.
  rw [stalkIdeal_comap, ← asIso_hom (U.ι.stalkMap x'),
    ← Iso.commRingCatIsoToRingEquiv_toRingHom] at hn
  rw [← Ideal.length_quotient_map_ringEquiv _ (asIso (U.ι.stalkMap x')).commRingCatIsoToRingEquiv]
  exact (TauCeti.length_quotient_anti hn).trans_lt (Module.length_ne_top_iff.mpr
    (TauCeti.isFiniteLength_quotient_maximalIdeal_pow n)).lt_top

/-- A locally Artinian closed subscheme with quasi-compact support has finite support. -/
theorem finite_support_of_isLocallyArtinian [IsLocallyArtinian I.subscheme]
    (hc : IsCompact (I.support : Set X)) :
    (I.support : Set X).Finite := by
  have : CompactSpace I.subscheme := isCompact_univ_iff.mp
    (I.subschemeι.isClosedEmbedding.isEmbedding.isCompact_iff.mpr (by
      simpa only [Set.image_univ, I.range_subschemeι] using hc))
  have : IsArtinianScheme I.subscheme := ⟨⟩
  rw [← I.range_subschemeι]
  exact Set.finite_range I.subschemeι

end AlgebraicGeometry.Scheme.IdealSheafData
