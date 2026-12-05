/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.AlgebraicGeometry.Artinian
import TauCeti.Topology.KrullDimension.Basic

/-!
# Ideal sheaves with finite colength at every stalk

On a locally Noetherian scheme, an ideal sheaf whose stalk quotients have finite length cuts out
a locally Artinian closed subscheme. Its support consists of closed points, and if the support is
quasi-compact it is finite. These criteria turn local colength bounds into finiteness of the
centres needed for successive point blowups.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Finite colength at every point of the support makes the closed subscheme locally Artinian. -/
theorem isLocallyArtinian_subscheme_of_length_stalkIdeal_lt_top
    [IsLocallyNoetherian X]
    (h : ∀ x ∈ I.support,
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x) < ⊤) :
    IsLocallyArtinian I.subscheme := by
  have := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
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
