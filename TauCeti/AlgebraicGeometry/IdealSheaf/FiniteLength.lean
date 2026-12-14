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

Conversely, on a locally Noetherian scheme, an ideal sheaf whose support consists of closed points
has finite colength at every point: its closed subscheme is then discrete, so near each point of
the support the ideal sheaf is cosupported at that point alone, and its stalk there contains a
power of the maximal ideal. At a point of positive local dimension, finite colength makes the
order of the stalk ideal a positive natural number.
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

/-- Finite colength at every point of the support makes these points closed. -/
theorem isClosed_singleton_of_length_stalkIdeal_lt_top
    (h : ∀ x ∈ I.support,
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x) < ⊤)
    {x : X} (hx : x ∈ I.support) : IsClosed ({x} : Set X) := by
  have hdim (z : I.subscheme) : Order.coheight z ≤ (0 : ℕ) := by
    have hz : I.subschemeι z ∈ I.support := by
      rw [← SetLike.mem_coe, ← I.range_subschemeι]
      exact Set.mem_range_self z
    have hlen : Module.length (I.subscheme.presheaf.stalk z)
        (I.subscheme.presheaf.stalk z) < ⊤ := by
      rw [I.subschemeι.length_stalk_of_isClosedImmersion, I.ker_subschemeι]
      exact h _ hz
    have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp hlen.ne)).2
    have hzero := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0
      (I.subscheme.presheaf.stalk z))
    rw [ringKrullDim_stalk_eq_coheight] at hzero
    exact_mod_cast hzero
  obtain ⟨z, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  have hclosed := TauCeti.isClosed_singleton_of_forall_coheight_le_of_coheight_eq
    hdim (le_antisymm (hdim z) zero_le)
  simpa only [Set.image_singleton] using
    I.subschemeι.isClosedEmbedding.isClosedMap _ hclosed

/-- **The order at a point of finite colength.** At a point of the support where the ideal sheaf
has finite colength and the Noetherian local ring has positive dimension, the order of the ideal
sheaf is a positive natural number `r`: the stalk ideal lies in `𝔪ʳ` but not in `𝔪ʳ⁺¹`. -/
theorem exists_le_maximalIdeal_pow_not_le_succ_of_length_stalkIdeal_lt_top {x : X}
    [IsNoetherianRing (X.presheaf.stalk x)] (hx : x ∈ I.support)
    (h : Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x) < ⊤)
    (hdim : 0 < ringKrullDim (X.presheaf.stalk x)) :
    ∃ r : ℕ, r ≠ 0 ∧ I.stalkIdeal x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ r ∧
      ¬ I.stalkIdeal x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (r + 1) := by
  -- A zero stalk ideal would leave the whole local ring, of infinite length, as the quotient.
  have hne : I.stalkIdeal x ≠ ⊥ := fun h0 ↦ by
    rw [(Submodule.quotEquivOfEqBot _ h0).length_eq,
      TauCeti.length_self_eq_top_of_ringKrullDim_pos hdim] at h
    exact lt_irrefl _ h
  have htop : I.stalkOrder x ≠ ⊤ := by
    rwa [stalkOrder_def, Ne, Ideal.localOrder_eq_top_iff_eq_bot]
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
  have h1 := (I.one_le_stalkOrder_iff x).mpr hx
  refine ⟨r, ?_, (I.natCast_le_stalkOrder_iff x r).mp hr.le, fun hle ↦ ?_⟩
  · rintro rfl
    simp [← hr] at h1
  · have := (I.natCast_le_stalkOrder_iff x (r + 1)).mpr hle
    rw [← hr, Nat.cast_le] at this
    omega

/-- **Closed points in the support give finite colength.** If every point of the support of an
ideal sheaf on a locally Noetherian scheme is closed, every stalk quotient of the ideal sheaf has
finite length. -/
theorem length_stalkIdeal_lt_top_of_forall_isClosed_singleton [IsLocallyNoetherian X]
    (hcl : ∀ x ∈ I.support, IsClosed ({x} : Set X)) (x : X) :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x) < ⊤ := by
  -- The closed subscheme is locally Noetherian with closed points, so it is discrete, and the
  -- other points of the support form a closed set.
  have := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : T1Space I.subscheme := ⟨fun z ↦ by
    simpa only [← Set.image_singleton,
      Set.preimage_image_eq _ I.subschemeι.isClosedEmbedding.injective] using
      (hcl _ (I.range_subschemeι ▸ Set.mem_range_self z :)).preimage I.subschemeι.continuous⟩
  have : IsLocallyArtinian I.subscheme := .of_topologicalKrullDim_le_zero <|
    TauCeti.topologicalKrullDim_le_of_forall_coheight_le fun z ↦
      (Order.coheight_eq_zero.mpr fun _ hb ↦ (Specializes.eq hb).le).le
  have hC : IsClosed ((I.support : Set X) \ {x}) := by
    rw [← I.range_subschemeι, ← Set.image_compl_preimage]
    exact I.subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)
  -- On the complement `U` of the other points of the support, `I` is cosupported at `x` alone.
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
