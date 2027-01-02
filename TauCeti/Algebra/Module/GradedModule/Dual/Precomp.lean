/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
import TauCeti.Algebra.DirectSum.Supported
import TauCeti.Algebra.Module.Injective.Hom

/-!
# Precomposition on finite sums of homogeneous maps

Precomposition with a homogeneous map preserves finite degree support. Conversely, if a
finitely supported map factors through a homogeneous map, projecting onto the translated
support gives a finitely supported factor. For maps into an injective module the only other
obstruction to such a factorization is the kernel inclusion.

Adapted from the unpublished `RestrictedDualExact.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public section

open TauCeti

namespace LinearMap.IsHomogeneous

universe v

variable {R M N ι : Type*} {V : Type v} [DecidableEq ι] [AddGroup ι]
    [AddCommMonoid M] [AddCommMonoid N] {r : ι}

section Semiring

variable [CommSemiring R] [AddCommMonoid V] [Module R M] [Module R N] [Module R V]
    {G : InternalGrading R M ι} {H : InternalGrading R N ι} {T : M →ₗ[R] N}

/-- Precomposition by a homogeneous map preserves finite degree support. -/
theorem comp_mem_range_coeLinearMap_homPiece (hT : T.IsHomogeneous G.piece H.piece r)
    {φ : N →ₗ[R] V} (hφ : φ ∈ range (DirectSum.coeLinearMap (H.homPiece V))) :
    φ.comp T ∈ range (DirectSum.coeLinearMap (G.homPiece V)) := by
  obtain ⟨s, hs⟩ := (H.mem_range_coeLinearMap_homPiece_iff V φ).mp hφ
  refine (G.mem_range_coeLinearMap_homPiece_iff V _).mpr ⟨s.image (· - r), ?_⟩
  intro q x hx hq
  exact hs (q + r) _ (hT.map_mem hx) fun h ↦
    hq (Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right q r⟩)

/-- A finite sum of homogeneous maps factors through a homogeneous map by a finite sum
exactly when it factors through the underlying linear map. -/
theorem exists_mem_range_coeLinearMap_homPiece_comp_eq_iff (hT : T.IsHomogeneous G.piece H.piece r)
    {a : M →ₗ[R] V} (ha : a ∈ range (DirectSum.coeLinearMap (G.homPiece V))) :
    (∃ b ∈ range (DirectSum.coeLinearMap (H.homPiece V)), b.comp T = a) ↔
      ∃ b : N →ₗ[R] V, b.comp T = a := by
  refine ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨s, hs⟩ := (G.mem_range_coeLinearMap_homPiece_iff V a).mp ha
  let t := s.image (· + r)
  let π := DirectSum.supportedProj H.piece (t : Set ι)
  refine ⟨b.comp π, (H.mem_range_coeLinearMap_homPiece_iff V _).mpr ⟨t, ?_⟩, ?_⟩
  · intro j x hx hj
    have hπ : π x = 0 := DirectSum.supportedProj_of_notMem hx hj
    rw [comp_apply, hπ, map_zero]
  · apply G.linearMap_ext
    intro q x hx
    by_cases hq : q + r ∈ t
    · have hπ : π (T x) = T x := DirectSum.supportedProj_of_mem (hT.map_mem hx) hq
      exact (congrArg b hπ).trans (LinearMap.congr_fun hb x)
    · have hπ : π (T x) = 0 := DirectSum.supportedProj_of_notMem (hT.map_mem hx) hq
      have hn : q ∉ s := fun h ↦ hq (Finset.mem_image_of_mem _ h)
      exact (congrArg b hπ).trans (b.map_zero.trans (hs q x hx hn).symm)

end Semiring

/-- A map into an injective module factors through a homogeneous map by a finite sum of
homogeneous maps exactly when it has finite degree support and kills the kernel. -/
theorem exists_mem_range_coeLinearMap_homPiece_comp_eq_iff_mem_and_ker_le
    [CommRing R] [AddCommGroup V] [Module R M] [Module R N] [Module R V]
    [Small.{v} R] [Module.Injective R V] {G : InternalGrading R M ι} {H : InternalGrading R N ι}
    {T : M →ₗ[R] N} (hT : T.IsHomogeneous G.piece H.piece r) (a : M →ₗ[R] V) :
    (∃ b ∈ range (DirectSum.coeLinearMap (H.homPiece V)), b.comp T = a) ↔
      a ∈ range (DirectSum.coeLinearMap (G.homPiece V)) ∧ ker T ≤ ker a := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨hT.comp_mem_range_coeLinearMap_homPiece hb, ker_le_ker_comp T b⟩
  · rintro ⟨ha, hk⟩
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
    let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
    exact (hT.exists_mem_range_coeLinearMap_homPiece_comp_eq_iff ha).mpr
      ((LinearMap.exists_comp_eq_iff_ker_le T a).mpr hk)

end LinearMap.IsHomogeneous
