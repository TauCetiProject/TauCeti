/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic

/-!
# Proper morphisms from finite coproducts

Universal closedness follows by expressing each image after base change as a finite union of
closed images. Separatedness and local finite type then give properness.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace TauCeti.AlgebraicGeometry

variable {ι : Type v} [Small.{u} ι] [Finite ι] {X : ι → Scheme.{u}} {Y : Scheme.{u}}

/-- A finite family of universally closed morphisms with common target induces a
universally closed morphism from the coproduct. -/
instance universallyClosed_sigmaDesc (f : ∀ i, X i ⟶ Y) [∀ i, UniversallyClosed (f i)] :
    UniversallyClosed (Sigma.desc f) := by
  constructor
  intro X' Y' a b g h
  let p := fun i ↦ pullback.fst a (Sigma.ι X i)
  have hc (i : ι) : IsClosedMap (p i ≫ g) := by
    have hu : UniversallyClosed (Sigma.ι X i ≫ Sigma.desc f) := by
      rw [Sigma.ι_comp_desc]
      infer_instance
    exact hu.universally_isClosedMap _ _ _
      ((IsPullback.of_hasPullback a (Sigma.ι X i)).paste_horiz h)
  intro S hS
  -- The base changes of the summands cover the new source.
  have he : g '' S = ⋃ i, (p i ≫ g) '' (p i ⁻¹' S) := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, z, hz⟩ := sigmaι_jointly_surjective X (a x)
      obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback x z hz.symm
      change p i t = x at ht
      exact ⟨i, t, ht.symm ▸ hx, congrArg g ht⟩
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨_, ht, rfl⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i ↦ hc i _ (hS.preimage (p i).continuous)

/-- A finite coproduct of proper schemes over a base is proper over that base. -/
instance isProper_sigmaDesc (f : ∀ i, X i ⟶ Y) [∀ i, IsProper (f i)] : IsProper (Sigma.desc f) := by
  have : LocallyOfFiniteType (Sigma.desc f) :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance
  exact ⟨⟩

end TauCeti.AlgebraicGeometry
