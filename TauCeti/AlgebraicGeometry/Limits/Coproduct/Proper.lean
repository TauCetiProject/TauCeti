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
# Proper morphisms from coproducts

A family of universally closed (respectively proper) morphisms to a scheme with locally
finite images induces a universally closed (respectively proper) map from the coproduct.
In particular one can construct a proper morphism one component at a time.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace TauCeti.AlgebraicGeometry

variable {ι : Type v} {X : ι → Scheme.{u}} {Y : Scheme.{u}}

/-- A family of universally closed morphisms with locally finite images induces a
universally closed morphism from the coproduct. -/
theorem universallyClosed_sigmaDesc_of_locallyFinite [Small.{u} ι] (f : ∀ i, X i ⟶ Y)
    [∀ i, UniversallyClosed (f i)] (hlf : LocallyFinite fun i ↦ Set.range (f i)) :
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
      -- `p i` is the first projection of this pullback.
      change p i t = x at ht
      exact ⟨i, t, ht.symm ▸ hx, congrArg g ht⟩
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨_, ht, rfl⟩
  rw [he]
  refine LocallyFinite.isClosed_iUnion ((hlf.preimage_continuous b.continuous).subset ?_)
    (fun i ↦ hc i _ (hS.preimage (p i).continuous))
  rintro i _ ⟨x, _, rfl⟩
  refine ⟨pullback.snd a (Sigma.ι X i) x, ?_⟩
  have he := (IsPullback.of_hasPullback a (Sigma.ι X i)).paste_horiz h
  simpa only [Category.assoc, Sigma.ι_comp_desc, Scheme.Hom.comp_apply] using
    (congrArg (fun u ↦ (u : _ ⟶ Y) x) he.w).symm

/-- A family of proper morphisms with locally finite images induces a proper map
from the coproduct. -/
theorem isProper_sigmaDesc_of_locallyFinite [Small.{u} ι] (f : ∀ i, X i ⟶ Y)
    [∀ i, IsProper (f i)]
    (hlf : LocallyFinite fun i ↦ Set.range (f i)) : IsProper (Sigma.desc f) := by
  have := universallyClosed_sigmaDesc_of_locallyFinite f hlf
  have : LocallyOfFiniteType (Sigma.desc f) :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance
  exact ⟨⟩

instance universallyClosed_sigmaDesc [Finite ι] (f : ∀ i, X i ⟶ Y)
    [∀ i, UniversallyClosed (f i)] : UniversallyClosed (Sigma.desc f) :=
  universallyClosed_sigmaDesc_of_locallyFinite f (locallyFinite_of_finite _)

instance isProper_sigmaDesc [Finite ι] (f : ∀ i, X i ⟶ Y) [∀ i, IsProper (f i)] :
    IsProper (Sigma.desc f) :=
  isProper_sigmaDesc_of_locallyFinite f (locallyFinite_of_finite _)

end TauCeti.AlgebraicGeometry
