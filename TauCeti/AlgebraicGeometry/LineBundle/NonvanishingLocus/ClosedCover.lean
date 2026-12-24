/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Triviality
import TauCeti.Topology.LocallyFinite.ClosedCover

/-!
# Nonvanishing of sections on closed covers

If the restriction of a global section to each member of a locally finite closed cover
vanishes everywhere or nowhere, then the nonvanishing locus is closed. On a reduced
preconnected scheme a nonzero such section therefore generates the line bundle.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
  (L : InvertibleSheaf X)

/-- If each member of a locally finite closed cover lies entirely inside or outside
the nonvanishing locus, the locus is closed. -/
theorem isClosed_nonvanishingLocus_of_cover
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i)) (s : Γ(L.obj, ⊤))
    (hs : ∀ i, f i ⁻¹ᵁ L.obj.nonvanishingLocus s = ⊥ ∨
      f i ⁻¹ᵁ L.obj.nonvanishingLocus s = ⊤) :
    IsClosed (L.obj.nonvanishingLocus s : Set X) := by
  apply hl.isClosed_of_forall_subset_or_disjoint hc
  · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hcover x)
  intro i
  rcases hs i with h | h
  · right
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hy
    exact (show y ∉ (⊥ : (Y i).Opens) by simp) (h.le hy)
  · left
    rintro _ ⟨y, rfl⟩
    exact h.ge (Opens.mem_top y)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
