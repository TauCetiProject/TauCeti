/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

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
  let U := (L.obj.nonvanishingLocus s : Set X)
  have he : U = ⋃ i, Set.range (f i) ∩ U := by
    ext x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨fun hx ↦ Set.mem_iUnion.mpr ⟨i, hi, hx⟩, fun hx ↦
      (Set.mem_iUnion.mp hx).elim fun _ h ↦ h.2⟩
  change IsClosed U
  rw [he]
  refine (hl.subset fun _ ↦ Set.inter_subset_left).isClosed_iUnion fun i ↦ ?_
  rcases hs i with h | h
  · have hd : Disjoint (Set.range (f i)) U := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, rfl⟩ hy
      exact (show y ∉ (⊥ : (Y i).Opens) by simp) (h.le hy)
    rw [Set.disjoint_iff_inter_eq_empty.mp hd]
    exact isClosed_empty
  · have ht : Set.range (f i) ⊆ U := by
      rintro _ ⟨y, rfl⟩
      exact h.ge (Opens.mem_top y)
    rw [Set.inter_eq_left.mpr ht]
    exact hc i

/-- A nonzero section on a reduced preconnected scheme is nowhere vanishing
if its nonvanishing locus is closed. -/
theorem nonvanishingLocus_eq_top_of_isClosed [PreconnectedSpace X] [IsReduced X]
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) (hc : IsClosed (L.obj.nonvanishingLocus s : Set X)) :
    L.obj.nonvanishingLocus s = ⊤ := by
  have hn : (L.obj.nonvanishingLocus s : Set X).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    exact fun h ↦ hs ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).mp (SetLike.coe_injective h))
  exact SetLike.coe_injective (IsClopen.eq_univ ⟨hc, (L.obj.nonvanishingLocus s).isOpen⟩ hn)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
