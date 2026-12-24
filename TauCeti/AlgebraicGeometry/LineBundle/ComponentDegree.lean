/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.ClosedCover
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Line bundles of nonpositive degree on a cover by curves

A global section is either identically zero or nowhere vanishing on each covering curve.
The nonvanishing locus is therefore closed as well as open. This applies to reducible
curves and to covers by the components of a normalization.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
  (L : InvertibleSheaf X)

/-- The pullback section of a line bundle has the inverse image as its nonvanishing locus.
It is nonzero whenever the pullback section of the underlying module is nonzero. -/
theorem exists_nonvanishingLocus_eq_preimage {Z : Scheme.{u}} (g : Z ⟶ X) (s : Γ(L.obj, ⊤)) :
    ∃ t : Γ(((pullback g).obj L).obj, ⊤),
      ((pullback g).obj L).obj.nonvanishingLocus t = g ⁻¹ᵁ L.obj.nonvanishingLocus s ∧
        (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s ≠ 0 → t ≠ 0) := by
  let c := (eqToIso (pullback_obj_obj g L)).symm
  refine ⟨c.hom.app ⊤ (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s), ?_, ?_⟩
  · rw [Scheme.Modules.nonvanishingLocus_hom_app c,
      Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_top]
  · intro h he
    exact h ((ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).injective
      (he.trans (map_zero _).symm))

variable (k : Type u) [Field k]
  [∀ i, (Y i).Over (Spec (.of k))] [∀ i, IsIntegral (Y i)]
  [∀ i, IsProper (Y i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (Y i ↘ Spec (.of k))]

/-- A nonzero global section is nowhere zero on a reduced preconnected scheme
covered by proper integral curves on which it has nonpositive degree. The morphisms need
only have closed images forming a locally finite cover. -/
theorem nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos
    [PreconnectedSpace X] [IsReduced X]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((pullback (f i)).obj L).eulerDegree k ≤ 0)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) : L.obj.nonvanishingLocus s = ⊤ := by
  refine L.nonvanishingLocus_eq_top_of_isClosed s hs
    (L.isClosed_nonvanishingLocus_of_cover f hc hl hcover s fun i ↦ ?_)
  obtain ⟨t, ht, _⟩ := L.exists_nonvanishingLocus_eq_preimage (f i) s
  rw [← ht]
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k
    ((relativeDimensionLE_iff_of_field (Y i ↘ Spec (.of k))).mp inferInstance)
  exact ((pullback (f i)).obj L).nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_nonpos k
    (hd i) t

/-- A nonzero global section trivializes a line bundle on a reduced preconnected scheme
covered by proper integral curves on which it has nonpositive degree. The morphisms need
only have closed images forming a locally finite cover. -/
theorem mk_eq_one_of_ne_zero_of_eulerDegree_pullback_nonpos
    [PreconnectedSpace X] [IsReduced X]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((pullback (f i)).obj L).eulerDegree k ≤ 0)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) : LineBundleClass.mk L = 1 := by
  apply LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s
  exact (L.nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos f k hc hl hcover hd s hs).ge

/-- Let a reduced preconnected scheme be covered by proper integral curves with closed,
locally finite images. A nontrivial line bundle of nonpositive degree on each of these
curves has no nonzero global sections. -/
theorem subsingleton_of_eulerDegree_pullback_nonpos_of_ne_one
    [PreconnectedSpace X] [IsReduced X]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((pullback (f i)).obj L).eulerDegree k ≤ 0)
    (hne : LineBundleClass.mk L ≠ 1) : Subsingleton Γ(L.obj, ⊤) :=
  (subsingleton_iff_forall_eq 0).mpr fun s ↦ by
    by_contra hs
    exact hne (L.mk_eq_one_of_ne_zero_of_eulerDegree_pullback_nonpos f k hc hl hcover hd s hs)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
