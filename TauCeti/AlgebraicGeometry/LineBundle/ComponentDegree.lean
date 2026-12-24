/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Triviality

/-!
# Line bundles of nonpositive degree on a cover by curves

Suppose proper integral curves cover the scheme, their images are closed,
and the bundle pulls back to degree at most zero on each curve.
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

variable (k : Type u) [Field k]
  [∀ i, (Y i).Over (Spec (.of k))] [∀ i, IsIntegral (Y i)]
  [∀ i, IsProper (Y i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (Y i ↘ Spec (.of k))]

/-- A nonzero global section is nowhere zero on a reduced preconnected scheme
covered by proper integral curves on which the line bundle has nonpositive degree. The morphisms
need only have closed images forming a cover. -/
theorem nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos
    [PreconnectedSpace X] [IsReduced X]
    (hc : ∀ i, IsClosed (Set.range (f i)))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((pullback (f i)).obj L).eulerDegree k ≤ 0)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) : L.obj.nonvanishingLocus s = ⊤ := by
  have : QuasiCompact (L.obj.nonvanishingLocus s).ι := by
    rw [quasiCompact_iff]
    intro V hV hVc
    rw [(L.obj.nonvanishingLocus s).ι.isOpenEmbedding.isInducing.isCompact_iff,
      Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    let W : X.Opens := ⟨V, hV⟩
    have h := Scheme.Modules.isCompact_nonvanishingLocus (U := W) hVc
      (L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s)
    rw [Scheme.Modules.nonvanishingLocus_map] at h
    exact h
  refine L.nonvanishingLocus_eq_top_of_isClosed s hs
    (Scheme.Opens.isClosed_of_preimage_eq_bot_or_top f hc hcover
      (L.obj.nonvanishingLocus s) fun i ↦ ?_)
  rw [← (f i).nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) s]
  -- pullback_obj_obj holds by rfl. Rewriting the module alone would leave the dependent
  -- section in the old module, so we use the definitional equality here.
  exact ((pullback (f i)).obj L).nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_nonpos k
    (hd i) ((f i).pullbackSectionsLE L.obj ⊤ ⊤ (f i).preimage_top.ge s)

/-- A nonzero global section trivializes a line bundle on a reduced preconnected scheme
covered by proper integral curves on which the line bundle has nonpositive degree. The morphisms
need only have closed images forming a cover. -/
theorem mk_eq_one_of_ne_zero_of_eulerDegree_pullback_nonpos
    [PreconnectedSpace X] [IsReduced X]
    (hc : ∀ i, IsClosed (Set.range (f i)))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((pullback (f i)).obj L).eulerDegree k ≤ 0)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) : LineBundleClass.mk L = 1 := by
  apply LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s
  exact (L.nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos f k hc hcover hd s hs).ge

/-- Let a reduced preconnected scheme be covered by proper integral curves with closed
images. A nontrivial line bundle of nonpositive degree on each of these
curves has no nonzero global sections. -/
theorem subsingleton_of_eulerDegree_pullback_nonpos_of_ne_one
    [PreconnectedSpace X] [IsReduced X]
    (hc : ∀ i, IsClosed (Set.range (f i)))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((pullback (f i)).obj L).eulerDegree k ≤ 0)
    (hne : LineBundleClass.mk L ≠ 1) : Subsingleton Γ(L.obj, ⊤) :=
  (subsingleton_iff_forall_eq 0).mpr fun s ↦ by
    by_contra hs
    exact hne (L.mk_eq_one_of_ne_zero_of_eulerDegree_pullback_nonpos f k hc hcover hd s hs)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
