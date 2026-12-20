/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Nonvanishing of line bundle sections on general fibers

For a section of a line bundle on `X`, the image of its nonvanishing locus under
`f : X ⟶ Y` detects exactly which fibers contain a point where the section generates.
This description commutes with arbitrary base change. On reduced fibers it detects
nonzero restriction, while on nonreduced fibers a nonzero section can vanish at every point.

When `X` is integral and `f` is open over an open set `V` meeting its image, every nonzero
section restricts nontrivially after any base change meeting a suitable nonempty open
in `V` (`Scheme.Hom.exists_open_pullbackSections_ne_zero`). In particular this applies
to tensor powers of a twisted canonical line before identifying their restrictions by
adjunction, as in the fiber argument of OpenAI, *The reverse logarithmic Kodaira
inequality and additivity*, §2.2, first paragraph.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y T P : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {W : X.Opens}
  {i : P ⟶ X} {p : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}

/-- The pulled-back section generates somewhere exactly when the base change meets
the image of its nonvanishing locus. This criterion does not require reducedness. -/
theorem nonvanishingLocus_pullbackSections_ne_bot_iff (h : IsPullback i p f g) (s : Γ(M, W)) :
    ((Modules.pullback i).obj M).nonvanishingLocus (i.pullbackSections M W s) ≠ ⊥ ↔
      (f '' M.nonvanishingLocus s ∩ Set.range g).Nonempty := by
  rw [nonvanishingLocus_pullbackSections, Opens.ne_bot_iff_nonempty,
    ← Set.nonempty_preimage_iff, ← Scheme.image_preimage_eq_of_isPullback h,
    Set.image_nonempty, coe_preimage]

/-- If the base change meets the image of the nonvanishing locus, the pulled-back
section is nonzero, even when the new total space is nonreduced. -/
theorem pullbackSections_ne_zero_of_isPullback (h : IsPullback i p f g) {s : Γ(M, W)}
    (hg : (f '' M.nonvanishingLocus s ∩ Set.range g).Nonempty) :
    i.pullbackSections M W s ≠ 0 := by
  rw [← nonvanishingLocus_pullbackSections_ne_bot_iff h] at hg
  exact fun he ↦ hg (by rw [he, Modules.nonvanishingLocus_zero])

/-- When the pullback scheme is reduced, meeting the image of the nonvanishing locus
is also necessary for the pulled-back section to be nonzero. -/
theorem pullbackSections_ne_zero_iff_of_isPullback [IsReduced P]
    (h : IsPullback i p f g) (s : Γ(M, W)) :
    i.pullbackSections M W s ≠ 0 ↔ (f '' M.nonvanishingLocus s ∩ Set.range g).Nonempty := by
  rw [← nonvanishingLocus_pullbackSections_ne_bot_iff h]
  exact (Modules.nonvanishingLocus_eq_bot_iff _).not.symm

/-- Over an open `V` meeting the image of `f` where `f` is open, a nonzero section on
an integral scheme stays nonzero on every base change meeting some nonempty open
`U ≤ V`. In particular one may take any model of the fiber at any point of `U`. -/
theorem exists_open_pullbackSections_ne_zero [IsReduced X] [PreirreducibleSpace X]
    (f : X ⟶ Y) {V : Y.Opens} (hV : (f ⁻¹ᵁ V : Set X).Nonempty)
    (hf : IsOpenMap (f ∣_ V)) {s : Γ(M, W)} (hs : s ≠ 0) :
    ∃ U : Y.Opens, U ≤ V ∧ (U : Set Y).Nonempty ∧
      ∀ {T P : Scheme.{u}} {i : P ⟶ X} {p : P ⟶ T} {g : T ⟶ Y},
        IsPullback i p f g → ((U : Set Y) ∩ Set.range g).Nonempty →
          i.pullbackSections M W s ≠ 0 := by
  let D := M.nonvanishingLocus s
  have hD : (D : Set X).Nonempty :=
    (Opens.ne_bot_iff_nonempty _).mp ((Modules.nonvanishingLocus_eq_bot_iff s).not.mpr hs)
  have hopen : IsOpen ((V : Set Y) ∩ f '' D) := by
    rw [← V.range_ι, ← Set.image_preimage_eq_range_inter,
      ← Scheme.image_preimage_eq_of_isPullback (isPullback_morphismRestrict f V).flip]
    exact V.ι.isOpenEmbedding.isOpenMap _
      (hf _ (D.isOpen.preimage (f ⁻¹ᵁ V).ι.continuous))
  refine ⟨⟨_, hopen⟩, Set.inter_subset_left, ?_, ?_⟩
  · obtain ⟨x, hxV, hxD⟩ := nonempty_preirreducible_inter (f ⁻¹ᵁ V).isOpen D.isOpen hV hD
    exact ⟨f x, f.mem_preimage.mp hxV, x, hxD, rfl⟩
  · intro T P i p g h hg
    exact pullbackSections_ne_zero_of_isPullback h
      (hg.mono (Set.inter_subset_inter_left _ Set.inter_subset_right))

end AlgebraicGeometry.Scheme.Hom
