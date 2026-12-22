/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Higher direct image bounds from relative affine covers

If a morphism has a cover by `r` opens and each nonempty finite intersection is affine over
the target, the higher direct images of a quasi-coherent sheaf vanish in degrees at least `r`.
For a morphism with affine diagonal it suffices to check that the individual charts are affine
over the target. The target need not be quasi-compact or affine.

The cover may be empty if the source is empty. Pulling the cover back along a Cartesian square
preserves its bound, even for coefficients on the new source that are not pulled back from the
original source. The bound can also be checked on an open cover of the target, using a different
finite source cover over each target chart.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} {s : Finset ι}

/-- A cover by `r` opens with relatively affine nonempty finite intersections gives
vanishing of higher direct images of quasi-coherent modules in degrees at least `r`. -/
theorem isZero_higherDirectImage_of_card_le_of_affineIntersections
    (U : ι → X.Opens) (hcover : s.sup U = ⊤)
    (hU : ∀ t ⊆ s, t.Nonempty → IsAffineHom ((t.inf U).ι ≫ f))
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : s.card ≤ q) :
    IsZero ((f.higherDirectImage q).obj M) := by
  by_cases hs : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_empty] at hcover
    have : IsEmpty X := ⟨fun x ↦ by simpa using hcover.ge (show x ∈ (⊤ : X.Opens) from trivial)⟩
    exact f.isZero_higherDirectImage_of_isEmpty M q
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hs.card_pos; omega⟩
  refine f.isZero_higherDirectImage_succ_of_isBasis M n Y.isBasis_affineOpens fun V hV ↦ ?_
  let W : ι → X.Opens := U ⊓ fun _ ↦ f ⁻¹ᵁ V
  have hW : s.sup W = f ⁻¹ᵁ V := by
    rw [← top_inf_eq (f ⁻¹ᵁ V), ← hcover]
    exact (Finset.sup_inf_distrib_right s U _).symm
  rw [← hW]
  refine Modules.subsingleton_cohomologyOn_sup_of_card_le M hs W (fun t ht ht' p ↦ ?_) _ hq
  have := hU t ht ht'
  have hAffine := hV.preimage ((t.inf U).ι ≫ f)
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.isAffineOpen_ι_preimage_iff] at hAffine
  apply Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M _ p
  simpa only [W, Finset.inf_inf, Finset.inf_const ht', inf_comm] using hAffine

/-- For a morphism with affine diagonal, a cover by `r` relatively affine opens gives
vanishing of higher direct images of quasi-coherent modules in degrees at least `r`. -/
theorem isZero_higherDirectImage_of_card_le_of_affineCover
    [IsAffineHom (pullback.diagonal f)] (U : ι → X.Opens)
    (hcover : s.sup U = ⊤) (hU : ∀ i ∈ s, IsAffineHom ((U i).ι ≫ f))
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : s.card ≤ q) :
    IsZero ((f.higherDirectImage q).obj M) := by
  classical
  refine f.isZero_higherDirectImage_of_card_le_of_affineIntersections U hcover
    (fun t hts ht ↦ ?_) M q hq
  rw [← Finset.inf_attach t U]
  exact IsAffineHom.finset_inf_comp f (fun i : t ↦ U i)
    (fun i ↦ hU i (hts i.property)) t.attach ht.attach

/-- A common bound on finite affine-intersection covers over the members of an open cover of
the target gives a bound on the higher direct images of any quasi-coherent module. -/
theorem isZero_higherDirectImage_of_card_le_of_locally_affineIntersections {κ : Type*}
    (V : κ → Y.Opens) (hV : iSup V = ⊤) {ι : κ → Type*} (s : ∀ i, Finset (ι i))
    (U : ∀ i, ι i → (f ⁻¹ᵁ V i).toScheme.Opens) (hcover : ∀ i, (s i).sup (U i) = ⊤)
    (hU : ∀ i, ∀ t ⊆ s i, t.Nonempty → IsAffineHom ((t.inf (U i)).ι ≫ (f ∣_ V i)))
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : ∀ i, (s i).card ≤ q) :
    IsZero ((f.higherDirectImage q).obj M) := by
  apply (f.isZero_higherDirectImage_iff_of_iSup_eq_top V hV M q).2
  intro i
  exact (f ∣_ V i).isZero_higherDirectImage_of_card_le_of_affineIntersections
    (U i) (hcover i) (hU i) (M.restrict (f ⁻¹ᵁ V i).ι) q (hq i)

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

open AlgebraicGeometry

/-- A relative affine-intersection cover bounds higher direct images with any quasi-coherent
coefficients after arbitrary base change. -/
theorem isZero_higherDirectImage_of_card_le_of_affineIntersections
    {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) {ι : Type*} {s : Finset ι}
    (U : ι → X.Opens) (hcover : s.sup U = ⊤)
    (hU : ∀ t ⊆ s, t.Nonempty → IsAffineHom ((t.inf U).ι ≫ f))
    (N : X'.Modules) [N.IsQuasicoherent] (q : ℕ) (hq : s.card ≤ q) :
    IsZero ((f'.higherDirectImage q).obj N) := by
  refine f'.isZero_higherDirectImage_of_card_le_of_affineIntersections
    (fun i ↦ g' ⁻¹ᵁ U i) ?_ (fun t ht hne ↦ ?_) N q hq
  · simpa only [Finset.sup_eq_iSup, Scheme.Hom.preimage_iSup, Scheme.Hom.preimage_top] using
      congrArg (g' ⁻¹ᵁ ·) hcover
  · rw [← g'.preimage_finset_inf]
    exact MorphismProperty.of_isPullback (H.restrictSource (t.inf U)) (hU t ht hne)

/-- Bounds checked on an open cover of the original target still hold after arbitrary base
change, for any quasi-coherent module on the new source. -/
theorem isZero_higherDirectImage_of_card_le_of_locally_affineIntersections
    {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) {κ : Type*} (V : κ → Y.Opens) (hV : iSup V = ⊤)
    {ι : κ → Type*} (s : ∀ i, Finset (ι i)) (U : ∀ i, ι i → (f ⁻¹ᵁ V i).toScheme.Opens)
    (hcover : ∀ i, (s i).sup (U i) = ⊤)
    (hU : ∀ i, ∀ t ⊆ s i, t.Nonempty → IsAffineHom ((t.inf (U i)).ι ≫ (f ∣_ V i)))
    (N : X'.Modules) [N.IsQuasicoherent] (q : ℕ) (hq : ∀ i, (s i).card ≤ q) :
    IsZero ((f'.higherDirectImage q).obj N) := by
  apply (f'.isZero_higherDirectImage_iff_of_iSup_eq_top (fun i ↦ g ⁻¹ᵁ V i)
    (g.iSup_preimage_eq_top hV) N q).2
  intro i
  have hUY := Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w (le_refl (g ⁻¹ᵁ V i))
  have hrestrict := Scheme.Hom.isPullback_resLE H le_rfl le_rfl hUY
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hrestrict
  exact hrestrict.isZero_higherDirectImage_of_card_le_of_affineIntersections
    (U i) (hcover i) (hU i)
    (N.restrict (f' ⁻¹ᵁ g ⁻¹ᵁ V i).ι) q (hq i)

end CategoryTheory.IsPullback
