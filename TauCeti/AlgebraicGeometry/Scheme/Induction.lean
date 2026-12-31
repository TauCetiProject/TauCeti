/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.Order.SupClosed

/-!
# Mayer–Vietoris induction on quasi-compact quasi-separated opens

A property of scheme opens holds on every quasi-compact quasi-separated open if it holds on
affine opens and passes from two quasi-compact opens and their intersection to their union.
Only the open under consideration needs to be quasi-separated; the ambient scheme need not be.

This form of induction applies to cohomological properties propagated by a Mayer–Vietoris
sequence. Intersections of affine opens need not be affine, so the proof first handles
quasi-compact subopens of a single affine open.

`induction_on_isOpenImmersion_of_isCompact_isQuasiSeparated` carries an index uniformly over
all presentations of an open as an open subscheme. Its union step is stated on a two-open
cover of the presenting scheme, so applications need not transport the cover themselves.

## References

* Stacks Project, [Section 30.4, tag 01XH](https://stacks.math.columbia.edu/tag/01XH).
  The two-stage induction is extracted from the cohomology localization proof in
  `TauCeti.AlgebraicGeometry.Cohomology.Localization`.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Opens

universe u

/-- To prove a property on a quasi-compact quasi-separated open, it suffices to prove it on
affine opens and to propagate it from two quasi-compact opens and their intersection to their
quasi-separated union. -/
@[elab_as_elim]
theorem induction_on_isCompact_isQuasiSeparated {X : Scheme.{u}} {P : X.Opens → Prop}
    (U : X.Opens) (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    (h_aff : ∀ V, IsAffineOpen V → P V)
    (h_sup : ∀ (V W : X.Opens), IsCompact (V : Set X) → IsCompact (W : Set X) →
      IsQuasiSeparated (V ⊔ W : Set X) → P V → P W → P (V ⊓ W) → P (V ⊔ W)) : P U := by
  classical
  have hfin {V : X.Opens} (hV : IsAffineOpen V) {ι : Type u} (s : Finset ι)
      (f : ι → Γ(X, V)) : P (s.sup fun i ↦ X.basicOpen (f i)) := by
    let Q (W : X.Opens) := W ≤ V ∧ IsCompact (W : Set X) ∧ P W
    have hQ : Q ((s.image fun i ↦ X.basicOpen (f i)).sup id) := by
      apply TauCeti.finset_sup_of_inf_closed Q
        (fun _ hU _ hW ↦ Scheme.inf_mem_range_basicOpen _ hU _ hW)
      · exact ⟨bot_le, isCompact_empty, h_aff _ (isAffineOpen_bot X)⟩
      · rintro _ ⟨g, rfl⟩
        exact ⟨X.basicOpen_le g, (hV.basicOpen g).isCompact, h_aff _ (hV.basicOpen g)⟩
      · intro W Z hW hZ hWZ
        exact ⟨sup_le hW.1 hZ.1, hW.2.1.union hZ.2.1,
          h_sup W Z hW.2.1 hZ.2.1 (hV.isQuasiSeparated.of_subset (sup_le hW.1 hZ.1))
            hW.2.2 hZ.2.2 hWZ.2.2⟩
      · intro W hW
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
        exact ⟨f i, rfl⟩
    simpa only [Q, Finset.sup_image, Function.comp_def, id_eq] using hQ.2.2
  have hcpt {V : X.Opens} (hV : IsAffineOpen V) {W : X.Opens} (hWV : W ≤ V)
      (hW : IsCompact (W : Set X)) : P W := by
    obtain ⟨s, hsW⟩ := hV.exists_finset_sup_basicOpen_eq hW hWV
    rw [← hsW]
    exact hfin hV s fun i ↦ i.val
  revert hU'
  refine compact_open_induction_on
    (P := fun V ↦ IsQuasiSeparated (V : Set X) → P V) U hU
    (fun _ ↦ h_aff _ (isAffineOpen_bot X)) ?_
  intro V hV W ih hVW
  refine h_sup V W hV W.property.isCompact hVW
    (ih (hVW.of_subset Set.subset_union_left)) (h_aff _ W.property) (hcpt W.property inf_le_right
        ?_)
  exact hVW _ _ Set.subset_union_left V.isOpen hV
    Set.subset_union_right W.val.isOpen W.property.isCompact

/-- Mayer–Vietoris induction for an indexed property of open immersions into a scheme.
The index is uniform over all presentations of the chosen open as an open subscheme.
The union step combines the indices for two quasi-compact opens covering a quasi-separated
scheme and their intersection. -/
theorem induction_on_isOpenImmersion_of_isCompact_isQuasiSeparated
    {X : Scheme.{u}} {α : Type*} (U : X.Opens)
    (P : α → ∀ {T : Scheme.{u}}, (T ⟶ X) → Prop) (combine : α → α → α → α)
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    (h_aff : ∀ V, IsAffineOpen V → ∃ a, ∀ {T : Scheme.{u}} (j : T ⟶ X)
      [IsOpenImmersion j], j.opensRange = V → P a j)
    (h_sup : ∀ {T : Scheme.{u}} (j : T ⟶ X) [IsOpenImmersion j] [QuasiSeparatedSpace T]
      (A B : T.Opens), IsCompact (A : Set T) → IsCompact (B : Set T) → A ⊔ B = ⊤ → ∀ a b c,
      P a (A.ι ≫ j) → P b (B.ι ≫ j) → P c ((A ⊓ B).ι ≫ j) → P (combine a b c) j) :
    ∃ a, ∀ {T : Scheme.{u}} (j : T ⟶ X) [IsOpenImmersion j],
      j.opensRange = U → P a j := by
  refine Scheme.Opens.induction_on_isCompact_isQuasiSeparated
    (P := fun V ↦ ∃ a, ∀ {T : Scheme.{u}} (j : T ⟶ X) [IsOpenImmersion j],
      j.opensRange = V → P a j) U hU hU' h_aff ?_
  rintro V W hV hW hVW ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨combine a b c, fun j _ hj ↦ ?_⟩
  have hT : IsQuasiSeparated (j.opensRange : Set X) := hj.symm ▸ hVW
  have : QuasiSeparatedSpace _ := isQuasiSeparated_univ_iff.mp
    (j.isOpenEmbedding.isQuasiSeparated_iff.mpr (by
      simpa only [Set.image_univ, ← Scheme.Hom.coe_opensRange] using hT))
  let A := j ⁻¹ᵁ V
  let B := j ⁻¹ᵁ W
  have hAB : A ⊔ B = ⊤ := by
    rw [← j.preimage_sup]
    exact j.preimage_eq_top_iff_opensRange_le.mpr hj.le
  have range_preimage (Z : X.Opens) (hZ : Z ≤ V ⊔ W) :
      ((j ⁻¹ᵁ Z).ι ≫ j).opensRange = Z :=
    j.opensRange_preimage_ι_comp_of_le (hZ.trans hj.ge)
  have e : j ⁻¹ᵁ (V ⊓ W) = A ⊓ B := j.preimage_inf
  have : CompactSpace A := (A.ι ≫ j).compactSpace_iff_isCompact_opensRange.mpr
    (by rw [range_preimage V le_sup_left]; exact hV)
  have : CompactSpace B := (B.ι ≫ j).compactSpace_iff_isCompact_opensRange.mpr
    (by rw [range_preimage W le_sup_right]; exact hW)
  exact h_sup j A B (isCompact_iff_compactSpace.mpr ‹CompactSpace A›)
    (isCompact_iff_compactSpace.mpr ‹CompactSpace B›) hAB a b c
    (ha (A.ι ≫ j) (range_preimage V le_sup_left))
    (hb (B.ι ≫ j) (range_preimage W le_sup_right))
    (hc ((A ⊓ B).ι ≫ j) (e ▸ range_preimage (V ⊓ W) (inf_le_left.trans le_sup_left)))

end AlgebraicGeometry.Scheme.Opens
