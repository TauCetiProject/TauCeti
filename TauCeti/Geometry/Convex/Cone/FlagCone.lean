/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Pi
import TauCeti.LinearAlgebra.LinearIndependent.ChainIndicator

/-!
# Flag cones

For a finite family `𝓕` of sets, the flag cone `σ_𝓕 = ∑_{F ∈ 𝓕} R≥0 · 1_F` is the pointed cone in
`α → R` spanned by the indicators of the members of `𝓕` (`TauCeti.flagCone`). Its elements are the
weights `∑_{F ∈ 𝓕} c_F 1_F` with nonnegative coefficients (`TauCeti.mem_flagCone_iff`). When `𝓕`
is a chain, the indicators of its nonempty members are linearly independent
(`IsChain.linearIndepOn_indicator`), so the flag cone is simplicial
(`TauCeti.isSimplicial_flagCone`).

For a loopless matroid with finite ground set `E`, the flag cones of its flags of flats make up
the nonnegative part of its Bergman fan: the nonnegative weights supported in `E` whose initial
matroid is loopless (`Matroid.biUnion_flagCone_flatFlags`).

## Main definitions

* `TauCeti.flagCone R 𝓕`: the pointed cone spanned by the indicators `1_F` for `F ∈ 𝓕`.

## Main results

* `TauCeti.mem_flagCone_iff`: the flag cone consists of the nonnegative combinations of the
  indicators.
* `TauCeti.flagCone_le_iff`: the flag cone is the least pointed cone containing the indicators.
* `TauCeti.isSimplicial_flagCone`: the flag cone of a chain of sets is simplicial.

## References

* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  J. Combin. Theory Ser. B 96 (2006).
* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definition 2.8.
-/

public section

open Set

namespace TauCeti

variable {α : Type*} (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- The flag cone `σ_𝓕 = ∑_{F ∈ 𝓕} R≥0 · 1_F` of a finite family `𝓕` of sets: the pointed cone
in `α → R` spanned by the indicators of the members of `𝓕`. -/
noncomputable def flagCone (𝓕 : Finset (Set α)) : PointedCone R (α → R) :=
  PointedCone.hull R ((fun F ↦ F.indicator 1) '' (𝓕 : Set (Set α)))

theorem flagCone_def (𝓕 : Finset (Set α)) :
    flagCone R 𝓕 = PointedCone.hull R ((fun F ↦ F.indicator 1) '' (𝓕 : Set (Set α))) := (rfl)

variable {R} {𝓕 𝓖 : Finset (Set α)} {w : α → R}

/-- The flag cone of `𝓕` consists of the weights `∑_{F ∈ 𝓕} c_F 1_F` with nonnegative
coefficients. -/
theorem mem_flagCone_iff :
    w ∈ flagCone R 𝓕 ↔
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 ≤ c F) ∧ ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  rw [flagCone_def, Submodule.mem_span_image_finset_iff_exists_fun']
  have hsmul (a : Nonneg R) (F : Set α) :
      a • F.indicator (1 : α → R) = F.indicator fun _ ↦ (a : R) := by
    ext x
    by_cases hx : x ∈ F <;> simp [hx, ← Nonneg.coe_smul]
  simp_rw [hsmul]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun F ↦ c F, fun F _ ↦ (c F).val_nonneg, hc⟩, fun ⟨c, hc, hw⟩ ↦ ?_⟩
  classical
  refine ⟨fun F ↦ if h : F ∈ 𝓕 then ⟨c F, hc F h⟩ else 0, ?_⟩
  rw [← hw]
  exact Finset.sum_congr rfl fun F hF ↦ by simp [hF]

/-- The indicator of a member of `𝓕` lies in the flag cone of `𝓕`. -/
theorem indicator_one_mem_flagCone {F : Set α} (hF : F ∈ 𝓕) :
    F.indicator 1 ∈ flagCone R 𝓕 :=
  Submodule.subset_span (mem_image_of_mem _ hF)

/-- The flag cone of `𝓕` is the least pointed cone containing the indicators of the members of
`𝓕`. -/
theorem flagCone_le_iff {C : PointedCone R (α → R)} :
    flagCone R 𝓕 ≤ C ↔ ∀ F ∈ 𝓕, F.indicator 1 ∈ C := by
  rw [flagCone_def, PointedCone.hull, Submodule.span_le, image_subset_iff]
  rfl

/-- The flag cone is monotone in the family. -/
theorem flagCone_mono (h : 𝓕 ⊆ 𝓖) : flagCone R 𝓕 ≤ flagCone R 𝓖 :=
  flagCone_le_iff.2 fun _ hF ↦ indicator_one_mem_flagCone (h hF)

/-- A weight belongs to the flag cone exactly when it is a positive combination of the
indicators of some subfamily, possibly empty. -/
theorem mem_flagCone_iff_exists_subset :
    w ∈ flagCone R 𝓕 ↔ ∃ 𝓖 ⊆ 𝓕, ∃ c : Set α → R,
      (∀ G ∈ 𝓖, 0 < c G) ∧ ∑ G ∈ 𝓖, G.indicator (fun _ ↦ c G) = w := by
  classical
  constructor
  · intro hw
    obtain ⟨c, hc, rfl⟩ := mem_flagCone_iff.1 hw
    refine ⟨𝓕.filter (0 < c ·), Finset.filter_subset _ _, c, fun _ h ↦ (Finset.mem_filter.1 h).2,
      Finset.sum_filter_of_ne fun F hF hne ↦ ?_⟩
    exact (hc F hF).lt_of_ne fun h ↦ hne (by rw [← h]; exact indicator_zero' _)
  · rintro ⟨𝓖, hsub, c, hc, hsum⟩
    exact flagCone_mono hsub (mem_flagCone_iff.2 ⟨c, fun G hG ↦ (hc G hG).le, hsum⟩)

/-- The flag cone of the empty family is the zero cone. -/
@[simp] theorem flagCone_empty : flagCone R (∅ : Finset (Set α)) = ⊥ := by
  simp [flagCone_def]

/-- Adding a set `F` to the family adds the ray spanned by `1_F` to the flag cone. -/
theorem flagCone_insert [DecidableEq (Set α)] (F : Set α) (𝓕 : Finset (Set α)) :
    flagCone R (insert F 𝓕) = PointedCone.hull R {F.indicator 1} ⊔ flagCone R 𝓕 := by
  rw [flagCone_def, flagCone_def, Finset.coe_insert, image_insert_eq]
  exact Submodule.span_insert _ _

/-- The elements of a flag cone are nonnegative weights. -/
theorem nonneg_of_mem_flagCone (hw : w ∈ flagCone R 𝓕) : 0 ≤ w := by
  obtain ⟨c, hc, rfl⟩ := mem_flagCone_iff.1 hw
  exact Finset.sum_nonneg fun F hF ↦ indicator_nonneg fun _ _ ↦ hc F hF

/-- The elements of the flag cone of `𝓕` vanish outside the union of the members of `𝓕`. -/
theorem support_subset_of_mem_flagCone (hw : w ∈ flagCone R 𝓕) :
    w.support ⊆ ⋃ F ∈ 𝓕, F := by
  obtain ⟨c, -, rfl⟩ := mem_flagCone_iff.1 hw
  rw [Finset.sum_fn]
  exact (Finset.support_sum 𝓕 _).trans (iUnion₂_mono fun F _ ↦ support_indicator_subset)

/-- **Flag cones are simplicial.** The flag cone of a chain `𝓕` of sets is a simplicial cone: the
indicators of the nonempty members of `𝓕` are linearly independent and span it. -/
theorem isSimplicial_flagCone [IsCancelAdd R] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) :
    PointedCone.IsSimplicial (flagCone R 𝓕) := by
  classical
  -- The empty set contributes the zero generator, so it may be discarded.
  set 𝓖 := 𝓕.filter (·.Nonempty)
  have hcone : flagCone R 𝓕 = flagCone R 𝓖 := by
    refine le_antisymm (flagCone_le_iff.2 fun F hF ↦ ?_) (flagCone_mono (Finset.filter_subset _ _))
    rcases F.eq_empty_or_nonempty with rfl | hne
    · rw [indicator_empty]
      exact zero_mem _
    · exact indicator_one_mem_flagCone (Finset.mem_filter.2 ⟨hF, hne⟩)
  have h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)) :=
    h𝓕.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  rw [hcone]
  exact PointedCone.IsSimplicial.hull (𝓖.finite_toSet.image _)
    (h𝓖.linearIndepOn_indicator fun F hF ↦ (Finset.mem_filter.1 hF).2).id_image

end TauCeti
