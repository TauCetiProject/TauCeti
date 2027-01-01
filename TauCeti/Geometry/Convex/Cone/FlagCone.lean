/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.Pi
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator

/-!
# Flag cones

For a finite family `𝓕` of sets, the flag cone `σ_𝓕 = ∑_{F ∈ 𝓕} R≥0 · 1_F` is the pointed cone in
`α → R` spanned by the indicators of the members of `𝓕` (`TauCeti.flagCone`). Its elements are the
weights `∑_{F ∈ 𝓕} c_F 1_F` with nonnegative coefficients (`TauCeti.mem_flagCone_iff`). When `𝓕`
is a chain, the indicators of its nonempty members are linearly independent, so the flag cone is
simplicial (`TauCeti.isSimplicial_flagCone`).

For a flag of flats of a matroid, these are the cones of the fine subdivision of the Bergman fan.

## Main definitions

* `TauCeti.flagCone R 𝓕`: the pointed cone spanned by the indicators `1_F` for `F ∈ 𝓕`.

## Main results

* `TauCeti.mem_flagCone_iff`: the flag cone consists of the nonnegative combinations of the
  indicators.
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

/-- The flag cone is monotone in the family. -/
theorem flagCone_mono (h : 𝓕 ⊆ 𝓖) : flagCone R 𝓕 ≤ flagCone R 𝓖 :=
  Submodule.span_mono (image_mono (Finset.coe_subset.2 h))

/-- The flag cone of the empty family is the zero cone. -/
@[simp] theorem flagCone_empty : flagCone R (∅ : Finset (Set α)) = ⊥ := by
  simp [flagCone_def]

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
    refine le_antisymm ?_ (flagCone_mono (Finset.filter_subset _ _))
    rw [flagCone_def, flagCone_def, PointedCone.hull, PointedCone.hull]
    refine (Submodule.span_mono ?_).trans Submodule.span_insert_zero.le
    rintro _ ⟨F, hF, rfl⟩
    rcases (F : Set α).eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (indicator_empty _)
    · exact Or.inr ⟨F, Finset.mem_filter.2 ⟨hF, hne⟩, rfl⟩
  have h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)) :=
    h𝓕.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  rw [hcone]
  refine PointedCone.IsSimplicial.hull (𝓖.finite_toSet.image _) (LinearIndepOn.id_image ?_)
  -- Two combinations of the indicators agree only if their coefficients agree on the chain.
  have hsmul (f : Set α →₀ R) (F : Set α) :
      f F • F.indicator (1 : α → R) = F.indicator fun _ ↦ f F :=
    funext fun x ↦ smul_indicator_one_apply F (f F) x
  refine linearIndepOn_iffₛ.2 fun f hf g hg hfg ↦ Finsupp.ext fun F ↦ ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported R hf,
    Finsupp.linearCombination_apply_of_mem_supported R hg] at hfg
  simp_rw [hsmul] at hfg
  by_cases hF : F ∈ 𝓖
  · exact h𝓖.eqOn_of_sum_indicator_eq (fun G hG ↦ (Finset.mem_filter.1 hG).2) hfg hF
  · rw [Finsupp.notMem_support_iff.1 fun h ↦ hF (hf h),
      Finsupp.notMem_support_iff.1 fun h ↦ hF (hg h)]

end TauCeti
