/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Simplicial
public import TauCeti.Combinatorics.Matroid.MotivicZeta.FlagExpansion
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Order.Chain

/-!
# Flag cones and the nonnegative Bergman fan

For a finite family `𝓕` of sets, the flag cone `σ_𝓕 = ∑_{F ∈ 𝓕} R≥0 · 1_F` is the pointed cone in
`α → R` spanned by the indicators of the members of `𝓕` (`Matroid.flagCone`). Its elements are the
weights `∑_{F ∈ 𝓕} c_F 1_F` with nonnegative coefficients (`Matroid.mem_flagCone_iff`). When `𝓕` is
a chain, the weights with positive coefficients all have the same initial matroid
`Matroid.flagInitial` (`Matroid.initial_sum_indicator`). For a chain the indicators of the nonempty
members are linearly independent, so the flag cone is simplicial (`Matroid.isSimplicial_flagCone`).

Let `M` be a loopless matroid with finite nonempty ground set `E`, and let the weights take values
in a linearly ordered ring such as `ℤ`, `ℚ` or `ℝ`. A weight `w` supported in `E` lies in the
nonnegative part of the Bergman fan, that is `M_w` is loopless and `w ≥ 0`, exactly when it lies in
the flag cone of a chain of nonempty flats. The flag cones of the three families of flags indexing
the flag expansions of the motivic zeta functions (`Matroid.flatFlags`) therefore have as their
unions:

* for all flags, or only the flags containing `E`: the nonnegative Bergman fan;
* for the flags omitting `E`: its minimum-zero boundary, the weights that vanish somewhere on `E`.

The key step writes a nonnegative weight as a sum of indicators along a chain of nonempty sets with
positive coefficients (`Function.exists_isChain_sum_indicator_eq`); when the initial matroid of
this weight is loopless, all members of the chain are flats (`Matroid.flagInitial_loopless_iff`).

## Main definitions

* `Matroid.flagCone R 𝓕`: the pointed cone spanned by the indicators `1_F` for `F ∈ 𝓕`.

## Main results

* `Matroid.isSimplicial_flagCone`: the flag cone of a chain of sets is simplicial.
* `Matroid.flagCone_subset_bergmanFan`: for a loopless matroid, the flag cone of a chain of flats
  lies in the Bergman fan.
* `Matroid.exists_mem_flatFlags_of_mem_bergmanFan`: a nonnegative weight of the Bergman fan
  supported in `E` is a sum of indicators along a flag of flats with positive coefficients.
* `Matroid.iUnion_flagCone_flatFlags`, `Matroid.iUnion_flagCone_flatFlags_ground_mem`: the union of
  the flag cones of all flags, and of the flags containing `E`, is the nonnegative Bergman fan.
* `Matroid.iUnion_flagCone_flatFlags_ground_notMem`: the union of the flag cones of the flags
  omitting `E` is the set of weights of the nonnegative Bergman fan that vanish somewhere on `E`.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Proposition 2.9.
* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  J. Combin. Theory Ser. B 96 (2006): the fine subdivision of the Bergman fan into the cones of
  flags of flats.
-/

public section

open Set

namespace Matroid

variable {α R : Type*}

section FlagCone

variable (R) [Semiring R] [PartialOrder R] [IsOrderedRing R]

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
  intro x hx
  by_contra hxU
  refine hx ?_
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun F hF ↦
    indicator_of_notMem (fun h ↦ hxU (mem_iUnion₂.2 ⟨F, hF, h⟩)) _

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
      f F • F.indicator (1 : α → R) = F.indicator fun _ ↦ f F := by
    ext x
    by_cases hx : x ∈ F <;> simp [hx]
  refine linearIndepOn_iffₛ.2 fun f hf g hg hfg ↦ Finsupp.ext fun F ↦ ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported R hf,
    Finsupp.linearCombination_apply_of_mem_supported R hg] at hfg
  simp_rw [hsmul] at hfg
  by_cases hF : F ∈ 𝓖
  · exact h𝓖.eqOn_of_sum_indicator_eq (fun G hG ↦ (Finset.mem_filter.1 hG).2) hfg hF
  · rw [Finsupp.notMem_support_iff.1 fun h ↦ hF (hf h),
      Finsupp.notMem_support_iff.1 fun h ↦ hF (hg h)]

end FlagCone

section BergmanFan

variable {M : Matroid α} [M.Finite] {𝓕 : Finset (Set α)} {w : α → R}

section Semiring

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For a loopless matroid with finite ground set, the flag cone of a chain of flats lies in the
Bergman fan: its initial matroids are loopless. -/
theorem flagCone_subset_bergmanFan [M.Loopless] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hflat : ∀ F ∈ 𝓕, M.IsFlat F) : (flagCone R 𝓕 : Set (α → R)) ⊆ M.bergmanFan R := by
  classical
  intro w hw
  obtain ⟨c, hc, rfl⟩ := mem_flagCone_iff.1 hw
  -- Drop the members with coefficient zero; the remaining coefficients are positive.
  set 𝓖 := 𝓕.filter (0 < c ·)
  have hsum : ∑ F ∈ 𝓖, F.indicator (fun _ ↦ c F) = ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) :=
    Finset.sum_filter_of_ne fun F hF hne ↦
      (hc F hF).lt_of_ne fun h ↦ hne (by rw [← h]; exact indicator_zero' _)
  have h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)) :=
    h𝓕.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hflat𝓖 : ∀ F ∈ 𝓖, M.IsFlat F := fun F hF ↦ hflat F (Finset.mem_filter.1 hF).1
  rw [bergmanFan_def, mem_ofPred_eq, ← hsum,
    initial_sum_indicator h𝓖 fun F hF ↦ (Finset.mem_filter.1 hF).2,
    flagInitial_loopless_iff h𝓖 fun F hF ↦ (hflat𝓖 F hF).subset_ground]
  exact ⟨inferInstance, hflat𝓖⟩

end Semiring

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **A nonnegative weight of the Bergman fan is a flag weight.** Let `M` have finite ground set
`E`. A nonnegative weight `w` supported in `E` whose initial matroid is loopless is
`∑_{F ∈ 𝓕} c_F 1_F` for a flag `𝓕` of flats of `M`, with members contained in the support of `w`,
and positive coefficients `c_F`. -/
theorem exists_mem_flatFlags_of_mem_bergmanFan (hw : w ∈ M.bergmanFan R) (h0 : 0 ≤ w)
    (hE : w.support ⊆ M.E) :
    ∃ 𝓕 ∈ M.flatFlags, (∀ F ∈ 𝓕, F ⊆ w.support) ∧
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  -- Decompose `w`, viewed as a function to the nonnegative elements of `R`, along a chain.
  let v : α → Nonneg R := fun x ↦ ⟨w x, h0 x⟩
  have hv : v.support = w.support := by
    ext x
    simp [v, Function.mem_support, Nonneg.mk_eq_zero]
  obtain ⟨𝓕, c, h𝓕, hne, hsupp, hc, hsum⟩ :=
    Function.exists_isChain_sum_indicator_eq v (hv ▸ M.ground_finite.subset hE)
  rw [hv] at hsupp
  have hsum' : ∑ F ∈ 𝓕, F.indicator (fun _ ↦ (c F : R)) = w := by
    ext x
    have := congrArg Nonneg.coeAddMonoidHom (congrFun hsum x)
    simp only [Finset.sum_apply, map_sum, v, Nonneg.coeAddMonoidHom_apply] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun F _ ↦ by by_cases hx : x ∈ F <;> simp [hx]
  have hcR : ∀ F ∈ 𝓕, (0 : R) < c F := fun F hF ↦
    (c F).val_nonneg.lt_of_ne fun h ↦ (hc F hF).ne' (Nonneg.ext h.symm)
  have hFE : ∀ F ∈ 𝓕, F ⊆ M.E := fun F hF ↦ (hsupp F hF).trans hE
  -- The initial matroid of `w` is the flag initial matroid of `𝓕`, so the members are flats.
  have hloop : (M.flagInitial 𝓕).Loopless := by
    rw [← initial_sum_indicator h𝓕 hcR, hsum']
    rwa [bergmanFan_def] at hw
  obtain ⟨hM, hflat⟩ := (flagInitial_loopless_iff h𝓕 hFE).1 hloop
  refine ⟨𝓕, mem_flatFlags.2 ⟨h𝓕, fun F hF ↦ ⟨hflat F hF, ?_⟩⟩, hsupp, _, hcR, hsum'⟩
  rw [M.loops_eq_empty]
  exact (hne F hF).ne_empty

/-- **The flag cones make up the nonnegative Bergman fan.** For a loopless matroid with finite
ground set `E`, the union of the flag cones of all flags of flats is the set of nonnegative
weights supported in `E` whose initial matroid is loopless. -/
theorem iUnion_flagCone_flatFlags [M.Loopless] :
    ⋃ 𝓕 ∈ M.flatFlags, (flagCone R 𝓕 : Set (α → R)) =
      {w | w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ w.support ⊆ M.E} := by
  ext w
  simp only [mem_iUnion, SetLike.mem_coe, exists_prop, mem_ofPred_eq]
  refine ⟨fun ⟨𝓕, h𝓕, hw⟩ ↦ ?_, fun ⟨hw, h0, hE⟩ ↦ ?_⟩
  · obtain ⟨hchain, hflat⟩ := mem_flatFlags.1 h𝓕
    refine ⟨flagCone_subset_bergmanFan hchain (fun F hF ↦ (hflat F hF).1) hw,
      nonneg_of_mem_flagCone hw, (support_subset_of_mem_flagCone hw).trans ?_⟩
    exact iUnion₂_subset fun F hF ↦ (hflat F hF).1.subset_ground
  · obtain ⟨𝓕, h𝓕, -, c, hc, hsum⟩ := exists_mem_flatFlags_of_mem_bergmanFan hw h0 hE
    exact ⟨𝓕, h𝓕, mem_flagCone_iff.2 ⟨c, fun F hF ↦ (hc F hF).le, hsum⟩⟩

/-- **The flag cones of the flags containing `E` make up the nonnegative Bergman fan.** For a
loopless matroid with finite nonempty ground set `E`, the union of the flag cones of the flags of
flats containing `E` is the set of nonnegative weights supported in `E` whose initial matroid is
loopless. -/
theorem iUnion_flagCone_flatFlags_ground_mem [M.Loopless] (hE : M.E.Nonempty) :
    ⋃ 𝓕 ∈ {𝓕 ∈ M.flatFlags | M.E ∈ 𝓕}, (flagCone R 𝓕 : Set (α → R)) =
      {w | w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ w.support ⊆ M.E} := by
  classical
  rw [← iUnion_flagCone_flatFlags]
  refine subset_antisymm (biUnion_mono (fun 𝓕 h𝓕 ↦ (Finset.mem_filter.1 h𝓕).1) fun _ _ ↦ le_rfl)
    (iUnion₂_subset fun 𝓕 h𝓕 ↦ ?_)
  -- Adjoining `E` to a flag enlarges its flag cone.
  have hloops : M.loops ≠ M.E := by
    rw [M.loops_eq_empty]
    exact hE.ne_empty.symm
  intro w hw
  refine mem_biUnion (x := insert M.E 𝓕) ?_ (flagCone_mono (Finset.subset_insert M.E 𝓕) hw)
  exact Finset.mem_filter.2 ⟨insert_ground_mem_flatFlags M hloops h𝓕, Finset.mem_insert_self _ _⟩

/-- **The flag cones of the flags omitting `E` make up the minimum-zero boundary of the
nonnegative Bergman fan.** For a loopless matroid with finite nonempty ground set `E`, the union
of the flag cones of the flags of flats omitting `E` is the set of nonnegative weights supported in
`E` whose initial matroid is loopless and which vanish at some element of `E`. -/
theorem iUnion_flagCone_flatFlags_ground_notMem [M.Loopless] (hE : M.E.Nonempty) :
    ⋃ 𝓕 ∈ {𝓕 ∈ M.flatFlags | M.E ∉ 𝓕}, (flagCone R 𝓕 : Set (α → R)) =
      {w | w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ w.support ⊆ M.E ∧ ∃ e ∈ M.E, w e = 0} := by
  classical
  ext w
  simp only [mem_iUnion, SetLike.mem_coe, exists_prop, mem_ofPred_eq, Finset.mem_filter]
  refine ⟨fun ⟨𝓕, ⟨h𝓕, hE𝓕⟩, hw⟩ ↦ ?_, fun ⟨hw, h0, hsupp, e, he, hwe⟩ ↦ ?_⟩
  · obtain ⟨hchain, hflat⟩ := mem_flatFlags.1 h𝓕
    have hU : ⋃ F ∈ 𝓕, F ⊆ M.E := iUnion₂_subset fun F hF ↦ (hflat F hF).1.subset_ground
    refine ⟨flagCone_subset_bergmanFan hchain (fun F hF ↦ (hflat F hF).1) hw,
      nonneg_of_mem_flagCone hw, (support_subset_of_mem_flagCone hw).trans hU, ?_⟩
    -- The union of the flag is its greatest member, a flat other than `E`, or empty.
    obtain ⟨e, he, heU⟩ : ∃ e ∈ M.E, e ∉ ⋃ F ∈ 𝓕, F := by
      by_contra! h
      have hUE : ⋃ F ∈ 𝓕, F = M.E := hU.antisymm h
      rcases (𝓕 : Set (Set α)).eq_empty_or_nonempty with h𝓕e | h𝓕ne
      · exact hE.ne_empty (by simpa [Finset.coe_eq_empty.1 h𝓕e] using hUE.symm)
      obtain ⟨G, hG, hGmax⟩ := hchain.exists_isGreatest 𝓕.finite_toSet h𝓕ne
      have hGE : G = M.E := (hflat G hG).1.subset_ground.antisymm
        (hUE ▸ iUnion₂_subset fun F hF ↦ hGmax hF)
      exact hE𝓕 (hGE ▸ hG)
    exact ⟨e, he, Function.notMem_support.1 fun h ↦ heU (support_subset_of_mem_flagCone hw h)⟩
  · obtain ⟨𝓕, h𝓕, hF, c, hc, hsum⟩ := exists_mem_flatFlags_of_mem_bergmanFan hw h0 hsupp
    refine ⟨𝓕, ⟨h𝓕, fun hE𝓕 ↦ ?_⟩, mem_flagCone_iff.2 ⟨c, fun F hF ↦ (hc F hF).le, hsum⟩⟩
    exact hF _ hE𝓕 he hwe

end BergmanFan

end Matroid
