/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Flag
public import TauCeti.Combinatorics.Matroid.Initial.Flag.Basic
public import TauCeti.Geometry.Convex.Cone.FlagCone
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator

/-!
# Flag cones and the nonnegative Bergman fan

For a finite family `𝓕` of sets, the flag cone `σ_𝓕 = ∑_{F ∈ 𝓕} R≥0 · 1_F` (`TauCeti.flagCone`)
is the pointed cone in `α → R` spanned by the indicators of the members of `𝓕`. For a loopless
matroid the flag cone of a chain of flats lies in the Bergman fan `Matroid.bergmanFan`
(`Matroid.flagCone_subset_bergmanFan`): dropping the members with coefficient zero, a weight of the
cone is a sum of indicators along a chain of flats with positive coefficients, whose initial matroid
`Matroid.flagInitial` is loopless.

Let `M` be a loopless matroid with finite nonempty ground set `E`, and let the weights take values
in a linearly ordered semiring with additive differences, such as `ℕ`, `ℤ`, `ℚ` or `ℝ`.
A weight `w` supported in `E` lies in the nonnegative part of the Bergman fan exactly when it
lies in the flag cone of a chain of nonempty flats. The three families of flags used in the
motivic zeta functions (`Matroid.flatFlags`) therefore give the following unions of cones.

* for all flags, or only the flags containing `E`: the nonnegative Bergman fan;
* for the flags omitting `E`: its minimum-zero boundary, the weights that vanish somewhere on `E`.

The key step writes a nonnegative weight as a sum of indicators along a chain of nonempty sets with
positive coefficients (`Set.Finite.exists_sum_indicator_superlevel`). When the initial matroid of
this weight is loopless, all members of the chain are flats (`Matroid.flagInitial_loopless_iff`).

The positive expansion in
`Matroid.mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator`
selects a unique flag even on intersections of cones
(`Matroid.existsUnique_flag_sum_indicator_of_mem_bergmanFan`).
Its members are the superlevel sets at attained positive values
(`IsChain.mem_iff_exists_pos_superlevel`), and its coefficients are unique
on this flag (`IsChain.eqOn_of_sum_indicator_eq`). This description applies also
to the natural number weights indexing the motivic zeta functions. The initial matroid
of such a weight is the flag initial matroid by `Matroid.initial_sum_indicator`.

## Main results

* `Matroid.flagCone_subset_bergmanFan`: for a loopless matroid, the flag cone of a chain of flats
  lies in the Bergman fan.
* `Matroid.exists_mem_flatFlags_of_mem_bergmanFan`: a nonnegative weight of the Bergman fan
  supported in `E` is a sum of indicators along a flag of flats with positive coefficients.
* `Matroid.biUnion_flagCone_flatFlags`, `Matroid.biUnion_flagCone_flatFlags_ground_mem`: the union
  of the flag cones of all flags, and of the flags containing `E`, is the nonnegative Bergman fan.
* `Matroid.biUnion_flagCone_flatFlags_ground_notMem`: the union of the flag cones of the flags
  omitting `E` is the set of weights of the nonnegative Bergman fan that vanish somewhere on `E`.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8, Theorem 2.7 and Proposition 2.9.
* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  J. Combin. Theory Ser. B 96 (2006): the fine subdivision of the Bergman fan into the cones of
  flags of flats.
-/

public section

open Set Function TauCeti

namespace Matroid

variable {α R : Type*} {M : Matroid α} [M.Finite]

section Weights

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] {w : α → R}

/-- A positive indicator sum along a chain of ground-set subsets lies in the Bergman fan
exactly when the matroid is loopless and every member of the chain is a flat. -/
theorem sum_indicator_mem_bergmanFan_iff {𝓕 : Finset (Set α)} {c : Set α → R}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E)
    (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) ∈ M.bergmanFan R ↔
      M.Loopless ∧ ∀ F ∈ 𝓕, M.IsFlat F := by
  rw [bergmanFan_def, mem_ofPred_eq, initial_sum_indicator h𝓕 hc, flagInitial_loopless_iff h𝓕 hE]

/-- Nonnegative Bergman weights supported on the ground set have positive expansions on
flags of nonempty flats. The empty flag represents zero. The expansion criterion also detects
loops, since a matroid with a loop has no Bergman weights. -/
theorem mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator [ExistsAddOfLE R] :
    w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ support w ⊆ M.E ↔
      M.Loopless ∧ ∃ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
        (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧
        ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = w := by
  constructor
  · rintro ⟨hw, hw₀, hs⟩
    obtain ⟨𝓕, h𝓕, hmem, c, hc, heq⟩ :=
      ((M.ground_finite.subset hs).image w).exists_sum_indicator_superlevel hw₀
    have hF (F) (h : F ∈ 𝓕) : F.Nonempty ∧ F ⊆ M.E := by
      obtain ⟨e, he, rfl⟩ := (hmem F).1 h
      exact ⟨⟨e, le_rfl⟩, fun x hx ↦ hs (he.trans_le hx).ne'⟩
    rw [← heq, sum_indicator_mem_bergmanFan_iff h𝓕 (fun F h ↦ (hF F h).2) hc] at hw
    exact ⟨hw.1, 𝓕, h𝓕, fun F h ↦ ⟨(hF F h).1, hw.2 F h⟩, c, hc, heq⟩
  · rintro ⟨hM, 𝓕, h𝓕, hF, c, hc, rfl⟩
    have hE := fun F h ↦ (hF F h).2.subset_ground
    refine ⟨(sum_indicator_mem_bergmanFan_iff h𝓕 hE hc).mpr ⟨hM, fun F h ↦ (hF F h).2⟩, ?_, ?_⟩
    · intro e
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun F h ↦ indicator_nonneg (fun _ _ ↦ (hc F h).le) e
    · intro e he
      obtain ⟨F, hF, heF⟩ := (Finset.sum_indicator_apply_ne_zero_iff (t := fun F ↦ F) hc).mp he
      exact hE F hF heF

/-- A nonnegative Bergman weight supported on the ground set is a positive indicator sum
on a unique flag of nonempty flats. This applies in particular to natural number weights. -/
theorem existsUnique_flag_sum_indicator_of_mem_bergmanFan [ExistsAddOfLE R]
    (hw : w ∈ M.bergmanFan R) (hw₀ : 0 ≤ w) (hs : support w ⊆ M.E) :
    ∃! 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = w := by
  obtain ⟨-, 𝓕, h𝓕, hF, c, hc, heq⟩ :=
    mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator.mp ⟨hw, hw₀, hs⟩
  refine ⟨𝓕, ⟨h𝓕, hF, c, hc, heq⟩, ?_⟩
  rintro 𝓖 ⟨h𝓖, hG, d, hd, hdw⟩
  exact h𝓖.eq_of_sum_indicator_eq h𝓕 (fun G h ↦ (hG G h).1) (fun F h ↦ (hF F h).1)
    hd hc (hdw.trans heq.symm)

/-- **A nonnegative weight of the Bergman fan is a flag weight.** Let `M` have finite ground set
`E`. A nonnegative weight `w` supported in `E` whose initial matroid is loopless is
`∑_{F ∈ 𝓕} c_F 1_F` for a flag `𝓕` of flats of `M`, with members contained in the support of `w`,
and positive coefficients `c_F`. -/
theorem exists_mem_flatFlags_of_mem_bergmanFan [ExistsAddOfLE R]
    (hw : w ∈ M.bergmanFan R) (h0 : 0 ≤ w)
    (hE : w.support ⊆ M.E) :
    ∃ 𝓕 ∈ M.flatFlags, (∀ F ∈ 𝓕, F ⊆ w.support) ∧
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  obtain ⟨hM, 𝓕, hchain, hflat, c, hc, hsum⟩ :=
    mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator.mp ⟨hw, h0, hE⟩
  refine ⟨𝓕, mem_flatFlags.2 ⟨hchain, fun F hF ↦ ⟨(hflat F hF).2, ?_⟩⟩, ?_, c, hc, hsum⟩
  · rw [M.loops_eq_empty]
    exact (hflat F hF).1.ne_empty
  · intro F hF e he
    rw [← hsum, mem_support, Finset.sum_indicator_apply_ne_zero_iff (t := fun F ↦ F) hc]
    exact ⟨F, hF, he⟩

end Weights

variable [Semiring R] [LinearOrder R] [IsOrderedRing R] [IsOrderedCancelAddMonoid R]
  {𝓕 : Finset (Set α)}

/-- For a loopless matroid with finite ground set, the flag cone of a chain of flats lies in the
Bergman fan: its initial matroids are loopless. -/
theorem flagCone_subset_bergmanFan [M.Loopless] (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hflat : ∀ F ∈ 𝓕, M.IsFlat F) : (flagCone R 𝓕 : Set (α → R)) ⊆ M.bergmanFan R := by
  intro w hw
  obtain ⟨𝓖, hsub, c, hc, rfl⟩ := mem_flagCone_iff_exists_subset.1 hw
  have h𝓖 := h𝓕.mono (Finset.coe_subset.2 hsub)
  exact (sum_indicator_mem_bergmanFan_iff h𝓖 (fun F hF ↦ (hflat F (hsub hF)).subset_ground)
    hc).2 ⟨inferInstance, fun F hF ↦ hflat F (hsub hF)⟩

variable [ExistsAddOfLE R]

/-- **The flag cones make up the nonnegative Bergman fan.** For a loopless matroid with finite
ground set `E`, the union of the flag cones of all flags of flats is the set of nonnegative
weights supported in `E` whose initial matroid is loopless. -/
theorem biUnion_flagCone_flatFlags [M.Loopless] :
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
theorem biUnion_flagCone_flatFlags_ground_mem [M.Loopless] (hE : M.E.Nonempty) :
    ⋃ 𝓕 ∈ {𝓕 ∈ M.flatFlags | M.E ∈ 𝓕}, (flagCone R 𝓕 : Set (α → R)) =
      {w | w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ w.support ⊆ M.E} := by
  classical
  rw [← biUnion_flagCone_flatFlags]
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
theorem biUnion_flagCone_flatFlags_ground_notMem [M.Loopless] (hE : M.E.Nonempty) :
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
    obtain ⟨𝓖, hsub, c, hc, rfl⟩ := mem_flagCone_iff_exists_subset.1 hw
    have h𝓖 := hchain.mono (Finset.coe_subset.2 hsub)
    have hz := mt (h𝓖.forall_sum_indicator_apply_ne_zero_iff hE
      (fun G hG ↦ (hflat G (hsub hG)).1.subset_ground) hc).1 (fun h ↦ hE𝓕 (hsub h))
    push Not at hz
    exact hz
  · obtain ⟨𝓕, h𝓕, hF, c, hc, hsum⟩ := exists_mem_flatFlags_of_mem_bergmanFan hw h0 hsupp
    refine ⟨𝓕, ⟨h𝓕, fun hE𝓕 ↦ ?_⟩, mem_flagCone_iff.2 ⟨c, fun F hF ↦ (hc F hF).le, hsum⟩⟩
    exact hF _ hE𝓕 he hwe

end Matroid
