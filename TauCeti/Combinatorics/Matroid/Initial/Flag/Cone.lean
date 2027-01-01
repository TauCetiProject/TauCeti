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
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Proposition 2.9.
* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  J. Combin. Theory Ser. B 96 (2006): the fine subdivision of the Bergman fan into the cones of
  flags of flats.
-/

public section

open Set TauCeti

namespace Matroid

variable {α R : Type*} {M : Matroid α} [M.Finite]

section Semiring

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {𝓕 : Finset (Set α)}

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

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {w : α → R}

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
    -- Since `E` is not a member of the flag, some element of `E` lies in no member.
    have h := mt (hchain.forall_sum_indicator_apply_ne_zero_iff (c := fun _ ↦ (1 : ℕ)) hE
      (fun F hF ↦ (hflat F hF).1.subset_ground) fun _ _ ↦ Nat.one_pos).1 hE𝓕
    push Not at h
    obtain ⟨e, he, he0⟩ := h
    refine ⟨e, he, Function.notMem_support.1 fun hwe ↦
      (Finset.sum_indicator_apply_ne_zero_iff (t := fun F ↦ F) fun _ _ ↦ Nat.one_pos).2 ?_ he0⟩
    simpa using support_subset_of_mem_flagCone hw hwe
  · obtain ⟨𝓕, h𝓕, hF, c, hc, hsum⟩ := exists_mem_flatFlags_of_mem_bergmanFan hw h0 hsupp
    refine ⟨𝓕, ⟨h𝓕, fun hE𝓕 ↦ ?_⟩, mem_flagCone_iff.2 ⟨c, fun F hF ↦ (hc F hF).le, hsum⟩⟩
    exact hF _ hE𝓕 he hwe

end Matroid
