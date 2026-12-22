/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Set.Card
import TauCeti.Topology.Instances.Real.SeparatingGrid
import TauCeti.Topology.Order.Sublevel

/-!
# Critical points in compact bands and critical-band cuts

Above and below a regular value, the critical points of a `C¹` function in a compact band stay a
positive distance away in value, so a band starting or ending at a regular value begins or ends
with a collar free of critical points. For a Morse function, a compact band around a value `c` has
no other critical values sufficiently close to `c`, and a compact band between regular values holds
finitely many critical levels, along which properties of the band can be proved one level at a time
(`TauCeti.IsMorse.band_induction`). The same induction runs over the critical values of any
continuous function whose compact band holds finitely many of them, as for a Morse–Bott function,
whose critical set may be infinite (`TauCeti.band_induction_of_finite_image_criticalPoints`).

On a compact manifold the values of a continuous function with finitely many critical values — in
particular a Morse function — can be cut at regular values into bands containing at most one
critical value each: by a strictly increasing `ℤ`-indexed sequence of regular values, starting below
and ending above all values of `f`, into critical bands, and by finitely many monotone regular
values. Negating a Morse function reflects a compact band `[a, b]` between regular values to
`[-b, -a]` and complements Morse indices within the band.

## Main declarations

* `TauCeti.criticalPoints_inter_preimage_Ico_eq_Icc` and
  `TauCeti.criticalPoints_inter_preimage_Ioc_eq_Icc`: a regular endpoint carries no critical point,
  so half-open and closed bands hold the same critical points.
* `TauCeti.IsMorse.setOf_neg_band_eq`: the critical points of index `i` of `-f` with values in
  `(-b, -a]` are those of `f` with values in `[a, b)` and complementary index `dim M - i`.
* `TauCeti.IsMorse.neg_band`: if `f` is Morse, `f ⁻¹' [a, b]` is compact and `a`, `b` are regular
  values of `f`, then `-f` is Morse, `(-f) ⁻¹' [-b, -a]` is compact and `-b`, `-a` are regular
  values of `-f`.
* `TauCeti.exists_mem_Ioc_forall_notMem_criticalPoints` and
  `TauCeti.exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero`: a compact band starting at a regular
  value begins with a compact collar free of critical points.
* `TauCeti.exists_mem_Ico_forall_notMem_criticalPoints` and
  `TauCeti.exists_mem_Ico_isCompact_forall_mfderiv_ne_zero`: a compact band ending at a regular
  value ends with a compact collar free of critical points.
* `TauCeti.exists_criticalPoints_inter_preimage_Icc_subset_of_finite_image`: a band with finitely
  many critical values shrinks to one with no critical values different from its centre.
* `ContinuousOn.eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset`:
  for all small positive widths, every critical point in the smaller band has value `c`
  and the coordinate balls fit uniformly over compact parameter spaces.
* `TauCeti.IsMorse.exists_criticalPoints_inter_preimage_Icc_subset`: in a compact band around `c`,
  a Morse function has no critical values close to `c` other than `c` itself.
* `TauCeti.IsMorse.band_induction`: a property of compact bands between regular values follows from
  its validity across bands without critical points, across single critical levels, and along
  triples of levels.
* `TauCeti.IsCriticalBand` and `TauCeti.IsCriticalBandCut`: compact bands with at most one critical
  value, strictly inside, and sequences of values cutting `f` into such bands, which are strictly
  increasing (`TauCeti.IsCriticalBandCut.strictMono`), with
  `TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints` and
  `TauCeti.IsMorse.exists_isCriticalBandCut`: on a compact manifold a critical-band cut exists for
  a function with finitely many critical values, such as a Morse function, starting below and ending
  above all values of `f`. Conversely, any such cut gives compactness of the manifold
  (`TauCeti.IsCriticalBandCut.compactSpace_of_bounds`).
* `TauCeti.exists_monotone_isCriticalBand_of_finite_image_criticalPoints`: the same cut indexed by
  `ℕ`, at regular values.
* `TauCeti.band_induction_of_finite_image_criticalPoints`: a property of a compact band between
  regular values holding finitely many critical values follows from its validity across bands
  without critical points, across critical bands, and along triples of levels.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963, §2.
-/

public section

open Function Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

/-- No critical point has a regular value `b`, so the critical points with values in `[a, b)` are
those with values in `[a, b]`. -/
theorem criticalPoints_inter_preimage_Ico_eq_Icc {a b : ℝ} (hb : IsRegularValue I 𝓘(ℝ) f b) :
    criticalPoints I f ∩ f ⁻¹' Ico a b = criticalPoints I f ∩ f ⁻¹' Icc a b := by
  rw [← Icc_sdiff_right, preimage_sdiff, inter_sdiff_distrib_left, sdiff_eq_left, disjoint_left]
  rintro x - ⟨hx, rfl⟩
  exact isRegularValue_iff_notMem_image_criticalPoints.1 hb ⟨x, hx, rfl⟩

/-- No critical point has a regular value `a`, so the critical points with values in `(a, b]` are
those with values in `[a, b]`. -/
theorem criticalPoints_inter_preimage_Ioc_eq_Icc {a b : ℝ} (ha : IsRegularValue I 𝓘(ℝ) f a) :
    criticalPoints I f ∩ f ⁻¹' Ioc a b = criticalPoints I f ∩ f ⁻¹' Icc a b := by
  rw [← Icc_sdiff_left, preimage_sdiff, inter_sdiff_distrib_left, sdiff_eq_left, disjoint_left]
  rintro x - ⟨hx, rfl⟩
  exact isRegularValue_iff_notMem_image_criticalPoints.1 ha ⟨x, hx, rfl⟩

/-- The critical points of index `i` of `-f` with values in `(-b, -a]` are the critical points of
`f` with values in `[a, b)` and complementary index `dim M - i`. -/
theorem IsMorse.setOf_neg_band_eq (hf : IsMorse I f) (a b : ℝ) (i : ℕ) :
    {x ∈ criticalPoints I (-f) ∩ (-f) ⁻¹' Ioc (-b) (-a) | manifoldMorseIndex I (-f) x = i} =
      {x ∈ criticalPoints I f ∩ f ⁻¹' Ico a b |
        manifoldMorseIndex I f x + i = Module.finrank ℝ E} := by
  ext x
  simp only [criticalPoints_neg, mem_ofPred_eq, mem_inter_iff, mem_preimage, Pi.neg_apply,
    mem_Ioc, mem_Ico, neg_lt_neg_iff, neg_le_neg_iff]
  constructor <;> rintro ⟨⟨hx, h₁, h₂⟩, h₃⟩ <;>
  · have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    exact ⟨⟨hx, h₂, h₁⟩, by omega⟩

/-- If `f` is a Morse function on all of `M` whose band `f ⁻¹' [a, b]` is compact and whose
endpoints `a` and `b` are regular values, then `-f` is a Morse function on all of `M` whose band
`(-f) ⁻¹' [-b, -a]` is compact and whose endpoints `-b` and `-a` are regular values. -/
theorem IsMorse.neg_band (hf : IsMorse I f) {a b : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) :
    IsMorse I (-f) ∧ IsCompact ((-f) ⁻¹' Icc (-b) (-a)) ∧ IsRegularValue I 𝓘(ℝ) (-f) (-b) ∧
      IsRegularValue I 𝓘(ℝ) (-f) (-a) :=
  ⟨hf.neg, by rwa [preimage_neg_Icc_neg], isRegularValue_neg_iff.2 (by rwa [neg_neg]),
    isRegularValue_neg_iff.2 (by rwa [neg_neg])⟩

/-! ### Regular collars and isolated critical values -/

section IsManifold

variable [IsManifold I 1 M]

/-- **A regular value has a collar without critical points above it.** If `f` is `C¹`, `a < b`,
the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`, then for some `a' ∈ (a, b]` the
band `f⁻¹[a, a']` contains no critical point of `f`. -/
theorem exists_mem_Ioc_forall_notMem_criticalPoints (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ}
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Ioc a b, ∀ x ∈ criticalPoints I f, f x ∉ Icc a a' := by
  rw [isRegularValue_iff_notMem_image_criticalPoints] at ha
  have hS : IsCompact (criticalPoints I f ∩ f ⁻¹' Icc a b) :=
    hcompact.inter_left (isClosed_criticalPoints hf)
  rcases (criticalPoints I f ∩ f ⁻¹' Icc a b).eq_empty_or_nonempty with hS₀ | hSne
  · exact ⟨b, ⟨hab, le_rfl⟩, fun x hx hxab ↦ hS₀.subset ⟨hx, hxab⟩⟩
  -- Stop halfway to the lowest critical value of the band, which lies strictly above `a`.
  obtain ⟨p, ⟨hp, hpab⟩, hpmin⟩ := hS.exists_isMinOn hSne hf.continuous.continuousOn
  have hap : a < f p := hpab.1.lt_of_ne fun h ↦ ha ⟨p, hp, h.symm⟩
  refine ⟨(a + f p) / 2, ⟨by linarith, by linarith [hpab.2]⟩, fun x hx hxa ↦ ?_⟩
  have hpx := isMinOn_iff.1 hpmin x ⟨hx, hxa.1, by linarith [hxa.2, hpab.2]⟩
  linarith [hxa.2]

/-- **A regular value has a compact collar without critical points above it.** If `f` is `C¹`,
`a < b`, the band `f⁻¹[a, b]` is compact and `a` is a regular value of `f`, then for some
`a' ∈ (a, b]` the band `f⁻¹[a, a']` is compact and `f` has nonzero derivative on it. This is the
form of `TauCeti.exists_mem_Ioc_forall_notMem_criticalPoints` consumed by the gradient-like flow. -/
theorem exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ}
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a) :
    ∃ a' ∈ Ioc a b, IsCompact (f ⁻¹' Icc a a') ∧
      ∀ x, a ≤ f x → f x ≤ a' → mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  obtain ⟨a', ha', h⟩ := exists_mem_Ioc_forall_notMem_criticalPoints hf hab hcompact ha
  exact ⟨a', ha', hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
    (preimage_mono (Icc_subset_Icc_right ha'.2)), fun x hxa hxb h0 ↦
      h x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0) ⟨hxa, hxb⟩⟩

/-- **A regular value has a collar without critical points below it.** If `f` is `C¹`, `a < b`,
the band `f⁻¹[a, b]` is compact and `b` is a regular value of `f`, then for some `b' ∈ [a, b)` the
band `f⁻¹[b', b]` contains no critical point of `f`. -/
theorem exists_mem_Ico_forall_notMem_criticalPoints (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ}
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (hb : IsRegularValue I 𝓘(ℝ) f b) :
    ∃ b' ∈ Ico a b, ∀ x ∈ criticalPoints I f, f x ∉ Icc b' b := by
  -- Apply the collar above a regular value to `-f`, whose band `[-b, -a]` starts at `-b`.
  obtain ⟨a', ⟨ha'₁, ha'₂⟩, h⟩ := exists_mem_Ioc_forall_notMem_criticalPoints
    (f := -f) (contDiff_neg.comp_contMDiff hf) (neg_lt_neg hab) (by rwa [preimage_neg_Icc_neg])
    (isRegularValue_neg_iff.2 (by rwa [neg_neg]))
  refine ⟨-a', ⟨le_neg.2 ha'₂, neg_lt.2 ha'₁⟩, fun x hx hxb ↦ h x (by rwa [criticalPoints_neg]) ?_⟩
  exact ⟨neg_le_neg hxb.2, neg_le.2 hxb.1⟩

/-- **A regular value has a compact collar without critical points below it.** If `f` is `C¹`,
`a < b`, the band `f⁻¹[a, b]` is compact and `b` is a regular value of `f`, then for some
`b' ∈ [a, b)` the band `f⁻¹[b', b]` is compact and `f` has nonzero derivative on it. -/
theorem exists_mem_Ico_isCompact_forall_mfderiv_ne_zero (hf : ContMDiff I 𝓘(ℝ) 1 f) {a b : ℝ}
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (hb : IsRegularValue I 𝓘(ℝ) f b) :
    ∃ b' ∈ Ico a b, IsCompact (f ⁻¹' Icc b' b) ∧
      ∀ x, b' ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  obtain ⟨b', hb', h⟩ := exists_mem_Ico_forall_notMem_criticalPoints hf hab hcompact hb
  exact ⟨b', hb', hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
    (preimage_mono (Icc_subset_Icc_left hb'.1)), fun x hxa hxb h0 ↦
      h x (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0) ⟨hxa, hxb⟩⟩

end IsManifold

/-- If a band contains finitely many critical values, a smaller band excludes all
critical values different from its centre. -/
theorem exists_criticalPoints_inter_preimage_Icc_subset_of_finite_image {c δ : ℝ}
    (hδ : 0 < δ) (hfin : (f '' (criticalPoints I f ∩ f ⁻¹' Icc (c - δ) (c + δ))).Finite) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} := by
  obtain ⟨ε, hε, hsub, hiso⟩ := exists_pos_image_closedBall_subset (g := id) (x := c)
    continuousAt_id (W := Icc (c - δ) (c + δ))
    (Icc_mem_nhds (sub_lt_self c hδ) (lt_add_of_pos_right c hδ)) hfin
  rw [Set.image_id, Real.closedBall_eq_Icc] at hsub
  rw [Real.closedBall_eq_Icc] at hiso
  have hend := hsub (right_mem_Icc.mpr ((sub_le_self c hε.le).trans (le_add_of_nonneg_right hε.le)))
  exact ⟨ε, hε, le_of_add_le_add_left hend.2, fun y ⟨hy, hyε⟩ ↦
    hiso (f y) hyε ⟨y, ⟨hy, hsub hyε⟩, rfl⟩⟩

section

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {c δ : ℝ} {ι P : Type*} [Finite ι] [TopologicalSpace P] [CompactSpace P]

-- For the uniform width statement see also sqrt-of-2,
-- Tau Ceti #42977 (statement reference), commit
-- https://github.com/TauCetiProject/TauCeti/commit/39bd6433136d5b0f9abdd15b1f8af90a91a81781.
/-- Suppose `f` is continuous on a compact band containing finitely many critical values.
For all small positive widths, the smaller band is compact and every critical point in it
has value `c`. Balls of any radius tending to zero fit in the prescribed joint neighbourhoods
uniformly over the compact parameter space and the finite set of labels. -/
theorem
    _root_.ContinuousOn.eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset
    (hf : ContinuousOn f (f ⁻¹' Icc (c - δ) (c + δ)))
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (hfin : (f '' (criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - δ) (c + δ))).Finite)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    {F : Type*} [PseudoMetricSpace F] {z : F} {U : ι → Set (P × F)}
    (hU : ∀ i p, U i ∈ 𝓝 (p, z)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ δ ∧ IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) ∧
      criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} ∧
      ∀ i, univ ×ˢ closedBall z (r ε) ⊆ U i := by
  obtain ⟨a, ha, haδ, hcrit⟩ :=
    exists_criticalPoints_inter_preimage_Icc_subset_of_finite_image hδ hfin
  have hfit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, univ ×ˢ closedBall z (r ε) ⊆ U i :=
    eventually_all.2 fun i ↦ hr.eventually
      (isCompact_univ.eventually_prod_closedBall_subset fun p _ ↦ hU i p)
  filter_upwards [Ioc_mem_nhdsGT ha, hfit] with ε hε hballs
  have hεδ := hε.2.trans haδ
  have hsub := preimage_mono (f := f)
    (Icc_subset_Icc (sub_le_sub_left hεδ c) (add_le_add_right hεδ c))
  exact ⟨hε.1, hεδ,
    inter_eq_self_of_subset_right hsub ▸ hcompact.inter_preimage hf isClosed_Icc,
    fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (sub_le_sub_left hε.2 c)
      (add_le_add_right hε.2 c) hx.2⟩, hballs⟩

end

/-- **Critical values are isolated in a compact band.** If the band `f⁻¹[c - δ, c + δ]` of a Morse
function is compact, then for some `0 < ε ≤ δ` the only critical points in the band
`f⁻¹[c - ε, c + ε]` are those on the level `f⁻¹(c)`. -/
theorem IsMorse.exists_criticalPoints_inter_preimage_Icc_subset [IsManifold I 1 M]
    (hf : IsMorse I f) {c δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} :=
  exists_criticalPoints_inter_preimage_Icc_subset_of_finite_image hδ
    ((hf.finite_criticalPoints_inter hcompact).image f)

/-! ### Critical-band cuts -/

variable (I) in
/-- The band `f⁻¹[s, t]` is a **critical band** of `f` when it is compact and contains at most one
critical value of `f`, which lies strictly between `s` and `t` (so in particular `s < t`). -/
structure IsCriticalBand (f : M → ℝ) (s t : ℝ) : Prop where
  /-- The band is compact. -/
  isCompact : IsCompact (f ⁻¹' Icc s t)
  /-- The band contains at most one critical value, lying strictly between `s` and `t`. -/
  exists_mem_Ioo_forall_eq : ∃ c ∈ Ioo s t, ∀ x ∈ criticalPoints I f, f x ∈ Icc s t → f x = c

variable (I) in
/-- A **critical-band cut** of `f` is a sequence of values `a : ℤ → ℝ` such that each band
`f⁻¹[a q, a (q + 1)]` is a critical band of `f`: it is compact and contains at most one critical
value, lying strictly between `a q` and `a (q + 1)`. Such a sequence is strictly increasing
(`TauCeti.IsCriticalBandCut.strictMono`), and the sublevels `q ↦ {f ≤ a q}` form the
critical-band filtration of `M`. -/
structure IsCriticalBandCut (f : M → ℝ) (a : ℤ → ℝ) : Prop where
  /-- Each band between consecutive cut values is a critical band. -/
  isCriticalBand (q : ℤ) : IsCriticalBand I f (a q) (a (q + 1))

/-- The ends of a critical band are in increasing order, since the band has a value strictly
between them. -/
theorem IsCriticalBand.lt {s t : ℝ} (h : IsCriticalBand I f s t) : s < t := by
  obtain ⟨_, hc, _⟩ := h.exists_mem_Ioo_forall_eq
  exact hc.1.trans hc.2

/-- The lower end of a critical band is a regular value, since any critical value in the band
lies strictly inside it. -/
theorem IsCriticalBand.isRegularValue_left {s t : ℝ} (h : IsCriticalBand I f s t) :
    IsRegularValue I 𝓘(ℝ) f s := by
  obtain ⟨c, hc, hcrit⟩ := h.exists_mem_Ioo_forall_eq
  exact isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hfx⟩ ↦
    hc.1.ne <| hfx.symm.trans <| hcrit x hx ⟨hfx.ge, hfx.le.trans h.lt.le⟩

/-- The upper end of a critical band is a regular value, since any critical value in the band
lies strictly inside it. -/
theorem IsCriticalBand.isRegularValue_right {s t : ℝ} (h : IsCriticalBand I f s t) :
    IsRegularValue I 𝓘(ℝ) f t := by
  obtain ⟨c, hc, hcrit⟩ := h.exists_mem_Ioo_forall_eq
  exact isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hfx⟩ ↦
    hc.2.ne' <| hfx.symm.trans <| hcrit x hx ⟨h.lt.le.trans hfx.ge, hfx.le⟩

/-- The values of a critical-band cut are strictly increasing. -/
theorem IsCriticalBandCut.strictMono {a : ℤ → ℝ} (h : IsCriticalBandCut I f a) : StrictMono a :=
  strictMono_int_of_lt_succ fun q ↦ (h.isCriticalBand q).lt

/-- The values of a critical-band cut are monotone. -/
theorem IsCriticalBandCut.monotone {a : ℤ → ℝ} (h : IsCriticalBandCut I f a) : Monotone a :=
  h.strictMono.monotone

/-- If one cut value lies below every value of `f` and another bounds `f` above, then the
intervening compact bands cover the manifold. -/
theorem IsCriticalBandCut.compactSpace_of_bounds {a : ℤ → ℝ} (ha : IsCriticalBandCut I f a)
    {q₀ q₁ : ℤ} (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁) : CompactSpace M := by
  have hsub : ∀ q, q₀ ≤ q → IsCompact (f ⁻¹' Iic (a q)) := by
    apply Int.leInduction
    · have hempty : f ⁻¹' Iic (a q₀) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ (hq₀ x).not_ge hx
      exact hempty ▸ isCompact_empty
    · intro q _ ih
      rw [← Iic_union_Icc_eq_Iic (ha.isCriticalBand q).lt.le, preimage_union]
      exact ih.union (ha.isCriticalBand q).isCompact
  have htop : f ⁻¹' Iic (a (max q₀ q₁)) = univ :=
    eq_univ_of_forall fun x ↦ (hq₁ x).trans (ha.monotone (le_max_right ..))
  exact isCompact_univ_iff.mp (htop ▸ hsub _ (le_max_left ..))

/-- **Induction over the critical values of a compact band.** Let `f` be continuous, and let
`a ≤ b` be regular values of `f` such that the band `f⁻¹[a, b]` is compact and holds only finitely
many critical values. A property of bands holds for `f⁻¹[a, b]` if it holds across compact bands
without critical points, across critical bands (`TauCeti.IsCriticalBand`), and along triples of
levels.

The critical set may be infinite, as for a Morse–Bott function; `TauCeti.IsMorse.band_induction`
is derived from it. -/
theorem band_induction_of_finite_image_criticalPoints (hf : Continuous f)
    {P : ∀ s t : ℝ, s ≤ t → Prop} {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)
    (hfin : (f '' (criticalPoints I f ∩ f ⁻¹' Icc a b)).Finite)
    (hregular : ∀ s t (hst : s ≤ t), IsCompact (f ⁻¹' Icc s t) →
      (∀ x ∈ criticalPoints I f, f x ∉ Icc s t) → P s t hst)
    (hband : ∀ s t (hst : IsCriticalBand I f s t), P s t hst.lt.le)
    (htrans : ∀ s m t (hsm : s ≤ m) (hmt : m ≤ t), IsCompact (f ⁻¹' Icc s t) → P s m hsm →
      P m t hmt → P s t (hsm.trans hmt)) : P a b hab := by
  rw [isRegularValue_iff_notMem_image_criticalPoints] at ha hb
  have hcompact' {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) : IsCompact (f ⁻¹' Icc s t) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hf) (preimage_mono (Icc_subset_Icc hs ht))
  -- Induct on the number of critical values in `f⁻¹[a', b]`, cutting between the lowest two.
  suffices ∀ N : ℕ, ∀ a', a ≤ a' → ∀ hab : a' ≤ b,
      (f '' (criticalPoints I f ∩ f ⁻¹' Icc a' b)).ncard = N → a' ∉ f '' criticalPoints I f →
        P a' b hab
    from this _ a le_rfl hab rfl ha
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a' haa' hab hN ha
  set C := f '' (criticalPoints I f ∩ f ⁻¹' Icc a' b)
  have hCfin : C.Finite := hfin.subset (image_mono (inter_subset_inter_right _
    (preimage_mono (Icc_subset_Icc haa' le_rfl))))
  rcases C.eq_empty_or_nonempty with hC₀ | hCne
  · exact hregular a' b hab (hcompact' haa' le_rfl) fun x hx hxab ↦
      hC₀.subset ⟨x, ⟨hx, hxab⟩, rfl⟩
  -- The lowest critical value `c` lies strictly inside the band, whose ends are regular.
  obtain ⟨c, hcC, hcmin⟩ := hCfin.isCompact.exists_isLeast hCne
  obtain ⟨p, ⟨hp, hpab⟩, rfl⟩ := hcC
  have hac : a' < f p := hpab.1.lt_of_ne fun h ↦ ha ⟨p, hp, h.symm⟩
  have hcb : f p < b := hpab.2.lt_of_ne fun h ↦ hb ⟨p, hp, h⟩
  have hmemC {x : M} (hx : x ∈ criticalPoints I f) (hxab : f x ∈ Icc a' b) : f x ∈ C :=
    ⟨x, ⟨hx, hxab⟩, rfl⟩
  rcases (C \ {f p}).eq_empty_or_nonempty with hD₀ | hDne
  · -- The band holds the single critical value `f p`, so it is a critical band.
    refine hband a' b ⟨hcompact' haa' le_rfl, f p, ⟨hac, hcb⟩, fun x hx hxab ↦ ?_⟩
    by_contra hne
    exact hD₀.subset ⟨hmemC hx hxab, hne⟩
  -- Otherwise cut halfway between `f p` and the next critical value `c'`.
  obtain ⟨c', ⟨hc'C, hc'ne⟩, hc'min⟩ := (hCfin.sdiff (t := {f p})).isCompact.exists_isLeast hDne
  have hcc' : f p < c' := (hcmin hc'C).lt_of_ne fun h ↦ hc'ne h.symm
  have hc'b : c' ≤ b := (image_preimage_subset f _ (image_mono inter_subset_right hc'C)).2
  obtain ⟨m, hpm, hmc'⟩ : ∃ m, f p < m ∧ m < c' := ⟨(f p + c') / 2, by linarith, by linarith⟩
  -- A critical value in `[a', m]` other than `f p` would be a critical value below `c'`.
  have hbelow {x : M} (hx : x ∈ criticalPoints I f) (hxa : a' ≤ f x) (hxm : f x ≤ m) :
      f x = f p := by
    by_contra hne
    have := hc'min ⟨hmemC hx ⟨hxa, by linarith⟩, hne⟩
    linarith
  have hlow : P a' m (by linarith) :=
    hband a' m ⟨hcompact' haa' (by linarith), f p, ⟨hac, by linarith⟩,
      fun x hx hxI ↦ hbelow hx hxI.1 hxI.2⟩
  -- The upper band `f⁻¹[m, b]` misses `f p`, so it holds fewer critical values.
  have hm : m ∉ f '' criticalPoints I f := fun ⟨x, hx, hxm⟩ ↦ by
    linarith [hbelow hx (by linarith) hxm.le]
  have hlt : (f '' (criticalPoints I f ∩ f ⁻¹' Icc m b)).ncard < N := by
    rw [← hN]
    refine ncard_lt_ncard ⟨image_mono (inter_subset_inter_right _
      (preimage_mono (Icc_subset_Icc (by linarith) le_rfl))), fun h ↦ ?_⟩ hCfin
    obtain ⟨x, ⟨-, hx⟩, hxp⟩ := h (mem_image_of_mem f ⟨hp, hpab⟩)
    linarith [hx.1]
  have hup : P m b (by linarith) := ih _ hlt m (by linarith) _ rfl hm
  exact htrans a' m b _ _ (hcompact' haa' le_rfl) hlow hup

/-- **Induction over the critical levels of a compact band.** Let `f` be a Morse function and
`a ≤ b` regular values of `f` with compact band `f⁻¹[a, b]`. A property `P s t` of intervals holds
for `[a, b]` if it holds across every compact band `f⁻¹[s, t]` without critical points, across
some `[c - ε, c + ε]` inside any compact band `f⁻¹[c - δ, c + δ]` around a critical value
`c ∈ (a, b)`, and passes from `[s, m]` and `[m, t]` to `[s, t]` when `f⁻¹[s, t]` is compact.

This is `TauCeti.band_induction_of_finite_image_criticalPoints` for the property of subbands of
`[a, b]`: a critical band around `c` splits into `[c - ε, c + ε]` and two bands without critical
points. This is the induction along which Milnor's cell attachments across single critical levels
assemble into statements about a whole band. -/
theorem IsMorse.band_induction [IsManifold I 1 M] (hf : IsMorse I f) {P : ∀ s t : ℝ, s ≤ t → Prop}
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)
    (hregular : ∀ s t (hst : s ≤ t), IsCompact (f ⁻¹' Icc s t) →
      (∀ x ∈ criticalPoints I f, f x ∉ Icc s t) → P s t hst)
    (hlevel : ∀ p ∈ criticalPoints I f, a < f p → f p < b → ∀ δ, 0 < δ →
      IsCompact (f ⁻¹' Icc (f p - δ) (f p + δ)) →
        ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ P (f p - ε) (f p + ε) (by linarith))
    (htrans : ∀ s m t (hsm : s ≤ m) (hmt : m ≤ t), IsCompact (f ⁻¹' Icc s t) → P s m hsm →
      P m t hmt → P s t (hsm.trans hmt)) : P a b hab := by
  have hfc : Continuous f := hf.contMDiff.continuous
  refine band_induction_of_finite_image_criticalPoints (I := I)
    (P := fun s t hst ↦ a ≤ s → t ≤ b → P s t hst) hfc hab hcompact ha hb
    ((hf.finite_criticalPoints_inter hcompact).image f)
    (fun s t hst hcompact hcrit _ _ ↦ hregular s t hst hcompact hcrit) ?_
    (fun s m t hsm hmt hcompact h₁ h₂ has htb ↦
      htrans s m t hsm hmt hcompact (h₁ has (hmt.trans htb)) (h₂ (has.trans hsm) htb))
    le_rfl le_rfl
  rintro s t ⟨hcompact, c, ⟨hsc, hct⟩, hcrit⟩ has htb
  by_cases hp : ∃ p ∈ criticalPoints I f, f p ∈ Icc s t
  swap
  · exact hregular s t _ hcompact fun x hx hxI ↦ hp ⟨x, hx, hxI⟩
  obtain ⟨p, hp, hpI⟩ := hp
  obtain rfl := hcrit p hp hpI
  have hcompact' {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t) : IsCompact (f ⁻¹' Icc u v) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hfc) (preimage_mono (Icc_subset_Icc hu hv))
  -- Some `[c - δ, c + δ]` lies in `[s, t]`, and `P` holds on some `[c - ε, c + ε]` inside it.
  have hδ := half_pos (lt_min (sub_pos.2 hsc) (sub_pos.2 hct))
  have h₁ := min_le_left (f p - s) (t - f p)
  have h₂ := min_le_right (f p - s) (t - f p)
  obtain ⟨ε, hε, hεδ, hmid⟩ := hlevel p hp (has.trans_lt hsc) (hct.trans_le htb) _ hδ
    (hcompact' (by linarith) (by linarith))
  -- Off the level `c` the band holds no critical value.
  have hlow : P s (f p - ε) (by linarith) :=
    hregular _ _ _ (hcompact' le_rfl (by linarith)) fun x hx hxI ↦ by
      linarith [hcrit x hx ⟨hxI.1, by linarith [hxI.2]⟩, hxI.2]
  have hup : P (f p + ε) t (by linarith) :=
    hregular _ _ _ (hcompact' (by linarith) le_rfl) fun x hx hxI ↦ by
      linarith [hcrit x hx ⟨by linarith [hxI.1], hxI.2⟩, hxI.1]
  exact htrans _ _ _ _ _ hcompact
    (htrans _ _ _ _ _ (hcompact' le_rfl (by linarith)) hlow hmid) hup

section Diffeomorph

variable {F G M' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M'] [ChartedSpace G M'] {n : WithTop ℕ∞}
  {f' : M' → ℝ}

/-- **Critical bands under a diffeomorphism.** If `σ : M → M'` is a `C^n` diffeomorphism with
`1 ≤ n` and `f'⁻¹[s, t]` is a critical band of `f'`, then `(f' ∘ σ)⁻¹[s, t] = σ⁻¹(f'⁻¹[s, t])` is a
critical band of `f' ∘ σ`, with the same critical value: `σ` is a homeomorphism matching the
critical points of `f' ∘ σ` with those of `f'`. -/
theorem IsCriticalBand.comp_diffeomorph (σ : M ≃ₘ^n⟮I, J⟯ M') (hn : 1 ≤ n) {s t : ℝ}
    (h : IsCriticalBand J f' s t) : IsCriticalBand I (f' ∘ σ) s t := by
  obtain ⟨c, hc, hcrit⟩ := h.exists_mem_Ioo_forall_eq
  exact ⟨σ.toHomeomorph.isCompact_preimage.2 h.isCompact, c, hc, fun x hx hfx ↦
    hcrit (σ x) (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff hn).1 hx) hfx⟩

/-- **Critical-band cuts under a diffeomorphism.** If `σ : M → M'` is a `C^n` diffeomorphism with
`1 ≤ n`, every critical-band cut of `f'` is a critical-band cut of `f' ∘ σ`. -/
theorem IsCriticalBandCut.comp_diffeomorph {a : ℤ → ℝ} (σ : M ≃ₘ^n⟮I, J⟯ M') (hn : 1 ≤ n)
    (h : IsCriticalBandCut J f' a) : IsCriticalBandCut I (f' ∘ σ) a :=
  ⟨fun q ↦ (h.isCriticalBand q).comp_diffeomorph σ hn⟩

end Diffeomorph

/-- **Critical-band cuts exist on compact manifolds with finitely many critical values.** A
continuous function `f` on a compact manifold with finitely many critical values has a
critical-band cut `a : ℤ → ℝ` which starts below and ends above all values of `f`, so that the
filtration `q ↦ {f ≤ a q}` is finite. -/
theorem exists_isCriticalBandCut_of_finite_image_criticalPoints [CompactSpace M]
    (hf : Continuous f) (hfin : (f '' criticalPoints I f).Finite) :
    ∃ a : ℤ → ℝ, IsCriticalBandCut I f a ∧ (∃ q₀, ∀ x, a q₀ < f x) ∧ ∃ q₁, ∀ x, f x ≤ a q₁ := by
  -- Cut at the points of a grid separating the critical values.
  obtain ⟨a, ha, hbot, htop, hreg, hsub⟩ := hfin.exists_strictMono_notMem_subsingleton_inter_Icc
  obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
  obtain ⟨m', hm'⟩ := (isCompact_range hf).bddAbove
  obtain ⟨q₀, hq₀⟩ := (hbot.eventually (eventually_lt_atBot m)).exists
  obtain ⟨q₁, hq₁⟩ := (htop.eventually (eventually_ge_atTop m')).exists
  refine ⟨a, ⟨fun q ↦ ⟨(isClosed_Icc.preimage hf).isCompact, ?_⟩⟩,
    ⟨q₀, fun x ↦ hq₀.trans_le (hm (mem_range_self x))⟩,
    ⟨q₁, fun x ↦ (hm' (mem_range_self x)).trans hq₁⟩⟩
  by_cases hx : ∃ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1))
  · obtain ⟨x, hx, hfx⟩ := hx
    have hxC : f x ∈ f '' criticalPoints I f := mem_image_of_mem f hx
    exact ⟨f x, ⟨hfx.1.lt_of_ne fun h ↦ hreg q (by rwa [h]),
      hfx.2.lt_of_ne fun h ↦ hreg (q + 1) (by rwa [← h])⟩,
      fun y hy hfy ↦ hsub q ⟨mem_image_of_mem f hy, hfy⟩ ⟨hxC, hfx⟩⟩
  · push Not at hx
    have := ha (lt_add_one q)
    exact ⟨(a q + a (q + 1)) / 2, ⟨by linarith, by linarith⟩,
      fun y hy hfy ↦ absurd hfy (hx y hy)⟩

/-- **Critical-band cuts indexed by `ℕ`.** A continuous function `f` with finitely many critical
values on a compact manifold can be cut at regular values `s 0 ≤ s 1 ≤ ⋯ ≤ s (N + 1)`, with
`s 0 < f ≤ s (N + 1)`, such that each band `f⁻¹[s j, s (j + 1)]` is a critical band. This is the
form of a critical-band cut (`TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints`)
taken by the Morse–Bott inequalities. -/
theorem exists_monotone_isCriticalBand_of_finite_image_criticalPoints [CompactSpace M]
    (hf : Continuous f) (hfin : (f '' criticalPoints I f).Finite) :
    ∃ (s : ℕ → ℝ) (N : ℕ), Monotone s ∧ (∀ x, s 0 < f x) ∧ (∀ x, f x ≤ s (N + 1)) ∧
      (∀ j, IsCriticalBand I f (s j) (s (j + 1))) ∧ ∀ j, IsRegularValue I 𝓘(ℝ) f (s j) := by
  obtain ⟨a, ha, ⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩ :=
    exists_isCriticalBandCut_of_finite_image_criticalPoints (I := I) hf hfin
  have hband (j : ℕ) : IsCriticalBand I f (a (q₀ + j)) (a (q₀ + (j + 1))) := by
    simpa [add_assoc] using ha.isCriticalBand (q₀ + j)
  refine ⟨fun j ↦ a (q₀ + j), (q₁ - q₀).toNat, fun j k hjk ↦ ha.monotone (by lia),
    fun x ↦ by simpa using hq₀ x, fun x ↦ (hq₁ x).trans (ha.monotone (by lia)), hband,
    fun j ↦ (hband j).isRegularValue_left⟩

/-- **Critical-band cuts exist for Morse functions on compact manifolds.** A Morse function `f` on
a compact manifold has a critical-band cut `a : ℤ → ℝ` which starts below and ends above all values
of `f`, so that the filtration `q ↦ {f ≤ a q}` is finite. -/
theorem IsMorse.exists_isCriticalBandCut [IsManifold I 1 M] [CompactSpace M] (hf : IsMorse I f) :
    ∃ a : ℤ → ℝ, IsCriticalBandCut I f a ∧ (∃ q₀, ∀ x, a q₀ < f x) ∧ ∃ q₁, ∀ x, f x ≤ a q₁ :=
  exists_isCriticalBandCut_of_finite_image_criticalPoints hf.contMDiff.continuous
    (hf.finite_criticalPoints.image f)

end TauCeti
