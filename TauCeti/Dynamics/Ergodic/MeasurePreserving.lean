/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Compact
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Restriction, finiteness, trimming and fixed points of measure-preserving maps

## Main results

* `MeasureTheory.MeasurePreserving.restrict_of_preimage_eq` and
  `MeasureTheory.MeasurePreserving.symm_restrict_of_preimage_eq` — a measure-preserving map, and
  the inverse of a measure-preserving measurable equivalence, preserve the measures restricted to
  `t = f ⁻¹' s` and `s`.
* `MeasureTheory.MeasurePreserving.isFiniteMeasure` — a finite source measure makes the target of
  a measure-preserving map finite.
* `MeasureTheory.MeasurePreserving.trim_comap` — a measure-preserving map preserves the measures
  trimmed to a target sub-σ-algebra and its pullback on the source.
* `MeasureTheory.MeasurePreserving.preimage_ae_eq_preimage_iff` — a measure-preserving map
  identifies almost-everywhere equality of null-measurable sets with that of their preimages.
* `MeasureTheory.MeasurePreserving.ae_eq_comp_of_ae_le_comp` — an a.e.-measurable extended-real
  function satisfying `h ≤ᵐ[μ] h ∘ T` on a finite measure space is a.e. `T`-invariant.
* `MeasureTheory.MeasurePreserving.isFixedPt_of_strictMono` — a strictly increasing map of a
  densely ordered space preserving a locally finite measure of full support fixes every point
  between two of its fixed points.
-/

public section

namespace MeasureTheory.MeasurePreserving

variable {α β : Type*} {m : MeasurableSpace β}
  [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f g : α → β}

/-- If `t = f ⁻¹' s` for a measurable `s`, a measure-preserving `f` is measure-preserving between
the restrictions of the measures to `t` and to `s`. -/
theorem restrict_of_preimage_eq (hf : MeasurePreserving f μ ν) {s : Set β} {t : Set α}
    (hs : MeasurableSet s) (hts : t = f ⁻¹' s) :
    MeasurePreserving f (μ.restrict t) (ν.restrict s) :=
  hts ▸ hf.restrict_preimage hs

/-- If `t = e ⁻¹' s`, the inverse of a measure-preserving measurable equivalence `e` is
measure-preserving between the restrictions of the measures to `s` and to `t`. -/
theorem symm_restrict_of_preimage_eq (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) {s : Set β}
    {t : Set α} (hts : t = e ⁻¹' s) : MeasurePreserving e.symm (ν.restrict s) (μ.restrict t) :=
  (hts ▸ he.restrict_preimage_emb e.measurableEmbedding s).symm e

/-- A finite source measure makes the target of a measure-preserving map finite. -/
theorem isFiniteMeasure [IsFiniteMeasure μ] (hf : MeasurePreserving f μ ν) : IsFiniteMeasure ν :=
  hf.map_eq ▸ Measure.isFiniteMeasure_map μ f

/-- A measure-preserving map also preserves the measures trimmed to a sub-σ-algebra of the target
and its pullback on the source. -/
theorem trim_comap (hg : MeasurePreserving g μ ν) (hm : m ≤ mβ) :
    @MeasurePreserving α β (m.comap g) m g
      (μ.trim ((MeasurableSpace.comap_mono hm).trans hg.measurable.comap_le)) (ν.trim hm) := by
  have hmeas : Measurable[m.comap g, m] g := measurable_iff_comap_le.mpr le_rfl
  refine @MeasurePreserving.mk α β (m.comap g) m g _ _ hmeas ?_
  refine @Measure.ext β m _ _ fun s hs ↦ ?_
  have hmg : m.comap g ≤ mα := (MeasurableSpace.comap_mono hm).trans hg.measurable.comap_le
  have hs' : MeasurableSet[m.comap g] (g ⁻¹' s) := ⟨s, hs, rfl⟩
  rw [Measure.map_apply hmeas hs, trim_measurableSet_eq hmg hs', trim_measurableSet_eq hm hs]
  exact hg.measure_preimage (hm s hs).nullMeasurableSet

/-- A measure-preserving map identifies almost-everywhere equality of null-measurable sets with that
of their preimages. -/
theorem preimage_ae_eq_preimage_iff (hf : MeasurePreserving f μ ν) {s t : Set β}
    (hs : NullMeasurableSet s ν) (ht : NullMeasurableSet t ν) :
    f ⁻¹' s =ᵐ[μ] f ⁻¹' t ↔ s =ᵐ[ν] t := by
  rw [ae_eq_set, ae_eq_set, ← Set.preimage_sdiff, ← Set.preimage_sdiff,
    hf.measure_preimage (hs.diff ht), hf.measure_preimage (ht.diff hs)]

section Invariance

open Filter

/-- An a.e.-measurable extended-real function `h` satisfying `h ≤ᵐ[μ] h ∘ T` under a
measure-preserving map `T` on a finite measure space is almost everywhere `T`-invariant. -/
theorem ae_eq_comp_of_ae_le_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {h : α → EReal}
    (hm : AEMeasurable h μ) (hle : h ≤ᵐ[μ] h ∘ T) : h ∘ T =ᵐ[μ] h := by
  let g := hm.mk h
  have hgle := hm.ae_eq_mk.symm.le.trans (hle.trans (hT.quasiMeasurePreserving.ae hm.ae_eq_mk.le))
  have hq : ∀ q : ℚ, ∀ᵐ x ∂μ, ((q : ℝ) : EReal) < g (T x) → ((q : ℝ) : EReal) < g x := fun q ↦ by
    let s : Set α := g ⁻¹' Set.Ioi ((q : ℝ) : EReal)
    have hs : MeasurableSet s := hm.measurable_mk measurableSet_Ioi
    have hnull1 : μ (s \ T ⁻¹' s) = 0 := measure_mono_null (t := {x | ¬ g x ≤ g (T x)})
      (fun _ hx hle' ↦ hx.2 (lt_of_lt_of_le hx.1 hle')) (ae_iff.mp hgle)
    have heq : μ (s ∩ T ⁻¹' s) + μ (s \ T ⁻¹' s) = μ (T ⁻¹' s ∩ s) + μ (T ⁻¹' s \ s) := by
      rw [measure_inter_add_sdiff s (hT.measurable hs),
        measure_inter_add_sdiff (T ⁻¹' s) hs, hT.measure_preimage hs.nullMeasurableSet]
    rw [hnull1, add_zero, Set.inter_comm s (T ⁻¹' s)] at heq
    filter_upwards [compl_mem_ae_iff.mpr ((ENNReal.add_right_inj (measure_ne_top μ _)).mp
      (heq.symm.trans (add_zero _).symm))] with x hx hTx
    by_contra h'
    exact hx ⟨hTx, h'⟩
  have hge : g ∘ T ≤ᵐ[μ] g := by
    filter_upwards [ae_all_iff.mpr hq] with x hx
    by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
    exact hq1.not_ge (hx q hq2).le
  exact (hT.quasiMeasurePreserving.ae_eq_comp hm.ae_eq_mk).trans
    ((EventuallyLE.antisymm hge hgle).trans hm.ae_eq_mk.symm)

end Invariance

section StrictMono

open Set Function

variable {α : Type*} [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
  [CompactIccSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {h : α → α}

/-- A strictly increasing map of a densely ordered space preserving a locally finite measure of
full support does not move a point `x` up when it fixes a point `y ≥ x`: otherwise the intervals
`[hⁿ(x), hⁿ⁺¹(x))` would be disjoint subsets of `[x, y]` of equal positive measure. -/
theorem apply_le_self_of_strictMono (hμ : MeasurePreserving h μ μ) (hh : StrictMono h) {x y : α}
    (hxy : x ≤ y) (hy : IsFixedPt h y) : h x ≤ x := by
  by_contra! hx
  set u : ℕ → α := fun n => h^[n] x
  have hu (n : ℕ) : u (n + 1) = h (u n) := iterate_succ_apply' h n x
  have hmono : Monotone u := (hh.strictMono_iterate_of_lt_map hx).monotone
  have hle (n : ℕ) : u n ≤ y := (hy.iterate n).eq ▸ hh.monotone.iterate n hxy
  have hpre (n : ℕ) : h ⁻¹' Ico (u (n + 1)) (u (n + 2)) = Ico (u n) (u (n + 1)) := by
    ext z
    simp only [mem_preimage, mem_Ico, hu (n + 1), hu n, hh.le_iff_le, hh.lt_iff_lt]
  have hmeas (n : ℕ) : μ (Ico (u n) (u (n + 1))) = μ (Ico x (h x)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hpre n, hμ.measure_preimage measurableSet_Ico.nullMeasurableSet]
  have hpos : μ (Ico x (h x)) ≠ 0 :=
    ((isOpen_Ioo.measure_pos μ (nonempty_Ioo.2 hx)).trans_le
      (measure_mono Ioo_subset_Ico_self)).ne'
  have hsub : (⋃ n, Ico (u n) (u (n + 1))) ⊆ Icc x y := iUnion_subset fun n z hz =>
    ⟨(hmono (Nat.zero_le n)).trans hz.1, (hz.2.trans_le (hle (n + 1))).le⟩
  have hunion := measure_iUnion (μ := μ) hmono.pairwise_disjoint_on_Ico_succ
    fun _ => measurableSet_Ico
  simp only [Order.succ_eq_add_one, hmeas, ENNReal.tsum_const_eq_top_of_ne_zero hpos] at hunion
  exact (isCompact_Icc.measure_lt_top (μ := μ)).ne (top_le_iff.1 (hunion ▸ measure_mono hsub))

/-- A strictly increasing map of a densely ordered space preserving a locally finite measure of
full support fixes every point lying between two of its fixed points. -/
theorem isFixedPt_of_strictMono (hμ : MeasurePreserving h μ μ) (hh : StrictMono h)
    {x y₁ y₂ : α} (h₁ : IsFixedPt h y₁) (h₂ : IsFixedPt h y₂) (hx₁ : y₁ ≤ x) (hx₂ : x ≤ y₂) :
    IsFixedPt h x := by
  -- The mirror inequality is the first one in the order dual.
  have : IsLocallyFiniteMeasure (α := αᵒᵈ) μ := ‹IsLocallyFiniteMeasure μ›
  have : Measure.IsOpenPosMeasure (X := αᵒᵈ) μ := ‹μ.IsOpenPosMeasure›
  exact (hμ.apply_le_self_of_strictMono hh hx₂ h₂).antisymm <|
    apply_le_self_of_strictMono (α := αᵒᵈ) (μ := μ) (h := OrderDual.toDual ∘ h ∘ OrderDual.ofDual)
      hμ hh.dual hx₁ h₁

end StrictMono

end MeasureTheory.MeasurePreserving
