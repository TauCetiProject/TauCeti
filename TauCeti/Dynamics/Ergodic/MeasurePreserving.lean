/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Compact
public import TauCeti.MeasureTheory.Measure.Restrict.Partition
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Restriction, gluing, finiteness, trimming and fixed points of measure-preserving maps

## Main results

* `MeasureTheory.MeasurePreserving.restrict_of_preimage_eq` and
  `MeasureTheory.MeasurePreserving.symm_restrict_of_preimage_eq` — a measure-preserving map, and
  the inverse of a measure-preserving measurable equivalence, preserve the measures restricted to
  `t = f ⁻¹' s` and `s`.
* `MeasureTheory.MeasurePreserving.isFiniteMeasure` — a finite source measure makes the target of
  a measure-preserving map finite.
* `MeasureTheory.MeasurePreserving.neZero` — the source of a measure-preserving map onto a nonzero
  measure is nonzero.
* `MeasureTheory.MeasurePreserving.trim_comap` — a measure-preserving map preserves the measures
  trimmed to a target sub-σ-algebra and its pullback on the source.
* `MeasureTheory.MeasurePreserving.sigmaFinite_of_le_comap` — a σ-finite source measure on a
  σ-algebra pulled back from the target makes the target of a measure-preserving map σ-finite.
* `MeasureTheory.MeasurePreserving.sigmaFinite_trim_comap_iff_sigmaFinite_trim` — the target
  measure is σ-finite on a sub-σ-algebra if and only if the source measure is σ-finite on its
  pullback.
* `MeasureTheory.MeasurePreserving.ae_comp_iff` — a null-measurable property holds almost
  everywhere on the target if and only if its pullback holds almost everywhere on the source.
* `MeasureTheory.MeasurePreserving.preimage_ae_eq_preimage_iff` — a measure-preserving map
  identifies almost-everywhere equality of null-measurable sets with that of their preimages.
* `MeasureTheory.MeasurePreserving.comp_ae_eq_comp_iff` — a measure-preserving measurable
  equivalence identifies almost-everywhere equality of functions with that of their compositions
  with it.
* `MeasureTheory.MeasurePreserving.toEquiv_zpow` — integer powers of a measure-preserving
  automorphism preserve the measure.
* `MeasureTheory.MeasurePreserving.piecewise` — gluing two measure-preserving maps `f` and `g`
  along a set `s` preserves the measure when both pull a measurable set back to `s`; for
  instance, swapping the coordinates of a product `μ.prod μ` exactly off a swap-invariant set.
* `MeasureTheory.MeasurePreserving.of_countable_fibers` — gluing measure-preserving maps between
  corresponding fibers of measurable countable-valued index maps preserves the measure.
* `MeasureTheory.MeasurePreserving.measure_le_two_mul_measure_inter` — the reflection principle:
  if a measure-preserving self-map `ρ` maps `B` into itself and every point of `B` lies in `C` or
  is mapped into `C`, then `ν B ≤ 2 ν (B ∩ C)`.
* `MeasureTheory.MeasurePreserving.isFixedPt_of_strictMono` — a strictly increasing map of a
  densely ordered space preserving a locally finite measure of full support fixes every point
  between two of its fixed points.
* `MeasureTheory.MeasurePreserving.ergodic_of_exists_mul_le_measureReal_inter` — a map preserving
  a finite weakly regular measure is ergodic if for all closed sets inside open supersets some
  iterate makes their intersection at least a fixed positive multiple of the product of the closed
  masses.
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

/-- The source of a measure-preserving map onto a nonzero measure is nonzero. -/
theorem neZero [NeZero ν] (hf : MeasurePreserving f μ ν) : NeZero μ :=
  ⟨fun h ↦ NeZero.ne ν (by rw [← hf.map_eq, h, Measure.map_zero])⟩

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

/-- If every measurable set of the source is a preimage, then σ-finiteness of the source measure
passes to the target of a measure-preserving map. -/
theorem sigmaFinite_of_le_comap [SigmaFinite μ] (hf : MeasurePreserving f μ ν)
    (hle : mα ≤ mβ.comap f) : SigmaFinite ν := by
  -- A spanning sequence of the source consists of preimages of sets `T n`, which cover the target
  -- up to a set with empty preimage.
  choose T hT hTS using fun n ↦
    MeasurableSpace.measurableSet_comap.1 (hle _ (measurableSet_spanningSets μ n))
  have hN : ν (⋃ n, T n)ᶜ = 0 := by
    rw [← hf.measure_preimage (MeasurableSet.iUnion hT).compl.nullMeasurableSet,
      Set.preimage_compl, Set.preimage_iUnion]
    simp only [hTS, iUnion_spanningSets, Set.compl_univ, measure_empty]
  refine ⟨⟨⟨fun n ↦ T n ∪ (⋃ n, T n)ᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · refine (measure_union_le _ _).trans_lt ?_
    rw [hN, add_zero, ← hf.measure_preimage (hT n).nullMeasurableSet, hTS]
    exact measure_spanningSets_lt_top μ n
  · rw [← Set.iUnion_union, Set.union_compl_self]

/-- **σ-finiteness on a sub-σ-algebra transfers along a measure-preserving map.** The source
measure is σ-finite on the pullback of `m` if and only if the target measure is σ-finite on `m`. -/
theorem sigmaFinite_trim_comap_iff_sigmaFinite_trim (hg : MeasurePreserving g μ ν) (hm : m ≤ mβ) :
    SigmaFinite (μ.trim ((MeasurableSpace.comap_mono hm).trans hg.measurable.comap_le)) ↔
      SigmaFinite (ν.trim hm) := by
  have htrim := hg.trim_comap hm
  let : MeasurableSpace α := m.comap g
  let : MeasurableSpace β := m
  exact ⟨fun _ ↦ htrim.sigmaFinite_of_le_comap le_rfl, fun _ ↦ htrim.sigmaFinite⟩

/-- A null-measurable property holds almost everywhere on the target of a measure-preserving map if
and only if its pullback holds almost everywhere on the source. -/
theorem ae_comp_iff (hf : MeasurePreserving f μ ν) {p : β → Prop}
    (hp : NullMeasurableSet {y | p y} ν) : (∀ᵐ x ∂μ, p (f x)) ↔ ∀ᵐ y ∂ν, p y := by
  have h := hf.measure_preimage hp.compl
  rw [Set.compl_ofPred, Set.preimage_ofPred_eq] at h
  rw [ae_iff, ae_iff, h]

/-- A measure-preserving map identifies almost-everywhere equality of null-measurable sets with that
of their preimages. -/
theorem preimage_ae_eq_preimage_iff (hf : MeasurePreserving f μ ν) {s t : Set β}
    (hs : NullMeasurableSet s ν) (ht : NullMeasurableSet t ν) :
    f ⁻¹' s =ᵐ[μ] f ⁻¹' t ↔ s =ᵐ[ν] t := by
  rw [ae_eq_set, ae_eq_set, ← Set.preimage_sdiff, ← Set.preimage_sdiff,
    hf.measure_preimage (hs.diff ht), hf.measure_preimage (ht.diff hs)]

/-- A measure-preserving measurable equivalence identifies almost-everywhere equality of functions
with that of their compositions with it. -/
theorem comp_ae_eq_comp_iff {γ : Type*} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν)
    {g₁ g₂ : β → γ} : g₁ ∘ e =ᵐ[μ] g₂ ∘ e ↔ g₁ =ᵐ[ν] g₂ := by
  refine ⟨fun h ↦ ?_, he.quasiMeasurePreserving.ae_eq_comp⟩
  simpa [Function.comp_def] using (he.symm e).quasiMeasurePreserving.ae_eq_comp h

/-- Integer powers of a measure-preserving automorphism preserve the measure. -/
theorem toEquiv_zpow {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ) (n : ℤ) :
    MeasurePreserving ⇑(e.toEquiv ^ n) μ μ := by
  refine zpow_induction_right (P := fun σ : Equiv.Perm α ↦ MeasurePreserving ⇑σ μ μ) ?_
    (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_) n
  · rw [Equiv.Perm.coe_one]
    exact .id μ
  · rw [Equiv.Perm.coe_mul, MeasurableEquiv.coe_toEquiv]
    exact hσ.comp he
  · rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, MeasurableEquiv.coe_toEquiv_symm]
    exact hσ.comp (he.symm e)

/-- Gluing two measure-preserving maps along a set preserves the measure when both maps pull the
same measurable set `t` back to the gluing set `s`: on `s` the map `f` sends `μ` to `ν` restricted
to `t`, and off `s` the map `g` sends `μ` to `ν` restricted to the complement of `t`. -/
theorem piecewise {s : Set α} {t : Set β} {_ : DecidablePred (· ∈ s)}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ν) (ht : MeasurableSet t)
    (hfs : f ⁻¹' t = s) (hgs : g ⁻¹' t = s) : MeasurePreserving (s.piecewise f g) μ ν := by
  have hs : MeasurableSet s := hfs ▸ hf.measurable ht
  have hm : Measurable (s.piecewise f g) := hf.measurable.piecewise hs hg.measurable
  refine ⟨hm, Measure.ext fun u hu ↦ ?_⟩
  have hfu : f ⁻¹' u ∩ s = f ⁻¹' (u ∩ t) := by rw [Set.preimage_inter, hfs]
  have hgu : g ⁻¹' u \ s = g ⁻¹' (u \ t) := by rw [Set.preimage_sdiff, hgs]
  rw [Measure.map_apply hm hu, Set.piecewise_preimage, Set.ite,
    measure_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right)
      ((hg.measurable hu).diff hs),
    hfu, hgu, hf.measure_preimage (hu.inter ht).nullMeasurableSet,
    hg.measure_preimage (hu.diff ht).nullMeasurableSet, measure_inter_add_sdiff u ht]

/-- Gluing measure-preserving maps between corresponding fibres gives a measure-preserving map. -/
theorem of_countable_fibers {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {iα : α → ι} {iβ : β → ι} (hi : Measurable iα) (hj : Measurable iβ)
    {F : ι → α → β}
    (hf : ∀ i, MeasurePreserving (F i) (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    MeasurePreserving (fun x ↦ F (iα x) x) μ ν := by
  have hm : Measurable (fun x ↦ F (iα x) x) :=
    (measurable_from_prod_countable_left (f := fun p : α × ι ↦ F p.2 p.1)
      (fun i ↦ (hf i).measurable)).comp (measurable_id.prodMk hi)
  refine ⟨hm, ?_⟩
  rw [← μ.sum_restrict_preimage_singleton hi, Measure.map_sum hm.aemeasurable,
    ← ν.sum_restrict_preimage_singleton hj]
  congr 1
  funext i
  exact ((hf i).congr hm ((μ.ae_restrict_preimage_singleton hi i).mono fun x hx ↦ by
    simp only [hx])).map_eq

/-- **The reflection principle.** Let `ρ` preserve `ν` and map `B` into itself. If every point
of `B` lies in `C` or is mapped by `ρ` into `C`, then `ν B ≤ 2 ν (B ∩ C)`. -/
theorem measure_le_two_mul_measure_inter {ρ : β → β} {B C : Set β} (hρ : MeasurePreserving ρ ν ν)
    (hB : Set.MapsTo ρ B B) (hcover : B ⊆ C ∪ ρ ⁻¹' C) : ν B ≤ 2 * ν (B ∩ C) := by
  have hsub : B ⊆ (B ∩ C) ∪ ρ ⁻¹' (B ∩ C) := fun x hx ↦
    (hcover hx).imp (fun hC ↦ ⟨hx, hC⟩) fun hC ↦ ⟨hB hx, hC⟩
  calc ν B ≤ ν (B ∩ C) + ν (ρ ⁻¹' (B ∩ C)) := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 2 * ν (B ∩ C) := by
        rw [two_mul]
        exact add_le_add_right (hρ.measure_preimage_le _) _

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

/-- **Ergodicity from a uniform lower bound on return intersections.** Let `T` preserve a finite
weakly regular measure `μ` on a topological space with measurable open sets. If there is `c > 0`
such that for all closed sets `F₁, F₂` and open supersets `O₁ ⊇ F₁`, `O₂ ⊇ F₂`, some iterate `k`
satisfies `c * μ.real F₁ * μ.real F₂ ≤ μ.real (O₁ ∩ T^[k] ⁻¹' O₂)`, then `T` is ergodic. -/
theorem ergodic_of_exists_mul_le_measureReal_inter [TopologicalSpace α] [OpensMeasurableSpace α]
    [IsFiniteMeasure μ] [μ.WeaklyRegular] {T : α → α} (hT : MeasurePreserving T μ μ) {c : ℝ}
    (hc : 0 < c)
    (h : ∀ F₁ F₂ O₁ O₂ : Set α, IsClosed F₁ → IsClosed F₂ → IsOpen O₁ → IsOpen O₂ →
      F₁ ⊆ O₁ → F₂ ⊆ O₂ → ∃ k : ℕ, c * μ.real F₁ * μ.real F₂ ≤ μ.real (O₁ ∩ T^[k] ⁻¹' O₂)) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun s hs hTs ↦ ?_
  rw [Filter.eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_contra! hne
  obtain ⟨hs0, hsc0⟩ := hne
  have hsr : 0 < μ.real s := ENNReal.toReal_pos hs0 (measure_ne_top μ s)
  have hscr : 0 < μ.real sᶜ := ENNReal.toReal_pos hsc0 (measure_ne_top μ sᶜ)
  set η := min (μ.real s / 2) (min (μ.real sᶜ / 2) (c * μ.real s * μ.real sᶜ / 8))
  have hη : 0 < η := by positivity
  have hηe : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨F₁, hF₁s, hF₁c, hF₁⟩ := hs.exists_isClosed_sdiff_lt (measure_ne_top μ s) hηe
  obtain ⟨F₂, hF₂s, hF₂c, hF₂⟩ := hs.compl.exists_isClosed_sdiff_lt (measure_ne_top μ sᶜ) hηe
  obtain ⟨O₁, hsO₁, hO₁o, -, hO₁⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top μ s) hηe
  obtain ⟨O₂, hsO₂, hO₂o, -, hO₂⟩ := hs.compl.exists_isOpen_sdiff_lt (measure_ne_top μ sᶜ) hηe
  obtain ⟨k, hk⟩ := h F₁ F₂ O₁ O₂ hF₁c hF₂c hO₁o hO₂o (hF₁s.trans hsO₁) (hF₂s.trans hsO₂)
  have hTks : T^[k] ⁻¹' s = s := by
    clear hk
    induction k with
    | zero => exact Set.preimage_id
    | succ k ih => rw [Function.iterate_succ', Set.preimage_comp, hTs, ih]
  have hsub : O₁ ∩ T^[k] ⁻¹' O₂ ⊆ (O₁ \ s) ∪ T^[k] ⁻¹' (O₂ \ sᶜ) := fun x hx ↦
    (em (x ∈ s)).elim (fun hxs ↦ Or.inr ⟨hx.2, not_not.2 (by rwa [← Set.mem_preimage, hTks])⟩)
      fun hxs ↦ Or.inl ⟨hx.1, hxs⟩
  have hlt_real {A : Set α} (hA : μ A < ENNReal.ofReal η) : μ.real A < η := by
    simpa [measureReal_def, ENNReal.toReal_ofReal hη.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hA
  have hupper : μ.real (O₁ ∩ T^[k] ⁻¹' O₂) < 2 * η := by
    calc μ.real (O₁ ∩ T^[k] ⁻¹' O₂)
        ≤ μ.real (O₁ \ s) + μ.real (T^[k] ⁻¹' (O₂ \ sᶜ)) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = μ.real (O₁ \ s) + μ.real (O₂ \ sᶜ) := by
          rw [(hT.iterate k).measureReal_preimage
            (hO₂o.measurableSet.diff hs.compl).nullMeasurableSet]
      _ < η + η := add_lt_add (hlt_real hO₁) (hlt_real hO₂)
      _ = 2 * η := by ring
  have hF₁m : μ.real s / 2 < μ.real F₁ := by
    have := measureReal_sdiff (μ := μ) hF₁s hF₁c.measurableSet (measure_ne_top μ s)
    linarith [hlt_real hF₁, min_le_left (μ.real s / 2)
      (min (μ.real sᶜ / 2) (c * μ.real s * μ.real sᶜ / 8))]
  have hF₂m : μ.real sᶜ / 2 < μ.real F₂ := by
    have := measureReal_sdiff (μ := μ) hF₂s hF₂c.measurableSet (measure_ne_top μ sᶜ)
    linarith [hlt_real hF₂, (min_le_right (μ.real s / 2) _).trans
      (min_le_left (μ.real sᶜ / 2) (c * μ.real s * μ.real sᶜ / 8))]
  have hηc : 2 * η ≤ c * μ.real s * μ.real sᶜ / 4 := by
    linarith [(min_le_right (μ.real s / 2) _).trans
      (min_le_right (μ.real sᶜ / 2) (c * μ.real s * μ.real sᶜ / 8))]
  have hprod : c * (μ.real s / 2) * (μ.real sᶜ / 2) < c * μ.real F₁ * μ.real F₂ :=
    mul_lt_mul'' (mul_lt_mul_of_pos_left hF₁m hc) hF₂m (by positivity) (by positivity)
  linarith

end MeasureTheory.MeasurePreserving
