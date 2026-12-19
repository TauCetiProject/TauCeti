/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Foelner.Tempered
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact windows under expanding automorphisms

Suppose the inverse automorphisms send every point to the identity in the limit.
The Baire theorem gives uniform contraction on compact sets. This controls the
relative volume of a compact thickening of each expanding window.

## References

* E. Lindenstrauss, *Pointwise theorems for amenable groups*, Definition 1.1.
* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7, pp. 370–372.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise symmDiff

namespace ContinuousMulEquiv

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] {e : ℕ → H ≃ₜ* H}

private theorem eventually_mapsTo_nhds_one
    (he : ∀ x, Tendsto (fun n ↦ e n x) atTop (𝓝 1)) {U : Set H} (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : H), ∀ᶠ n in atTop, MapsTo (e n) W U := by
  obtain ⟨V, hV, hc, hi, hmul⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  let A := fun j : ℕ ↦ ⋂ n ≥ j, e n ⁻¹' V
  have hclosed (j) : IsClosed (A j) := isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    hc.preimage (e n).continuous
  have hall : ⋃ j, A j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := eventually_atTop.mp ((he x).eventually (eventually_mem_set.mpr hV))
    exact mem_iUnion.mpr ⟨j, mem_iInter₂.mpr hj⟩
  obtain ⟨j, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hclosed hall
  refine ⟨(y * ·) ⁻¹' A j, (continuous_const.mul continuous_id).continuousAt ?_, ?_⟩
  · simpa only [Pi.mul_apply, id_eq, mul_one] using mem_interior_iff_mem_nhds.mp hy
  filter_upwards [eventually_ge_atTop j] with n hn x hx
  have hy' : e n y ∈ V := mem_iInter₂.mp (interior_subset hy : y ∈ A j) n hn
  have hx' : e n (y * x) ∈ V := mem_iInter₂.mp hx n hn
  have hinv : (e n y)⁻¹ ∈ V := by rw [← hi]; exact inv_mem_inv.mpr hy'
  simpa only [map_mul, inv_mul_cancel_left] using hmul (mul_mem_mul hinv hx')

/-- Pointwise contraction by automorphisms of a locally compact group is uniform
on each compact set. -/
theorem eventually_mapsTo_of_tendsto_one
    (he : ∀ x, Tendsto (fun n ↦ e n x) atTop (𝓝 1))
    {K U : Set H} (hk : IsCompact K) (hu : U ∈ 𝓝 1) :
    ∀ᶠ n in atTop, MapsTo (e n) K U := by
  obtain ⟨V, hv, h1, hmul⟩ := exists_open_nhds_one_mul_subset hu
  obtain ⟨W, hw, hW⟩ := eventually_mapsTo_nhds_one he (hv.mem_nhds h1)
  let B := fun x : H ↦ (x⁻¹ * ·) ⁻¹' interior W
  have ho (x) : IsOpen (B x) := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hc : K ⊆ ⋃ x, B x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, by simpa [B, mem_interior_iff_mem_nhds] using hw⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover B ho hc
  have ht : ∀ᶠ n in atTop, ∀ x ∈ s, e n x ∈ V :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ ↦
      (he x).eventually (hv.eventually_mem h1)
  filter_upwards [hW, ht] with n hn hnv y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
  have hz := hn (interior_subset (show x⁻¹ * y ∈ interior W from hxy))
  simpa only [map_mul, map_inv, mul_inv_cancel_left] using hmul (mul_mem_mul (hnv x hx) hz)

variable [MeasurableSpace H] [BorelSpace H] (m : Measure H) [m.IsHaarMeasure] [m.Regular]

/-- An automorphism scales the Haar measures of all sets by the same factor. -/
theorem measure_image_div_measure_image (d : H ≃ₜ* H) (S B : Set H) :
    m (d '' S) / m (d '' B) = m S / m B := by
  have h (A : Set H) : m (d '' A) = (mulEquivHaarChar d : ℝ≥0∞) * m A := by
    have hme : MeasurableEmbedding d := d.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hme.comap_apply, ← mulEquivHaarChar_smul_eq_comap m d,
      smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [h, h, ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr
    (mulEquivHaarChar_pos d).ne') ENNReal.coe_ne_top]

variable [T2Space H]

/-- The relative volume of the symmetric difference between an expanding compact
window and its thickening by a compact set containing one tends to zero. -/
theorem tendsto_measure_mul_symmDiff_image
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    {B K : Set H} (hb : IsCompact B) (hp : 0 < m B) (hk : IsCompact K) (h1 : 1 ∈ K) :
    Tendsto (fun n ↦ m ((K * (e n '' B)) ∆ (e n '' B)) / m (e n '' B)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨O, ho, hopen, -, hsmall⟩ := hb.measurableSet.exists_isOpen_sdiff_lt (μ := m)
    hb.measure_lt_top.ne (mul_ne_zero hε.ne' hp.ne')
  have hsub : ({1} : Set H) ×ˢ B ⊆ (fun p : H × H ↦ p.1 * p.2) ⁻¹' O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_singleton_iff] at hx
    simpa only [mem_preimage, hx, one_mul] using ho hy
  obtain ⟨U, V, hu, -, hU, hV, hv⟩ := generalized_tube_lemma isCompact_singleton hb
    (hopen.preimage (continuous_fst.mul continuous_snd)) hsub
  filter_upwards [eventually_mapsTo_of_tendsto_one he hk (hu.mem_nhds
    (hU (mem_singleton 1)))] with n hn
  have hlt : m (O \ B) / m B < ε :=
    (ENNReal.div_lt_iff (Or.inl hp.ne') (Or.inl hb.measure_lt_top.ne)).mpr hsmall
  have hle : e n '' B ⊆ K * (e n '' B) := fun x hx ↦ ⟨1, h1, x, hx, one_mul x⟩
  rw [symmDiff_of_ge hle]
  refine le_trans ?_ hlt.le
  rw [← measure_image_div_measure_image m (e n) (O \ B) B]
  apply ENNReal.div_le_div_right
  apply measure_mono
  rintro _ ⟨⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, hout⟩
  have heq : e n ((e n).symm x * y) = x * e n y := by rw [map_mul, apply_symm_apply]
  exact ⟨_, ⟨hv (a := ((e n).symm x, y)) ⟨hn hx, hV hy⟩,
    fun h ↦ hout ⟨_, h, heq⟩⟩, heq⟩

/-- A common compact bound for the earlier windows in the current coordinates
gives a tempered Følner sequence, with an explicit tempering constant. -/
theorem isTemperedFoelner_image_of_subset
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    {B L : Set H} (hb : IsCompact B) (hp : 0 < m B) (hl : IsCompact L)
    (hsub : ∀ k j, k < j → (e k '' B)⁻¹ ⊆ e j '' L) :
    TauCeti.MeasureTheory.IsTemperedFoelner m (fun n ↦ e n '' B) (m (L * B) / m B) := by
  have hc (n) := hb.image (e n).continuous
  have hpos (n) : 0 < m (e n '' B) := by
    have hme : MeasurableEmbedding (e n) :=
      (e n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hme.comap_apply, ← mulEquivHaarChar_smul_eq_comap m (e n),
      smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne') hp.ne'
  refine ⟨hc, fun j ↦ (hc j).measurableSet, hpos, fun j ↦ (hc j).measure_lt_top,
    ENNReal.div_ne_top (hl.mul hb).measure_lt_top.ne hp.ne', ?_,
    fun _ hk h1 ↦ tendsto_measure_mul_symmDiff_image m he hb hp hk h1⟩
  intro j
  rw [← measure_image_div_measure_image m (e j) (L * B) B,
    ENNReal.div_mul_cancel (hpos j).ne' (hc j).measure_lt_top.ne]
  apply measure_mono
  refine iUnion₂_subset fun k hk ↦ ?_
  rintro _ ⟨a, ha, _, ⟨b, hb', rfl⟩, rfl⟩
  obtain ⟨l, hl', rfl⟩ := hsub k j hk ha
  exact ⟨l * b, mul_mem_mul hl' hb', map_mul _ _ _⟩

/-- The images of any compact set of positive Haar measure under the powers of
an expanding automorphism form a tempered Følner sequence. In particular, the
automorphisms can be conjugations by the powers of an expanding element. -/
theorem isTemperedFoelner_image_of_expanding
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hadd : ∀ k n x, e (k + n) x = e k (e n x))
    {B : Set H} (hb : IsCompact B) (hp : 0 < m B) :
    ∃ C, TauCeti.MeasureTheory.IsTemperedFoelner m (fun n ↦ e n '' B) C := by
  obtain ⟨K, hk, h1⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_mapsTo_of_tendsto_one he hb.inv h1)
  let L := K ∪ ⋃ n ∈ Iio N, (e n).symm '' B⁻¹
  have hl : IsCompact L := hk.union ((finite_Iio N).isCompact_biUnion
    fun n _ ↦ hb.inv.image (e n).symm.continuous)
  refine ⟨_, isTemperedFoelner_image_of_subset m he hb hp hl ?_⟩
  intro k j hkj a ha
  obtain ⟨b, hB, heq⟩ := mem_inv.mp ha
  have hin : (e (j - k)).symm b⁻¹ ∈ L := by
    rcases lt_or_ge (j - k) N with hn | hn
    · exact Or.inr (mem_iUnion₂.mpr ⟨j - k, hn, b⁻¹, inv_mem_inv.mpr hB, rfl⟩)
    · exact Or.inl (hN (j - k) hn (inv_mem_inv.mpr hB))
  refine ⟨_, hin, ?_⟩
  have h := hadd k (j - k) ((e (j - k)).symm b⁻¹)
  rwa [Nat.add_sub_of_le hkj.le, apply_symm_apply, map_inv (e k), heq, inv_inv] at h

end ContinuousMulEquiv
