/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Foelner.Tempered
public import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Group.Contraction
import TauCeti.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact windows under expanding automorphisms

Suppose the inverse automorphisms send every point to the identity in the limit.
For a compact window `B` of positive measure, `tendsto_measure_mul_symmDiff_image`
gives convergence to zero of the relative measure of the symmetric difference
with a compact thickening. If a compact set `L` bounds the earlier inverse windows
in the current coordinates, `isTemperedFoelner_image_of_subset` gives the
tempering constant `m (L * B) / m B`. For iterates of an expanding automorphism,
`exists_isTemperedFoelner_image_of_expanding` gives a tempered Følner sequence.

## References

* E. Lindenstrauss, *Pointwise theorems for amenable groups*, Definition 1.1.
* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §7, pp. 370–372.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise symmDiff

namespace TauCeti.MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] {e : ℕ → H ≃ₜ* H}

variable [MeasurableSpace H] [BorelSpace H] (m : Measure H) [m.IsHaarMeasure]

variable [T2Space H]

/-- The relative volume of the symmetric difference between an expanding compact
window and its thickening by a compact set containing one tends to zero. -/
theorem tendsto_measure_mul_symmDiff_image
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    {B K : Set H} (hb : IsCompact B) (hp : 0 < m B) (hk : IsCompact K) (h1 : 1 ∈ K) :
    Tendsto (fun n ↦ m ((K * (e n '' B)) ∆ (e n '' B)) / m (e n '' B)) atTop (𝓝 0) := by
  obtain ⟨_, hK, hU⟩ := exists_compact_mem_nhds (1 : H)
  have := hK.sigmaCompactSpace_of_tendsto_symm (e := fun n ↦ (e n).toHomeomorph) hU he
  have := m.regular_of_isMulLeftInvariant_of_sigmaCompactSpace
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨O, ho, hopen, -, hsmall⟩ := hb.measurableSet.exists_isOpen_sdiff_lt (μ := m)
    hb.measure_lt_top.ne (mul_ne_zero hε.ne' hp.ne')
  obtain ⟨U, hU, hv⟩ := compact_open_separated_mul_left hb hopen ho
  filter_upwards [eventually_mapsTo_of_tendsto_one
    (e := fun n ↦ (e n).symm.toContinuousMonoidHom) he hk hU] with n hn
  have hlt : m (O \ B) / m B < ε :=
    (ENNReal.div_lt_iff (Or.inl hp.ne') (Or.inl hb.measure_lt_top.ne)).mpr hsmall
  have hle : e n '' B ⊆ K * (e n '' B) := Set.subset_mul_right _ h1
  rw [symmDiff_of_ge hle]
  refine le_trans ?_ hlt.le
  rw [← ContinuousMulEquiv.measure_image_div_measure_image m (e n) (O \ B) B]
  apply ENNReal.div_le_div_right
  apply measure_mono
  rintro _ ⟨⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, hout⟩
  have heq : e n ((e n).symm x * y) = x * e n y := by
    rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
  exact ⟨_, ⟨hv (mul_mem_mul (hn hx) hy),
    fun h ↦ hout ⟨_, h, heq⟩⟩, heq⟩

/-- A common compact bound for the earlier windows in the current coordinates
gives a tempered Følner sequence, with an explicit tempering constant. -/
theorem isTemperedFoelner_image_of_subset
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    {B L : Set H} (hb : IsCompact B) (hp : 0 < m B) (hl : IsCompact L)
    (hsub : ∀ k j, k < j → (e k '' B)⁻¹ ⊆ e j '' L) :
    IsTemperedFoelner m (fun n ↦ e n '' B) (m (L * B) / m B) := by
  obtain ⟨_, hK, hU⟩ := exists_compact_mem_nhds (1 : H)
  have := hK.sigmaCompactSpace_of_tendsto_symm (e := fun n ↦ (e n).toHomeomorph) hU he
  have := m.regular_of_isMulLeftInvariant_of_sigmaCompactSpace
  have hc (n) := hb.image (e n).continuous
  have hpos (n) : 0 < m (e n '' B) := by
    rw [m.measure_image_eq_mulEquivHaarChar_mul (e n) B]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne') hp.ne'
  refine ⟨hc, fun j ↦ (hc j).measurableSet, hpos, fun j ↦ (hc j).measure_lt_top,
    ENNReal.div_ne_top (hl.mul hb).measure_lt_top.ne hp.ne', ?_,
    fun _ hk h1 ↦ tendsto_measure_mul_symmDiff_image m he hb hp hk h1⟩
  intro j
  rw [ContinuousMulEquiv.div_mul_measure_image m (e j) (L * B) B (hpos j).ne'
    (hc j).measure_lt_top.ne,
    Set.image_mul]
  exact measure_mono (iUnion₂_subset fun k hk ↦ Set.mul_subset_mul (hsub k j hk) Subset.rfl)

/-- The images of any compact set of positive Haar measure under the powers of
an expanding automorphism form a tempered Følner sequence. In particular, the
automorphisms can be conjugations by the powers of an expanding element. -/
theorem exists_isTemperedFoelner_image_of_expanding
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1))
    (hadd : ∀ k n x, e (k + n) x = e k (e n x))
    {B : Set H} (hb : IsCompact B) (hp : 0 < m B) :
    ∃ C, IsTemperedFoelner m (fun n ↦ e n '' B) C := by
  obtain ⟨K, hk, h1⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_mapsTo_of_tendsto_one
    (e := fun n ↦ (e n).symm.toContinuousMonoidHom) he hb.inv h1)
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
  rwa [Nat.add_sub_of_le hkj.le, ContinuousMulEquiv.apply_symm_apply, map_inv (e k),
    heq, inv_inv] at h

end TauCeti.MeasureTheory
