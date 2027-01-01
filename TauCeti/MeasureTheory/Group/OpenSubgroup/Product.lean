/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Haar measure in the coordinates `G = H K` for a compact open subgroup `K`

Let `K` be a compact open subgroup of a second countable topological group `G` and `H` a subgroup
with `G = H K`. For a Haar measure `μ` on `G`, an s-finite left invariant measure `dh = ν` on `H`
and a Haar measure `dk = κ` on `K`, the image of `dh dk` under `(h, k) ↦ h * k` is the multiple
`κ(K) / μ(K) * ν(H ∩ K)` of `μ` (`MeasureTheory.map_mul_prod_eq_smul_of_isOpen`). Neither `G` nor
`H` has to be unimodular: an example is a parabolic subgroup `H` of a reductive group over a
nonarchimedean local field, with the Iwasawa decomposition `G = H K`.

The additive version is `MeasureTheory.map_add_prod_eq_smul_of_isOpen`.
-/

public section

open MeasureTheory Measure Set

open scoped ENNReal Pointwise

namespace MeasureTheory

/-- **Haar measure in the coordinates `G = H K`**, for `G` second countable and `K` compact and
open. If `μ` is a Haar measure on `G`, `ν` an s-finite left invariant measure on a subgroup `H` with
`G = H K` and `κ` a Haar measure on `K`, then the image of `ν × κ` under `(h, k) ↦ h * k` is
`κ(K) / μ(K) * ν(H ∩ K)` times `μ`. Neither `G` nor `H` has to be unimodular, and `H` does not have
to be closed. -/
@[to_additive map_add_prod_eq_smul_of_isOpen
/-- **Additive Haar measure in the coordinates `G = H + K`**, for `G` second countable and `K`
compact and open. If `μ` is an additive Haar measure on `G`, `ν` an s-finite left invariant measure
on an additive subgroup `H` with `G = H + K` and `κ` an additive Haar measure on `K`, then the image
of `ν × κ` under `(h, k) ↦ h + k` is `κ(K) / μ(K) * ν(H ∩ K)` times `μ`. Neither `G`
nor `H` has to be unimodular, and `H` does not have to be closed. -/]
theorem map_mul_prod_eq_smul_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {H K : Subgroup G} [CompactSpace K] (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = univ) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsMulLeftInvariant] [SFinite ν] (κ : Measure K) [κ.IsHaarMeasure] :
    (ν.prod κ).map (fun p : H × K ↦ (p.1 * p.2 : G)) =
      (κ univ / μ K * ν (K.subgroupOf H)) • μ := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : LocallyCompactSpace G :=
    hKc.locallyCompactSpace_of_mem_nhds_of_group (hK.mem_nhds K.one_mem)
  have hKm : MeasurableSet (K : Set G) := hK.measurableSet
  have he : MeasurableEmbedding ((↑) : K → G) := .subtypeVal hKm
  have hμ₀ : μ K ≠ 0 := (hK.measure_pos μ ⟨1, K.one_mem⟩).ne'
  have hμ₁ : μ K ≠ ∞ := hKc.measure_lt_top.ne
  -- The Haar measure of `K` is a multiple of the restriction of `μ`.
  have hκ : κ = (κ univ / μ K) • μ.comap ((↑) : K → G) := by
    have : (μ.comap ((↑) : K → G)).IsMulLeftInvariant := .comap μ (f := K.subtype) he
    refine (isMulLeftInvariant_eq_of_measure_univ_eq _ κ ?_).symm
    rw [smul_apply, he.comap_apply, image_univ, Subtype.range_coe, smul_eq_mul,
      ENNReal.div_mul_cancel hμ₀ hμ₁]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_smul_measure,
    smul_eq_mul, mul_assoc]
  calc ∫⁻ h : H, ∫⁻ k : K, f (h * k) ∂κ ∂ν
    _ = κ univ / μ K * ∫⁻ h : H, ∫⁻ g, (K : Set G).indicator 1 ((h : G)⁻¹ * g) * f g ∂μ ∂ν := by
      rw [← lintegral_const_mul _ (by fun_prop (disch := assumption))]
      refine lintegral_congr fun h ↦ ?_
      conv_lhs => rw [hκ, lintegral_smul_measure, smul_eq_mul]
      rw [← lintegral_mul_left_eq_self _ (h : G),
        show ∫⁻ k : K, f (h * k) ∂μ.comap (↑) = ∫⁻ g in K, f (h * g) ∂μ from
          lintegral_subtype_comap hKm fun g ↦ f (h * g), ← lintegral_indicator hKm]
      congr with g
      by_cases hg : g ∈ K <;> simp [hg]
    _ = κ univ / μ K * (ν (K.subgroupOf H) * ∫⁻ g, f g ∂μ) := by
      congr 1
      rw [lintegral_lintegral_swap (by fun_prop (disch := assumption)), ← lintegral_const_mul _ hf]
      refine lintegral_congr fun g ↦ ?_
      rw [lintegral_mul_const _ (by fun_prop (disch := assumption))]
      congr 1
      -- For `g = h₁ k₁` the set `{h | h⁻¹ g ∈ K}` is the coset `h₁ (H ∩ K)`.
      obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := hHK.ge (mem_univ g)
      rw [← lintegral_mul_left_eq_self _ (⟨h₁, hh₁⟩ : H),
        ← lintegral_indicator_one (show MeasurableSet (K.subgroupOf H : Set H) from
          hKm.preimage measurable_subtypeVal)]
      refine lintegral_congr fun h ↦ ?_
      have : (h : G)⁻¹ * k₁ ∈ K ↔ h ∈ K.subgroupOf H := by
        rw [K.mul_mem_cancel_right hk₁, inv_mem_iff, Subgroup.mem_subgroupOf]
      by_cases hh : h ∈ K.subgroupOf H <;> simp [mul_assoc, this, hh]

end MeasureTheory
