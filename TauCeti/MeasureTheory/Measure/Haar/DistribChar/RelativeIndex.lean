/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.Algebra.Ring.Subring.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The distributive Haar character and relative indices

In a locally compact additive group with a compact open subgroup `K`, an automorphism sends
`K` to another compact open subgroup. Its inverse Haar scaling factor is the ratio of the
indices of their intersection in `K` and in its image. This computes the finite-place modulus
without choosing a Haar normalization. For an integral scalar whose inverse is not integral,
the image of the compact open subring is proper, so the modulus is at most `1/2`.

The finite-place calculation corresponds to `IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq`
in `New/Spanning/Frames/BesselVector.lean` and `IsLargeLatticeData.modulus_le_half` in
`New/Spanning/Frames/FiniteShells.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

variable {A G : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [Group G] [DistribMulAction G A] [ContinuousConstSMul G A]

/-- The inverse Haar scaling factor is `[K : K ∩ gK] / [gK : K ∩ gK]` for any compact open
additive subgroup `K`. Neither subgroup has to contain the other. -/
theorem distribHaarChar_inv_eq_relIndex_div (g : G) (K : AddSubgroup A)
    (hc : IsCompact (K : Set A)) (ho : IsOpen (K : Set A)) :
    (distribHaarChar A g)⁻¹ = ((g • K).relIndex K : ℝ≥0) / (K.relIndex (g • K) : ℝ≥0) := by
  borelize A
  let μ : Measure A := Measure.addHaar
  let U := g • K
  have hUo : IsOpen (U : Set A) := by simpa only [U, AddSubgroup.coe_pointwise_smul] using ho.smul g
  have hUc : IsCompact (U : Set A) := by
    simpa only [U, AddSubgroup.coe_pointwise_smul] using hc.smul g
  -- Use the additive counterpart of `Subgroup.relIndex_mul_measure_inf` in each subgroup.
  -- Openness of the containing subgroup suffices for measurability, without Hausdorffness.
  have hindex (S T : AddSubgroup A) (hS : IsOpen (S : Set A)) (hTo : IsOpen (T : Set A))
      (hTc : IsCompact (T : Set A)) : (S.relIndex T : ℝ≥0∞) * μ (S ⊓ T : AddSubgroup A) = μ T := by
    have he : MeasurableEmbedding T.subtype := .subtypeVal hTo.measurableSet
    have : (S.addSubgroupOf T).FiniteIndex :=
      ⟨AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact hS hTc⟩
    have : (μ.comap T.subtype).IsAddLeftInvariant := .comap _ he
    have h := AddSubgroup.index_mul_measure (S.addSubgroupOf T) (he.measurable hS.measurableSet)
      (μ.comap T.subtype)
    rwa [he.comap_apply, he.comap_apply, ← AddSubgroup.coe_map,
      AddSubgroup.addSubgroupOf_map_subtype, Set.image_univ, AddSubgroup.coe_subtype,
      Subtype.range_coe] at h
  have hK := hindex U K hUo ho hc
  have hU := hindex K U ho hUo hUc
  rw [inf_comm K U] at hU
  have hI0 : μ (U ⊓ K : AddSubgroup A) ≠ 0 :=
    (hUo.inter ho |>.measure_pos μ ⟨0, (U ⊓ K).zero_mem⟩).ne'
  have hIt : μ (U ⊓ K : AddSubgroup A) ≠ ∞ :=
    ne_top_of_le_ne_top hc.measure_ne_top (measure_mono inf_le_right)
  have hscaled : μ U = (distribHaarChar A g : ℝ≥0∞) * μ K := by
    simpa only [U, AddSubgroup.coe_pointwise_smul] using (distribHaarChar_mul μ g (K : Set A)).symm
  have hmul : (K.relIndex U : ℝ≥0) = distribHaarChar A g * (U.relIndex K : ℝ≥0) := by
    have H := congrArg (fun z : ℝ≥0∞ ↦ (z / μ (U ⊓ K : AddSubgroup A)).toNNReal)
      (hU.trans (hscaled.trans (congrArg (_ * ·) hK.symm)))
    simpa only [← mul_assoc, ENNReal.mul_div_cancel_right hI0 hIt, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_natCast, ENNReal.toNNReal_coe] using H
  have hne : (K.relIndex U : ℝ≥0) ≠ 0 := by
    exact_mod_cast AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact ho hUc
  have hg := (distribHaarChar_pos (A := A) (g := g)).ne'
  rw [eq_div_iff hne, hmul, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]

/-- For an automorphism taking a compact open subgroup into itself, the inverse scaling
factor is the ordinary finite index of its image. -/
theorem distribHaarChar_inv_eq_relIndex_of_smul_le (g : G) (K : AddSubgroup A)
    (hc : IsCompact (K : Set A)) (ho : IsOpen (K : Set A)) (hle : g • K ≤ K) :
    (distribHaarChar A g)⁻¹ = ((g • K).relIndex K : ℝ≥0) := by
  rw [distribHaarChar_inv_eq_relIndex_div g K hc ho, AddSubgroup.relIndex_eq_one.mpr hle,
    Nat.cast_one, div_one]

end MeasureTheory

namespace Subring

/-- Multiplication by an integral scalar with nonintegral inverse shrinks the Haar measure
of a compact open subring by a factor at most `1/2`. The scalar is a unit of the ambient ring,
not of the subring. -/
theorem distribHaarChar_le_inv_two_of_inv_not_mem {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalAddGroup R] [SeparatelyContinuousMul R] [LocallyCompactSpace R]
    (O : Subring R) (hc : IsCompact (O : Set R)) (ho : IsOpen (O : Set R)) (u : Rˣ)
    (hu : (u : R) ∈ O) (hi : (↑(u⁻¹) : R) ∉ O) :
    MeasureTheory.distribHaarChar R u ≤ (2 : ℝ≥0)⁻¹ := by
  let K := O.toAddSubgroup
  have hle : u • K ≤ K := by
    intro x hx
    have hx' := AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx
    have hprod : u • (u⁻¹ • x) ∈ K := O.mul_mem hu hx'
    simpa only [smul_inv_smul] using hprod
  have hproper : ¬ K ≤ u • K := by
    intro h
    have h1 : u⁻¹ • (1 : R) ∈ K := AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (h O.one_mem)
    apply hi
    simpa only [K, Subring.mem_toAddSubgroup, Units.smul_def, smul_eq_mul, mul_one] using h1
  have he := MeasureTheory.distribHaarChar_inv_eq_relIndex_of_smul_le u K hc ho hle
  have hp := MeasureTheory.distribHaarChar_pos (A := R) (g := u)
  have htwo : 2 ≤ (u • K).relIndex K := by
    have hne : (u • K).relIndex K ≠ 0 := by
      intro hzero
      exact (inv_ne_zero hp.ne') (he.trans (by exact_mod_cast hzero))
    have hone : (u • K).relIndex K ≠ 1 := mt AddSubgroup.relIndex_eq_one.mp hproper
    omega
  have htwo' : (2 : ℝ≥0) ≤ ((u • K).relIndex K : ℝ≥0) := by exact_mod_cast htwo
  have h := (inv_le_inv₀ (inv_pos.mpr hp) (by norm_num : (0 : ℝ≥0) < 2)).mpr (htwo'.trans he.ge)
  simpa only [inv_inv] using h

end Subring
