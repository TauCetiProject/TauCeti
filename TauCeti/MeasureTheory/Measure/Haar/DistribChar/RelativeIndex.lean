/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.Algebra.Ring.Subring.Basic
import TauCeti.MeasureTheory.Group.Measure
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
`New/Spanning/Frames/FiniteShells.lean` of grh-lean (https://github.com/lsernau/grh-lean, at
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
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
  set U := g • K with hU_def
  have hUo : IsOpen (U : Set A) := by
    simpa only [hU_def, AddSubgroup.coe_pointwise_smul] using ho.smul g
  have hUc : IsCompact (U : Set A) := by
    simpa only [hU_def, AddSubgroup.coe_pointwise_smul] using hc.smul g
  -- Compare both subgroups with their intersection `U ⊓ K`, which is compact open.
  have hIo : IsOpen ((U ⊓ K : AddSubgroup A) : Set A) := hUo.inter ho
  have : (U ⊓ K).IsFiniteRelIndex K :=
    ⟨AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact hIo hc⟩
  have : (U ⊓ K).IsFiniteRelIndex U :=
    ⟨AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact hIo hUc⟩
  have hK := AddSubgroup.relIndex_mul_measure_of_le (inf_le_right : U ⊓ K ≤ K) ho.measurableSet
    hIo.measurableSet μ
  have hU := AddSubgroup.relIndex_mul_measure_of_le (inf_le_left : U ⊓ K ≤ U) hUo.measurableSet
    hIo.measurableSet μ
  rw [AddSubgroup.inf_relIndex_right] at hK
  rw [AddSubgroup.inf_relIndex_left] at hU
  have hI0 : μ (U ⊓ K : AddSubgroup A) ≠ 0 := (hIo.measure_pos μ ⟨0, (U ⊓ K).zero_mem⟩).ne'
  have hIt : μ (U ⊓ K : AddSubgroup A) ≠ ∞ :=
    ne_top_of_le_ne_top hc.measure_ne_top (measure_mono inf_le_right)
  have hscaled : μ U = (distribHaarChar A g : ℝ≥0∞) * μ K := by
    simpa only [hU_def, AddSubgroup.coe_pointwise_smul] using
      (distribHaarChar_mul μ g (K : Set A)).symm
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

/-- An automorphism sending a compact open additive subgroup strictly into itself has Haar
scaling factor at most `1/2`. -/
theorem distribHaarChar_le_inv_two_of_smul_lt (g : G) (K : AddSubgroup A)
    (hc : IsCompact (K : Set A)) (ho : IsOpen (K : Set A)) (hlt : g • K < K) :
    distribHaarChar A g ≤ (2 : ℝ≥0)⁻¹ := by
  have he := distribHaarChar_inv_eq_relIndex_of_smul_le g K hc ho hlt.le
  have hp := distribHaarChar_pos (A := A) (g := g)
  have hgo : IsOpen ((g • K : AddSubgroup A) : Set A) := by
    simpa only [AddSubgroup.coe_pointwise_smul] using ho.smul g
  have hne := AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact hgo hc
  have hone : (g • K).relIndex K ≠ 1 := mt AddSubgroup.relIndex_eq_one.mp hlt.not_ge
  have htwo : 2 ≤ (g • K).relIndex K := by omega
  have htwo' : (2 : ℝ≥0) ≤ ((g • K).relIndex K : ℝ≥0) := by exact_mod_cast htwo
  have h := (inv_le_inv₀ (inv_pos.mpr hp) (by norm_num : (0 : ℝ≥0) < 2)).mpr (htwo'.trans he.ge)
  simpa only [inv_inv] using h

end MeasureTheory

namespace Subring

/-- Multiplication by an integral scalar with nonintegral inverse shrinks the Haar measure
of a compact open subring by a factor at most `1/2`. The scalar is a unit of the ambient ring,
not of the subring. -/
theorem distribHaarChar_le_inv_two_of_inv_notMem {R : Type*} [Ring R] [TopologicalSpace R]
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
  exact MeasureTheory.distribHaarChar_le_inv_two_of_smul_lt u K hc ho (lt_of_le_not_ge hle hproper)

end Subring
