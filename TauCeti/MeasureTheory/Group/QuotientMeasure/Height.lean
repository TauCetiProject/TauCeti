/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Growth of pullbacks of `Lᵖ` classes from `Γ \ (G × D)`

Let `G` and `D` be locally compact groups, `Γ` a closed subgroup of `G × D`, and `ν` a nonzero right
invariant measure on `Γ \ (G × D)`, finite on compact sets. Let `H` be a height on `G × D` whose
restriction to `G` has an integrable negative power.

The pullback to `G × D` of a class `u` in `Lᵖ(Γ \ (G × D))` has no pointwise bound, but its `L¹`
norm over a translate `y • S` of a compact set is finite. This file bounds that norm by a power of
`H y`, times `‖u‖`, as long as the component of `y` in `D` remains in a compact set. Indeed the
image in `Γ \ (G × D)` of the Haar measure of `y • S` is bounded by the volume of a neighbourhood of
`y • S`, times `ν`, and for these `y` that volume is bounded by a power of `H y`.

## Main results

* `Subgroup.exists_forall_setLIntegral_eNorm_coeFn_Lp_comp_mk_mul_le`: the bound
  `∫⁻ x in S, ‖u (y * x)‖ₑ ≤ C * H y ^ N * ‖u‖`, for `y` with component in `D` in a compact set.
-/

public section

open MeasureTheory Measure MulAction Set TauCeti
open scoped ENNReal NNReal Pointwise Topology

namespace Subgroup

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [LocallyCompactSpace D]
  [SecondCountableTopology D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
  (Γ : Subgroup (G × D)) [IsClosed (Γ : Set (G × D))]
  {ν : Measure (orbitRel.Quotient Γ (G × D))} [IsFiniteMeasureOnCompacts ν] [NeZero ν]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
  {μ : Measure G} [μ.IsHaarMeasure] {m : Measure D} [m.IsHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {H : GroupHeight (G × D)} {V : Type*} [NormedAddCommGroup V]

/-- **The `L¹` norm of a pullback over translates of a compact set.** Let `G` and `D` be locally
compact groups. For a height `H` on `G × D` whose restriction to `G` has an integrable negative
power, and a compact set `S`, the integral of `‖u (y x)‖` over `x ∈ S` is bounded by a constant
times `H y ^ N * ‖u‖`, for classes `u` in `Lᵖ(Γ \ (G × D))`, as long as the component of `y` in `D`
remains in a compact set. The exponent `N` depends on neither `S` nor this compact set. -/
theorem exists_forall_setLIntegral_eNorm_coeFn_Lp_comp_mk_mul_le
    (hH : H.restrictFst.HasIntegrableInvPow μ) :
    ∃ N : ℕ, ∀ {S : Set (G × D)} {L : Set D}, IsCompact S → IsCompact L →
      ∃ C : ℝ≥0, ∀ (u : Lp V p ν) (y : G × D), y.2 ∈ L →
        ∫⁻ x in S, ‖u (Quotient.mk (orbitRel Γ (G × D)) (y * x))‖ₑ ∂μ.prod m ≤
          C * ENNReal.ofReal (H y ^ N) * ‖u‖ₑ := by
  obtain ⟨W, hW, hW1⟩ := exists_compact_mem_nhds (1 : G × D)
  obtain ⟨c, hc⟩ := Γ.exists_forall_map_mk_restrict_le_measure_inv_mul_smul (μ.prod m) ν hW1
  obtain ⟨N, hN⟩ := hH.exists_forall_measure_mul_smul_le (ν := m)
  refine ⟨N, fun {S L} hS hL ↦ ?_⟩
  obtain ⟨C, hC⟩ := hN hW.inv hS hL
  obtain ⟨A, hA⟩ := exists_eLpNorm_restrict_le_mul_eLpNorm_restrict (E := V) (μ := μ.prod m)
    hS.measure_lt_top.ne Subset.rfl (Fact.out : 1 ≤ p)
  refine ⟨A * (1 + c * C), fun u y hy ↦ ?_⟩
  have hH1 : 1 ≤ ENNReal.ofReal (H y ^ N) := by
    simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ (H.one_le y) (n := N))
  have hp : (1 / p).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 (Fact.out : 1 ≤ p))
  have hu : AEStronglyMeasurable (fun x ↦ u (Quotient.mk (orbitRel Γ (G × D)) (y * x)))
      ((μ.prod m).restrict S) :=
    ((Γ.stronglyMeasurable_coeFn_Lp_comp_mk u).comp_measurable
      (measurable_const_mul y)).aestronglyMeasurable
  calc ∫⁻ x in S, ‖u (Quotient.mk (orbitRel Γ (G × D)) (y * x))‖ₑ ∂μ.prod m
      ≤ A * eLpNorm (fun x ↦ u (Quotient.mk (orbitRel Γ (G × D)) (y * x))) p
          ((μ.prod m).restrict S) := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hu]
        exact hA _
    _ ≤ A * ((c * μ.prod m (W⁻¹ * y • S)) ^ (1 / p).toReal * eLpNorm u p ν) := by
        gcongr
        exact ((measurePreserving_mul_left (μ.prod m) y).eLpNorm_comp_restrict_le_of_mapsTo
          (hS.smul y).measurableSet (fun x hx ↦ smul_mem_smul_set hx)
          (fun x ↦ u (Quotient.mk (orbitRel Γ (G × D)) x)) p).trans
            (eLpNorm_comp_le_of_map_le_smul measurable_quotient_mk''.aemeasurable (hc _) p)
    _ ≤ A * ((ENNReal.ofReal (H y ^ N) + c * (C * ENNReal.ofReal (H y ^ N))) * ‖u‖ₑ) := by
        rw [Lp.eNorm_def]
        gcongr
        exact ((ENNReal.rpow_le_rpow le_add_self ENNReal.toReal_nonneg).trans
          (ENNReal.rpow_le_self_of_one_le le_self_add hp)).trans
            (add_le_add hH1 (by gcongr; exact hC y hy))
    _ = _ := by
        push_cast
        ring

end Subgroup
