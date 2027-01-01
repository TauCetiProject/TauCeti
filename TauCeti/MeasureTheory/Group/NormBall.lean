/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.MeasureTheory.Group.Opposite
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.Module.Equiv.Opposite
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Polynomial volume bounds for norm balls in groups of units

For a homomorphism `j : S →* Eˣ` into a finite-dimensional real normed algebra, the set
where `‖y * j s‖ ≤ R` and `‖(y * j s)⁻¹‖ ≤ R'` is covered by at most
`(1 + 2 R R' / ε) ^ dim E` left translates of `{s | ‖j s - 1‖ ≤ ε}`.
The theorem `MeasureTheory.measure_setOf_norm_le_and_norm_inv_le_le` gives the resulting
bound for any left-invariant measure, without a measurability assumption on `j`.
In particular, finite mass on the pulled-back closed ball implies σ-finiteness
(`MeasureTheory.Measure.sigmaFinite_of_measure_setOf_norm_sub_one_le_ne_top`).
For a homomorphism inducing the topology of `S` and a locally finite measure, the bound becomes
polynomial growth of the volume of the sublevel sets of any function dominating `‖j s‖` and
`‖(j s)⁻¹‖` (`MeasureTheory.exists_measure_setOf_le_le_of_isInducing`).
For a right-invariant measure, the same estimate holds for `j s * y` by passing to
the opposite group and the opposite ring.

## Provenance

`MeasureTheory.measure_setOf_norm_le_and_norm_inv_le_le` is adapted from
`New.DiscreteSeries.measure_ball_le_covering` (file `src/Lib/DiscreteSeries/Haar/TotalMass.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
The source treats unitary groups and right-invariant measures; here the algebra is arbitrary,
the bound is available on both sides, and the net is supplied by
`TauCeti.exists_finset_isCover_of_subset_closedBall`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), §4.2
  (the volumetric bound on nets).
-/

public section

open Module Topology
open scoped ENNReal

namespace MeasureTheory

variable {S E : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S]
  [NormedRing E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polynomial covering bound for norm balls.** Let `ν` be a left-invariant measure on a group
`S`, `j : S →* Eˣ` a homomorphism to the units of a finite-dimensional real normed algebra and
`y ∈ Eˣ`. For `ε > 0`, the set where `‖y * j s‖ ≤ R` and `‖(y * j s)⁻¹‖ ≤ R'` has measure at most
`(1 + 2 R R' / ε) ^ dim E` times the measure of the ball where `‖j s - 1‖ ≤ ε`. -/
theorem measure_setOf_norm_le_and_norm_inv_le_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (j : S →* Eˣ) (y : Eˣ) {ε R R' : ℝ} (hε : 0 < ε) :
    ν {s | ‖((y * j s : Eˣ) : E)‖ ≤ R ∧ ‖(((y * j s)⁻¹ : Eˣ) : E)‖ ≤ R'} ≤
      ENNReal.ofReal ((1 + 2 * R * R' / ε) ^ finrank ℝ E) * ν {s | ‖(j s : E) - 1‖ ≤ ε} := by
  set T := {s | ‖((y * j s : Eˣ) : E)‖ ≤ R ∧ ‖(((y * j s)⁻¹ : Eˣ) : E)‖ ≤ R'}
  set B := {s | ‖(j s : E) - 1‖ ≤ ε}
  rcases T.eq_empty_or_nonempty with hT | ⟨s₀, hs₀⟩
  · simp [hT]
  have hR : 0 ≤ R := (norm_nonneg _).trans hs₀.1
  rcases ((norm_nonneg _).trans hs₀.2).eq_or_lt with rfl | hR'
  · -- `R' = 0` forces `E` to be the zero ring, where every point lies in `B`.
    have : Subsingleton E := subsingleton_of_zero_eq_one <| by
      rw [← Units.mul_inv (y * j s₀), norm_le_zero_iff.1 hs₀.2, mul_zero]
    have hTB : T ⊆ B := fun s _ ↦ by simp [B, Subsingleton.elim ((j s : E) - 1) 0, hε.le]
    simpa [finrank_zero_of_subsingleton] using measure_mono hTB
  -- An `ε / R'`-net of the image of `T`, by points `y * j (k c)` with `k c ∈ T`.
  have hδ : ((ε / R').toNNReal : ℝ) = ε / R' := Real.coe_toNNReal _ (by positivity)
  have hA : (fun s ↦ ((y * j s : Eˣ) : E)) '' T ⊆ Metric.closedBall 0 R.toNNReal := by
    rintro _ ⟨s, hs, rfl⟩
    simpa [Real.coe_toNNReal _ hR] using hs.1
  obtain ⟨N, hNA, hcover, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (ε := (ε / R').toNNReal) (by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity) hA
  choose! k hkT hkf using fun c (hc : c ∈ N) ↦ hNA hc
  -- The left translates `k c • B` cover `T`.
  have hcov : T ⊆ ⋃ c ∈ N, (fun s ↦ (k c)⁻¹ * s) ⁻¹' B := by
    intro g hg
    obtain ⟨c, hc, hgc⟩ := Set.mem_iUnion₂.1 <| Metric.isCover_iff_subset_iUnion_closedBall.1
      hcover (Set.mem_image_of_mem _ hg)
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    have hdist : ‖((y * j g : Eˣ) : E) - ((y * j (k c) : Eˣ) : E)‖ ≤ ε / R' := by
      simpa [hkf c hc, dist_eq_norm, hδ] using hgc
    have key : (j ((k c)⁻¹ * g) : E) - 1 = (((y * j (k c))⁻¹ : Eˣ) : E) *
        (((y * j g : Eˣ) : E) - ((y * j (k c) : Eˣ) : E)) := by
      simp [mul_sub, ← Units.val_mul, map_mul, map_inv, mul_assoc]
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, key]
    calc _ ≤ ‖(((y * j (k c))⁻¹ : Eˣ) : E)‖ *
          ‖((y * j g : Eˣ) : E) - ((y * j (k c) : Eˣ) : E)‖ := norm_mul_le _ _
      _ ≤ R' * (ε / R') := by gcongr; exact (hkT c hc).2
      _ = ε := by field_simp
  calc ν T ≤ ∑ c ∈ N, ν ((fun s ↦ (k c)⁻¹ * s) ⁻¹' B) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ = N.card * ν B := by simp [measure_preimage_mul]
    _ ≤ ENNReal.ofReal ((1 + 2 * R * R' / ε) ^ finrank ℝ E) * ν B := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (hcard.trans_eq ?_)
        rw [hδ, Real.coe_toNNReal _ hR]
        field_simp

/-- **Polynomial volume growth of linear groups.** Let `ν` be a left-invariant, locally finite
measure on a topological group `S`, for instance a left Haar measure of a locally compact group, and
let `ρ` be a homomorphism from `S` into a finite-dimensional real normed algebra `E` which induces
the topology of `S`. If `‖ρ x‖` and `‖ρ x⁻¹‖` are at most `c * u x` for a function `u`, then
`ν {u ≤ T} = O(T ^ (2 * dim E))` for `T ≥ 1`. -/
theorem exists_measure_setOf_le_le_of_isInducing [TopologicalSpace S] (ν : Measure S)
    [ν.IsMulLeftInvariant] [IsLocallyFiniteMeasure ν] {ρ : S →* E} (hρ : IsInducing ρ)
    {u : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖ρ x‖ ≤ c * u x) (h' : ∀ x, ‖ρ x⁻¹‖ ≤ c * u x) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ T : ℝ, 1 ≤ T →
      ν {x | u x ≤ T} ≤ ENNReal.ofReal (T ^ (2 * finrank ℝ E : ℝ)) * C := by
  -- A ball around `1` in `E` pulls back to a set of finite measure.
  obtain ⟨U, hU, hUν⟩ := ν.finiteAt_nhds 1
  rw [hρ.nhds_eq_comap, map_one] at hU
  obtain ⟨ε, hε, hεU⟩ := (Metric.nhds_basis_closedBall.comap ρ).mem_iff.1 hU
  refine ⟨ENNReal.ofReal ((1 + 2 * c * c / ε) ^ finrank ℝ E) * ν (ρ ⁻¹' Metric.closedBall 1 ε),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hεU).trans_lt hUν).ne, fun T hT ↦ ?_⟩
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  calc ν {x | u x ≤ T}
      ≤ ν {x | ‖((1 * ρ.toHomUnits x : Eˣ) : E)‖ ≤ c * T ∧
          ‖(((1 * ρ.toHomUnits x)⁻¹ : Eˣ) : E)‖ ≤ c * T} := by
        refine measure_mono fun x (hx : u x ≤ T) ↦ ?_
        have hcT : c * u x ≤ c * T := by gcongr
        simpa only [Set.mem_ofPred_eq, one_mul, ← map_inv, MonoidHom.coe_toHomUnits] using
          And.intro ((h x).trans hcT) ((h' x).trans hcT)
    _ ≤ ENNReal.ofReal ((1 + 2 * (c * T) * (c * T) / ε) ^ finrank ℝ E) *
          ν (ρ ⁻¹' Metric.closedBall 1 ε) := by
        simpa only [Set.preimage, mem_closedBall_iff_norm, MonoidHom.coe_toHomUnits] using
          measure_setOf_norm_le_and_norm_inv_le_le ν ρ.toHomUnits 1 hε
    _ ≤ ENNReal.ofReal (T ^ (2 * finrank ℝ E : ℝ) * (1 + 2 * c * c / ε) ^ finrank ℝ E) *
          ν (ρ ⁻¹' Metric.closedBall 1 ε) := by
        gcongr
        rw [Real.rpow_mul hT₀, Real.rpow_natCast, Real.rpow_two, ← mul_pow]
        gcongr
        calc 1 + 2 * (c * T) * (c * T) / ε ≤ T ^ 2 + 2 * (c * T) * (c * T) / ε := by
              gcongr; exact one_le_pow₀ hT
          _ = T ^ 2 * (1 + 2 * c * c / ε) := by ring
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- A left-invariant measure is σ-finite if it gives finite mass to the pullback of a closed ball
of positive radius about `1` under a homomorphism to the units of a finite-dimensional real
normed algebra. Sublevel sets bounding both the norm and the inverse norm span the group. -/
theorem Measure.sigmaFinite_of_measure_setOf_norm_sub_one_le_ne_top (ν : Measure S)
    [ν.IsMulLeftInvariant]
    (j : S →* Eˣ) {ε : ℝ} (hε : 0 < ε) (hν : ν {s | ‖(j s : E) - 1‖ ≤ ε} ≠ ⊤) :
    SigmaFinite ν := by
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := Set.univ)
    { set := fun m ↦ {s | ‖(j s : E)‖ ≤ m ∧ ‖((j s)⁻¹ : Eˣ).val‖ ≤ m}
      set_mem := fun _ ↦ Set.mem_univ _
      finite := ?_
      spanning := ?_ }
  · intro m
    have h := measure_setOf_norm_le_and_norm_inv_le_le ν j 1 (R := m) (R' := m) hε
    simpa only [one_mul] using h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.lt_top)
  · refine Set.eq_univ_of_forall fun s ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (max ‖(j s : E)‖ ‖((j s)⁻¹ : Eˣ).val‖)
    exact Set.mem_iUnion.2 ⟨m, max_le_iff.mp hm⟩

open MulOpposite in
/-- Let `ν` be a right-invariant measure, `j : S →* Eˣ` and `y : Eˣ`. For `ε > 0`,

`ν {s | ‖j s * y‖ ≤ R ∧ ‖(j s * y)⁻¹‖ ≤ R'} ≤ (1 + 2 R R' / ε) ^ d * ν {s | ‖j s - 1‖ ≤ ε}`,

where `d` is the real dimension of the normed algebra `E`. -/
theorem measure_setOf_norm_le_and_norm_inv_le_le_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant] (j : S →* Eˣ) (y : Eˣ)
    {ε R R' : ℝ} (hε : 0 < ε) :
    ν {s | ‖((j s * y : Eˣ) : E)‖ ≤ R ∧ ‖(((j s * y)⁻¹ : Eˣ) : E)‖ ≤ R'} ≤
      ENNReal.ofReal ((1 + 2 * R * R' / ε) ^ finrank ℝ E) * ν {s | ‖(j s : E) - 1‖ ≤ ε} := by
  let : FiniteDimensional ℝ Eᵐᵒᵖ := (opLinearEquiv ℝ (M := E)).finiteDimensional
  have hdim : finrank ℝ Eᵐᵒᵖ = finrank ℝ E := (opLinearEquiv ℝ (M := E)).finrank_eq.symm
  let νOp : Measure Sᵐᵒᵖ := Measure.map op ν
  have hmap (A : Set Sᵐᵒᵖ) : νOp A = ν (op ⁻¹' A) :=
    measurableEmbedding_mul_op.map_apply ν A
  let unitsOp : Eˣᵐᵒᵖ ≃* (Eᵐᵒᵖ)ˣ := Units.opEquiv.symm
  let jOp : Sᵐᵒᵖ →* (Eᵐᵒᵖ)ˣ := unitsOp.toMonoidHom.comp j.op
  let yOp : (Eᵐᵒᵖ)ˣ := unitsOp (op y)
  have hjOp (s : S) : jOp (op s) = unitsOp (op (j s)) := by
    simp only [jOp, MulEquiv.toMonoidHom_eq_coe, MonoidHom.comp_apply, MonoidHom.op_apply_apply,
      Function.comp_apply, unop_op, MonoidHom.coe_ofClass]
  have hprod (s : S) : yOp * jOp (op s) = unitsOp (op (j s * y)) := by
    rw [hjOp, op_mul, map_mul]
  have hnormInv (u : Eˣ) :
      ‖(((unitsOp (op u))⁻¹ : (Eᵐᵒᵖ)ˣ) : Eᵐᵒᵖ)‖ = ‖((u⁻¹ : Eˣ) : E)‖ := by
    calc
      _ = ‖(unitsOp (op (u⁻¹)) : Eᵐᵒᵖ)‖ := by rw [op_inv, map_inv]
      _ = _ := by simp only [unitsOp, Units.coe_opEquiv_symm, unop_op, MulOpposite.norm_op]
  have hpreTarget : op ⁻¹' {s | ‖((yOp * jOp s : (Eᵐᵒᵖ)ˣ) : Eᵐᵒᵖ)‖ ≤ R ∧
      ‖(((yOp * jOp s)⁻¹ : (Eᵐᵒᵖ)ˣ) : Eᵐᵒᵖ)‖ ≤ R'} =
      {s | ‖((j s * y : Eˣ) : E)‖ ≤ R ∧ ‖(((j s * y)⁻¹ : Eˣ) : E)‖ ≤ R'} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hprod, hnormInv, unitsOp,
      Units.coe_opEquiv_symm, unop_op, MulOpposite.norm_op]
  have hpreBall : op ⁻¹' {s | ‖(jOp s : Eᵐᵒᵖ) - 1‖ ≤ ε} = {s | ‖(j s : E) - 1‖ ≤ ε} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hjOp, unitsOp, Units.coe_opEquiv_symm, unop_op]
    rw [← MulOpposite.norm_unop (op (j s : E) - 1), unop_sub, unop_op, unop_one]
  simpa only [hmap, hpreTarget, hpreBall, hdim] using
    measure_setOf_norm_le_and_norm_inv_le_le νOp jOp yOp (R := R) (R' := R') hε

end MeasureTheory
