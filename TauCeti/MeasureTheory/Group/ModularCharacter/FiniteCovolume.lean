/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Finite covolume forces unimodularity

Let `Λ` be a countable subgroup of a locally compact group `T`, acting on `T` by left
multiplication, and let `μ` be a regular left Haar measure on `T`. If some fundamental domain `D`
of this action has finite measure, then `T` is unimodular: its modular character is trivial, and
`μ` is also right invariant.

Right multiplication by `t` commutes with the left action of `Λ` and preserves `μ`-null sets, so
the preimage `D t⁻¹` of `D` under `x ↦ x * t` is again a fundamental domain and has the measure of
`D`. By Mathlib's convention for `MeasureTheory.Measure.modularCharacter`, the same preimage has
measure `Δ(t) μ D`. As `Λ` is countable, the translates of `D` cover `T` up to a null set, so
`0 < μ D`; with `μ D < ∞` this forces `Δ(t) = 1`. A discrete subgroup of a second countable group
is countable (`countable_of_Lindelof_of_discrete`).

A discrete subgroup of a second countable locally compact Hausdorff group has a measurable
fundamental domain for its left action, supplied by
`TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete`. When the quotient `Λ\T` is compact,
a compact set `K` meets every orbit, and the fundamental domain has
measure at most `μ K`. So a second countable locally compact Hausdorff group with a cocompact
discrete subgroup is unimodular.

If instead `Λ \ T` is given a nonzero finite right invariant measure, for an arbitrary subgroup `Λ`,
then every measurable character `T →* ℝ≥0` that is trivial on `Λ` is trivial. If the modular
character of `T` is trivial on `Λ`, as it is when `Λ` is discrete and such a measure exists, this
gives unimodularity of `T`, even when `Λ \ T` is not compact.

## Main statements

* `MeasureTheory.IsFundamentalDomain.modularCharacter_eq_one_of_measure_ne_top`: a countable
  subgroup acting on the left with a fundamental domain of finite regular Haar measure forces the
  modular character to be trivial.
* `MeasureTheory.IsFundamentalDomain.isMulRightInvariant_of_measure_ne_top`: under the same
  hypotheses the Haar measure is right invariant.
* `Subgroup.modularCharacter_eq_one_of_compactSpace`: a second countable locally compact
  Hausdorff group with a discrete subgroup of compact quotient is unimodular.
* `Subgroup.isInvInvariant_of_isFiniteMeasure_cutoffMeasure`: a Haar measure on a second countable
  locally compact Hausdorff group for which a discrete subgroup has finite covolume is invariant
  under inversion.
* `MonoidHom.eq_one_of_le_ker_of_isFiniteMeasure`: if `Λ \ T` has a nonzero finite right invariant
  measure, then a measurable character `T →* ℝ≥0` that is trivial on `Λ` is trivial.

## Provenance

The statements of `MeasureTheory.IsFundamentalDomain.modularCharacter_eq_one_of_measure_ne_top` and
`MeasureTheory.IsFundamentalDomain.isMulRightInvariant_of_measure_ne_top` are adapted from
`New.isMulRightInvariant_of_finite_covolume`
(file `src/Lib/Adelic/QuotientMeasure/Basic.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
covolume is the total mass of a quotient measure built from a cutoff weight; here the hypothesis is
a null-measurable fundamental domain in the sense of `MeasureTheory.IsFundamentalDomain`, and the
proofs, by right translation of the fundamental domain, are new here.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015,
  Proposition 4.1.18.
-/

public section

open MeasureTheory Measure Set
open scoped NNReal ENNReal Pointwise

/-- Let `Λ` be a subgroup of `T` such that `Λ \ T` has a nonzero finite right invariant measure.
Then every measurable character `χ : T →* ℝ≥0` that is trivial on `Λ` is trivial.
In particular `T` is unimodular if its modular character is trivial on `Λ`. -/
theorem MonoidHom.eq_one_of_le_ker_of_isFiniteMeasure {T : Type*} [Group T] [MeasurableSpace T]
    {χ : T →* ℝ≥0} (hχ : Measurable χ) {Λ : Subgroup T} (hΛ : Λ ≤ χ.ker)
    (ν : Measure (MulAction.orbitRel.Quotient Λ T))
    [SMulInvariantMeasure Tᵐᵒᵖ (MulAction.orbitRel.Quotient Λ T) ν] [IsFiniteMeasure ν]
    [NeZero ν] : χ = 1 := by
  have hχ0 (t : T) : 0 < χ t := ((Group.isUnit t).map χ).ne_zero.bot_lt
  suffices h : ∀ t, χ t ≤ 1 by
    ext t
    have ht : 1 ≤ χ t := by simpa [map_inv, inv_le_one₀ (hχ0 t)] using h t⁻¹
    simpa using (h t).antisymm ht
  intro t
  by_contra! ht
  -- `χ` descends to a function `F` on `Λ \ T`, which right translation by `t` multiplies by `χ t`.
  -- By invariance `{F ≤ a}` and `{F ≤ a * χ t}` have the same measure for every `a`, so the sets
  -- `{F ≤ χ t ^ n}`, `n ∈ ℤ`, all have the same measure. Their union is `Λ \ T` and their
  -- intersection is empty, so `ν = 0`.
  obtain ⟨F, hF, hFχ⟩ := exists_measurable_quotient_mk_eq hχ (H := Λ) fun l x ↦ by
    simp [Subgroup.smul_def, MonoidHom.mem_ker.1 (hΛ l.property)]
  have hF0 (q) : 0 < F q := by
    induction q using Quotient.inductionOn with | _ x
    exact (hFχ x).symm ▸ hχ0 x
  have hFt (q) : F (MulOpposite.op t • q) = F q * χ t := by
    induction q using Quotient.inductionOn with | _ x
    rw [MulAction.orbitRel.Quotient.smul_mk, hFχ, hFχ, op_smul_eq_mul, map_mul]
  have hstep (a : ℝ≥0) : ν (F ⁻¹' Iic (a * χ t)) = ν (F ⁻¹' Iic a) := by
    rw [← SMulInvariantMeasure.measure_preimage_smul (μ := ν) (MulOpposite.op t)
      (hF measurableSet_Iic)]
    congr 1
    ext q
    simp [hFt, mul_le_mul_iff_left₀ (hχ0 t)]
  have hup (n : ℕ) : ν (F ⁻¹' Iic (χ t ^ n)) = ν (F ⁻¹' Iic 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hstep, ih]
  have hdown (n : ℕ) : ν (F ⁻¹' Iic ((χ t)⁻¹ ^ n)) = ν (F ⁻¹' Iic 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [← hstep, pow_succ, inv_mul_cancel_right₀ (hχ0 t).ne', ih]
  have hunion : ⋃ n : ℕ, F ⁻¹' Iic (χ t ^ n) = univ :=
    iUnion_eq_univ_iff.2 fun q ↦ (pow_unbounded_of_one_lt (F q) ht).imp fun _ ↦ le_of_lt
  have hinter : ⋂ n : ℕ, F ⁻¹' Iic ((χ t)⁻¹ ^ n) = ∅ :=
    iInter_eq_empty_iff.2 fun q ↦
      (exists_pow_lt_of_lt_one (hF0 q) (inv_lt_one_of_one_lt₀ ht)).imp fun _ ↦ not_le_of_gt
  have h1 := tendsto_measure_iUnion_atTop (μ := ν) (s := fun n : ℕ ↦ F ⁻¹' Iic (χ t ^ n))
    fun _ _ hmn ↦ preimage_mono (Iic_subset_Iic.2 (pow_le_pow_right₀ ht.le hmn))
  have h0 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ ↦ F ⁻¹' Iic ((χ t)⁻¹ ^ n))
    (fun _ ↦ (hF measurableSet_Iic).nullMeasurableSet)
    (fun _ _ hmn ↦ preimage_mono (Iic_subset_Iic.2
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht.le) hmn)))
    ⟨0, measure_ne_top ν _⟩
  simp only [Function.comp_def, hup, hunion] at h1
  simp only [Function.comp_def, hdown, hinter, measure_empty] at h0
  exact NeZero.ne ν (Measure.measure_univ_eq_zero.1 (tendsto_nhds_unique h1 h0))

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]

namespace MeasureTheory.IsFundamentalDomain

variable [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [μ.IsHaarMeasure] [μ.Regular]
  {Λ : Subgroup T} [Countable Λ] {D : Set T}

/-- **Finite covolume forces unimodularity.** If a countable subgroup `Λ`, acting on `T` by left
multiplication, has a fundamental domain of finite measure for a regular Haar measure, then the
modular character of `T` is trivial. -/
theorem modularCharacter_eq_one_of_measure_ne_top (hD : IsFundamentalDomain Λ D μ)
    (hDμ : μ D ≠ ∞) : (modularCharacter : T →* ℝ≥0) = 1 := by
  ext t
  -- Right translation commutes with the left action and preserves null sets.
  have hDt : IsFundamentalDomain Λ ((· * t) ⁻¹' D) μ :=
    hD.preimage_of_equiv (quasiMeasurePreserving_mul_right_of_regular μ t) Function.bijective_id
      fun g x ↦ smul_mul_assoc g x t
  have h := hDt.measure_eq hD
  rw [measure_preimage_mul_right_eq_modularCharacter_mul_of_regular,
    ENNReal.mul_eq_right (hD.measure_ne_zero (NeZero.ne μ)) hDμ] at h
  exact_mod_cast h

/-- If a countable subgroup, acting on `T` by left multiplication, has a fundamental domain of
finite measure for a regular Haar measure `μ`, then `μ` is also right invariant. -/
theorem isMulRightInvariant_of_measure_ne_top (hD : IsFundamentalDomain Λ D μ)
    (hDμ : μ D ≠ ∞) : μ.IsMulRightInvariant :=
  ⟨fun t ↦ by
    rw [map_right_mul_eq_modularCharacter_smul_of_regular,
      hD.modularCharacter_eq_one_of_measure_ne_top hDμ, one_apply, one_smul]⟩

end MeasureTheory.IsFundamentalDomain

namespace Subgroup

variable [SecondCountableTopology T] [T2Space T] (Λ : Subgroup T) [DiscreteTopology Λ]

/-- **A cocompact discrete subgroup forces unimodularity.** A second countable locally compact
Hausdorff group with a discrete subgroup of compact quotient has trivial modular character. -/
theorem modularCharacter_eq_one_of_compactSpace [CompactSpace (MulAction.orbitRel.Quotient Λ T)] :
    (modularCharacter : T →* ℝ≥0) = 1 := by
  borelize T
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨D, -, hD, hDμ⟩ := Λ.exists_isFundamentalDomain_measure_lt_top (haar : Measure T)
  exact hD.modularCharacter_eq_one_of_measure_ne_top hDμ.ne

/-- **Haar measures on a group with a lattice are inversion invariant.** Let `Λ` be a discrete
subgroup of a second countable locally compact Hausdorff group `T`, and `μ` a Haar measure on `T`.
If `Λ \ T` has finite volume for `μ`, then `μ` is invariant under inversion. This applies if the
space `T ⧸ Λ` of left cosets is compact, by `Subgroup.instIsFiniteMeasureCutoffMeasure`. -/
theorem isInvInvariant_of_isFiniteMeasure_cutoffMeasure [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [μ.IsHaarMeasure] [IsFiniteMeasure (Λ.cutoffMeasure μ)] :
    μ.IsInvInvariant := by
  have := Λ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := μ)
  exact isInvInvariant_of_isMulRightInvariant μ

end Subgroup
