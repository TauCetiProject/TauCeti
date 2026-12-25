/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import TauCeti.MeasureTheory.OuterMeasure.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Tight
import TauCeti.Topology.Order.Cadlag.TestFunctions

/-!
# Tightness in the Skorokhod space through test functions

Let `H` be a sufficiently rich set of continuous real functions on `E`. A set `S` of laws of càdlàg
paths in `E` is tight for the J1 topology if and only if it satisfies the compact containment
condition and, for each `h ∈ H`, the laws of the real paths `h ∘ x` form a tight set
(`TauCeti.Cadlag.isTightMeasureSet_iff_map`). Compact containment means that on every bounded time
interval, up to small probability, the paths stay in a compact set, the same for all laws of `S`.
Under this condition, tightness of paths in `E` thus reduces to tightness of real paths. The set `H`
has to approximate every bounded continuous function uniformly on compact sets. For instance, `H`
may be a set of bounded continuous functions that is dense for uniform convergence on compact sets.

Both conditions matter. The laws of the constant real paths `n` are not tight, although their images
under every bounded continuous function are: compact containment fails. Nor does it suffice that `H`
separates the points of `E`, for instance that it consists of the coordinates of `ℝ × ℝ`: the first
coordinate of a path may jump shortly before the second one, and then each coordinate has a single
jump while the path has two.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.1, p. 142. They deduce sufficiency from a criterion with conditional moments
  of increments. Here it follows from a deterministic bound of the càdlàg modulus,
  `IsCompact.exists_finset_cadlagModulus_lt`.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoEMetricSpace E] {S : Set (Measure (Cadlag E))}

/-- **Tightness through test functions** (Ethier and Kurtz, Theorem 9.1, p. 142). Let `H` be a set
of continuous real functions on `E` that approximates every bounded continuous function uniformly on
compact sets. A set `S` of measures on the space of càdlàg paths in `E` is tight for the J1 topology
iff

* for every `T` and `η > 0` there is a compact set `K` such that, for every `P ∈ S`, the paths that
  leave `K` during `[0, T]` have measure at most `η`; and
* for every `h ∈ H`, the images of the measures of `S` under `x ↦ h ∘ x` form a tight set.

Ethier and Kurtz assume the first condition and state the equivalence of tightness with the second
one. They consider probability measures, a complete separable `E` and bounded functions `h`; none of
this is needed. -/
theorem isTightMeasureSet_iff_map {H : Set (E → ℝ)} (hHc : ∀ h ∈ H, Continuous h)
    (hH : ∀ f : E →ᵇ ℝ, ⇑f ∈ closureOnCompacts H) :
    IsTightMeasureSet S ↔
      (∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
        ∀ P ∈ S, P {x | ∃ t ≤ T, x t ∉ K} ≤ η) ∧
      ∀ h ∈ H, IsTightMeasureSet (Measure.map (map h) '' S) := by
  refine ⟨fun hS ↦ ⟨(isTightMeasureSet_iff.1 hS).1, fun h hh ↦ hS.map (hHc h hh).cadlagMap⟩,
    fun ⟨hcc, hmap⟩ ↦ isTightMeasureSet_iff.2 ⟨hcc, fun T hT ε η hε hη ↦ ?_⟩⟩
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨K, hK, hKS⟩ := hcc (T + 2) (η / 2) hη2
  obtain ⟨F, hFH, hF⟩ := hK.exists_finset_cadlagModulus_lt hH hε
  -- For small `δ` the images of the paths under each of the finitely many `h ∈ F` have small
  -- modulus.
  have hmod : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ h ∈ F, ∀ P ∈ S,
      P {x | 1 ≤ cadlagModulus (h ∘ x) δ (T + 2)} ≤ η / 2 / F.card := by
    refine (eventually_all_finset F).2 fun h hh ↦ ?_
    have hhc := hHc h (hFH hh)
    obtain ⟨δ₀, hδ₀, hS⟩ := (isTightMeasureSet_iff.1 (hmap h (hFH hh))).2 (T + 2) (by positivity)
      1 (η / 2 / F.card) one_pos (ENNReal.div_pos hη2.ne' (ENNReal.natCast_ne_top _))
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ P hP
    refine (measure_mono fun x hx ↦ ?_).trans
      ((Measure.le_map_apply hhc.cadlagMap.measurable.aemeasurable _).trans
        (hS _ (mem_image_of_mem _ hP)))
    rw [mem_preimage, mem_ofPred_eq, coe_map x hhc]
    exact le_trans hx (monotone_cadlagModulus _ _ hδ.2)
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := (hmod.and (Ioc_mem_nhdsGT one_pos)).exists
  have hsub : {x : Cadlag E | ε ≤ cadlagModulus x (δ / 3) T} ⊆ {x | ∃ t ≤ T + 2, x t ∉ K} ∪
      ⋃ h ∈ F, {x | 1 ≤ cadlagModulus (h ∘ x) δ (T + 2)} := by
    intro x hx
    by_contra hx'
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_le, not_exists, not_not,
      exists_prop, not_and] at hx'
    exact (hF x (δ / 3) δ T (T + 2) x.isCadlag.isRightContinuous hT (by linarith) (by linarith)
      (fun t ht ↦ hx'.1 t ht.le) hx'.2).not_ge hx
  refine ⟨δ / 3, by positivity, fun P hP ↦ ?_⟩
  calc P _ ≤ P {x | ∃ t ≤ T + 2, x t ∉ K} +
        P (⋃ h ∈ F, {x | 1 ≤ cadlagModulus (h ∘ x) δ (T + 2)}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := add_le_add (hKS P hP)
        (measure_biUnion_finset_le_of_forall_le_div_card fun h hh ↦ hδ h hh P hP)
    _ = η := ENNReal.add_halves η

end TauCeti.Cadlag
