/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.Algebra.AsymptoticCone
public import TauCeti.Probability.RandomClosedSet.Capacity

import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import Mathlib.Dynamics.Ergodic.Conservative
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Probability.RandomClosedSet.Operations
import TauCeti.Topology.Algebra.Closeds

/-!
# Stationary and isotropic random closed sets

A random closed set `Z` is **stationary** when its law is invariant under every translation, and
**isotropic** when its law is invariant under every linear isometry. Both properties can be read
off the capacity functional `T(C) = P(Z ∩ C ≠ ∅)`: they say that `T` is invariant under
translations, respectively linear isometries, of compact sets.

Translating by `-u` preserves the law of a stationary random closed set `Z`. So by Poincaré's
recurrence theorem, for each fixed compact set `K`, almost surely, if `Z` hits `K` then it hits
`K + n • u` for infinitely many `n`. Hence a stationary random closed set is almost surely empty or
has every vector as an asymptotic direction. A closed convex set with every asymptotic direction is
the whole space, and a bounded set has only the asymptotic direction `0`; this gives the two parts
of Schneider and Weil's theorem on stationary random closed sets, without passing to the convex
hull. The compact sets `K` are taken from a countable cover of the space, so these results are
stated for σ-compact spaces; those that treat all directions at once also need a separable space.
Every finite-dimensional space is both.

## Main definitions

* `TauCeti.RandomClosedSet.IsStationary P Z`: the law of `Z` under `P` is translation invariant.
* `TauCeti.RandomClosedSet.IsIsotropic P Z`: the law of `Z` under `P` is invariant under linear
  isometries.

## Main results

* `TauCeti.RandomClosedSet.isStationary_iff_measurePreserving`,
  `TauCeti.RandomClosedSet.isIsotropic_iff_measurePreserving`: stationarity and isotropy as
  properties of the law.
* `TauCeti.RandomClosedSet.IsStationary.measure_setOf_mem_eq`: for a stationary random closed set
  the probability `P(x ∈ Z)` does not depend on `x`.
* `TauCeti.RandomClosedSet.isStationary_iff_capacity`,
  `TauCeti.RandomClosedSet.isIsotropic_iff_capacity`: stationarity and isotropy in terms of the
  capacity functional.
* `TauCeti.RandomClosedSet.IsStationary.ae_notMem`: in a locally compact, second-countable
  topological group with measurable open sets, a stationary random closed set that is almost surely
  null for a nonzero s-finite measure, under an s-finite base measure, misses every fixed point
  almost surely.
* `TauCeti.RandomClosedSet.IsStationary.ae_eq_empty_or_asymptoticCone_eq_univ`: a stationary random
  closed set is almost surely empty or has every vector as an asymptotic direction.
* `TauCeti.RandomClosedSet.IsStationary.ae_eq_empty_or_eq_univ_of_convex`: a stationary random
  closed set that is almost surely convex is almost surely empty or the whole space.
* `TauCeti.RandomClosedSet.IsStationary.ae_eq_empty_or_not_isBounded`: in a nontrivial σ-compact
  normed space, a stationary random closed set is almost surely empty or unbounded.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Definition 2.4.1
  and Theorem 2.4.4, p. 39, and Theorem 2.4.5, p. 41.
-/

public section

open MeasureTheory Set Filter TopologicalSpace

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The law of a random closed set `Z` is invariant under a homeomorphism `h` exactly when its
capacity functional is invariant under `h` on compact sets. The set `(Z ω).preimage h.symm` is the
image of `Z ω` under `h`. -/
theorem map_preimage_symm_eq_map_iff_capacity {E : Type*} [TopologicalSpace E]
    [IsFiniteMeasure P] {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) (h : E ≃ₜ E) :
    P.map (fun ω ↦ (Z ω).preimage h.symm.continuous) = P.map Z ↔
      ∀ C : Set E, IsCompact C → capacity P Z (h '' C) = capacity P Z C := by
  have hZh := (measurable_fell_preimage h.symm.continuous).comp_aemeasurable hZ
  refine ⟨fun H C hC ↦ ?_, fun H ↦
    map_eq_of_measure_univ_eq_of_capacity_eq rfl hZh hZ fun C hC ↦ ?_⟩
  · rw [← capacity_eq_of_map_eq hZh hZ H (hC.image h.continuous)]
    simp [Function.comp_def, image_image]
  · simpa [Function.comp_def, image_image] using
      (H _ (hC.image h.symm.continuous)).symm

/-- The law of a random closed set `Z` is invariant under taking preimages by a continuous map `f`
exactly when that operation on closed sets preserves the law. -/
theorem map_preimage_eq_map_iff_measurePreserving {E : Type*} [TopologicalSpace E]
    {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) {f : E → E} (hf : Continuous f) :
    P.map (fun ω ↦ (Z ω).preimage hf) = P.map Z ↔
      MeasurePreserving (fun F : Closeds E ↦ F.preimage hf) (P.map Z) (P.map Z) := by
  have hm := measurable_fell_preimage hf
  rw [← Function.comp_def (fun F : Closeds E ↦ F.preimage hf),
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ]
  exact ⟨fun h ↦ ⟨hm, h⟩, fun h ↦ h.map_eq⟩

/-- If the preimage of a random closed set `Z` by a continuous map `f` is almost surely obtained
from `Z` by a measure-preserving map of the probability space, then it has the law of `Z`. -/
theorem map_preimage_eq_map_of_measurePreserving {E : Type*} [TopologicalSpace E]
    {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) {f : E → E} (hf : Continuous f) {T : Ω → Ω}
    (hT : MeasurePreserving T P P) (hTZ : ∀ᵐ ω ∂P, Z (T ω) = (Z ω).preimage hf) :
    P.map (fun ω ↦ (Z ω).preimage hf) = P.map Z := by
  rw [← Measure.map_congr hTZ, ← Function.comp_def Z,
    ← AEMeasurable.map_map_of_aemeasurable (hT.map_eq.symm ▸ hZ) hT.aemeasurable, hT.map_eq]

section Stationary

section Group

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
  {Z : Ω → Closeds E}

/-- A random closed set `Z` is **stationary** under `P` when its law is invariant under every
translation: `Z + x` has the law of `Z` for every `x`. Here
`(Z ω).preimage (continuous_sub_right x)` is the closed set `Z ω + x`. -/
def IsStationary (P : Measure Ω) (Z : Ω → Closeds E) : Prop :=
  ∀ x : E, P.map (fun ω ↦ (Z ω).preimage (continuous_sub_right x)) = P.map Z

theorem isStationary_iff : IsStationary P Z ↔
    ∀ x : E, P.map (fun ω ↦ (Z ω).preimage (continuous_sub_right x)) = P.map Z :=
  Iff.rfl

/-- Stationarity is a property of the law: a random closed set is stationary exactly when every
translation of closed sets preserves its law. -/
theorem isStationary_iff_measurePreserving (hZ : AEMeasurable Z P) : IsStationary P Z ↔
    ∀ x : E, MeasurePreserving (fun F : Closeds E ↦ F.preimage (continuous_sub_right x))
      (P.map Z) (P.map Z) :=
  forall_congr' fun x ↦ map_preimage_eq_map_iff_measurePreserving hZ (continuous_sub_right x)

/-- The probability that a stationary random closed set contains a point does not depend on the
point. -/
theorem IsStationary.measure_setOf_mem_eq (hs : IsStationary P Z) (hZ : AEMeasurable Z P)
    (x y : E) : P {ω | x ∈ Z ω} = P {ω | y ∈ Z ω} := by
  have hmeas (z : E) : MeasurableSet {F : Closeds E | z ∈ F} := by
    simpa only [compl_ofPred, disjoint_singleton_right, SetLike.mem_coe, not_not] using
      (measurableSet_fell_setOf_disjoint (isCompact_singleton (x := z))).compl
  have hpre : AEMeasurable (fun ω ↦ (Z ω).preimage (continuous_sub_right (-x + y))) P :=
    (measurable_fell_preimage (continuous_sub_right (-x + y))).comp_aemeasurable hZ
  have h := congrArg (fun ν : Measure (Closeds E) ↦ ν {F : Closeds E | y ∈ F})
    (isStationary_iff.1 hs (-x + y))
  simp only [Measure.map_apply_of_aemeasurable hpre (hmeas y),
    Measure.map_apply_of_aemeasurable hZ (hmeas y)] at h
  simpa [← SetLike.mem_coe, sub_eq_add_neg] using h

/-- If every translate `Z + x` is almost surely obtained from `Z` by a measure-preserving map of
the probability space, then `Z` is stationary. -/
theorem isStationary_of_measurePreserving (hZ : AEMeasurable Z P) {T : E → Ω → Ω}
    (hT : ∀ x, MeasurePreserving (T x) P P)
    (hTZ : ∀ x, ∀ᵐ ω ∂P, Z (T x ω) = (Z ω).preimage (continuous_sub_right x)) :
    IsStationary P Z :=
  fun x ↦ map_preimage_eq_map_of_measurePreserving hZ (continuous_sub_right x) (hT x) (hTZ x)

/-- **Stationarity from the capacity functional.** A random closed set is stationary exactly when
its capacity functional is translation invariant on compact sets. -/
theorem isStationary_iff_capacity [IsFiniteMeasure P] (hZ : AEMeasurable Z P) :
    IsStationary P Z ↔
      ∀ (x : E) (C : Set E), IsCompact C → capacity P Z ((· + x) '' C) = capacity P Z C := by
  refine forall_congr' fun x ↦ ?_
  simp_rw [Closeds.preimage_sub_right_eq_preimage_addRight_symm]
  rw [map_preimage_symm_eq_map_iff_capacity hZ, Homeomorph.coe_addRight]

/-- **An almost surely null stationary random closed set misses every fixed point almost surely.**
Let `Z` be a stationary random closed set in a locally compact, second-countable topological group
with measurable open sets, under an s-finite measure `P`, and let `μ` be a nonzero s-finite measure
on the group, for instance a Haar measure. If `Z` is almost surely `μ`-null, then each point `x`
lies outside `Z` almost surely. -/
theorem IsStationary.ae_notMem [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SFinite P] (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (μ : Measure E) [SFinite μ] [NeZero μ]
    (hμ : ∀ᵐ ω ∂P, μ (Z ω : Set E) = 0) (x : E) : ∀ᵐ ω ∂P, x ∉ Z ω := by
  have hmem := measurableSet_fell_setOfPred_mem (X := E)
  have hsec (y : E) : MeasurableSet {F : Closeds E | y ∈ F} := measurable_prodMk_left hmem
  -- By stationarity, the probability that `Z` contains `y` is the same for every `y`.
  have hinv (y : E) : P.map Z {F | y ∈ F} = P.map Z {F | (0 : E) ∈ F} := by
    rw [← ((isStationary_iff_measurePreserving hZ).1 hs (-y)).measure_preimage
      (hsec 0).nullMeasurableSet]
    congr 1
    ext F
    simp [← SetLike.mem_coe, Closeds.coe_preimage]
  -- Integrated over `y`, it gives the mean `μ`-measure of `Z`, which vanishes.
  have hint : ∫⁻ y, P.map Z {F | y ∈ F} ∂μ = 0 := by
    calc ∫⁻ y, P.map Z {F | y ∈ F} ∂μ
        = μ.prod (P.map Z) {p : E × Closeds E | p.1 ∈ (p.2 : Set E)} :=
          (Measure.prod_apply hmem).symm
      _ = ∫⁻ F, μ (F : Set E) ∂P.map Z := Measure.prod_apply_symm hmem
      _ = ∫⁻ ω, μ (Z ω : Set E) ∂P :=
          lintegral_map' (measurable_measure_prodMk_right hmem).aemeasurable hZ
      _ = 0 := lintegral_eq_zero_of_ae_eq_zero hμ
  simp_rw [hinv, lintegral_const] at hint
  have h0 := (mul_eq_zero.1 hint).resolve_right (Measure.measure_univ_ne_zero.2 (NeZero.ne μ))
  exact ae_of_ae_map hZ (measure_eq_zero_iff_ae_notMem.1 ((hinv x).trans h0))

end Group

section Module

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] [Module ℝ E]
  [ContinuousSMul ℝ E] [SigmaCompactSpace E] [IsFiniteMeasure P] {Z : Ω → Closeds E}

/-- In a σ-compact space, a stationary random closed set is almost surely empty or has a given
vector `u` as an asymptotic direction. -/
theorem IsStationary.ae_eq_empty_or_mem_asymptoticCone (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (u : E) :
    ∀ᵐ ω ∂P, (Z ω : Set E) = ∅ ∨ u ∈ asymptoticCone ℝ (Z ω : Set E) := by
  -- By recurrence of the translation by `-u`, almost every closed set that hits a compact set `K`
  -- hits `K + n • u` for infinitely many `n`.
  have hrec := ae_all_iff.2 fun m ↦
    ((isStationary_iff_measurePreserving hZ).1 hs (-u)).conservative.ae_mem_imp_frequently_image_mem
      (measurableSet_setOf_inter_nonempty_of_isCompact measurable_id
        (isCompact_compactCovering E m)).nullMeasurableSet
  have hiter (n : ℕ) (F : Closeds E) (y : E) :
      y ∈ (fun F : Closeds E ↦ F.preimage (continuous_sub_right (-u)))^[n] F ↔ y + n • u ∈ F := by
    induction n generalizing F with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, ← SetLike.mem_coe, Closeds.coe_preimage]
      simp [succ_nsmul, add_assoc]
  filter_upwards [ae_of_ae_map hZ hrec] with ω hω
  refine (Z ω : Set E).eq_empty_or_nonempty.imp_right fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨m, hm⟩ := exists_mem_compactCovering x
  refine mem_asymptoticCone_of_frequently_add_smul_mem tendsto_natCast_atTop_atTop
    ((isCompact_compactCovering E m).isVonNBounded ℝ) ((hω m ⟨x, hx, hm⟩).mono fun n hn ↦ ?_)
  obtain ⟨y, hyZ, hyK⟩ := hn
  exact ⟨y, hyK, by simpa only [Nat.cast_smul_eq_nsmul, SetLike.mem_coe] using (hiter n _ y).1 hyZ⟩

variable [SeparableSpace E]

/-- **Stationary random closed sets extend in every direction**: in a separable and σ-compact space,
a stationary random closed set is almost surely empty or has every vector as an asymptotic
direction. -/
theorem IsStationary.ae_eq_empty_or_asymptoticCone_eq_univ (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) :
    ∀ᵐ ω ∂P, (Z ω : Set E) = ∅ ∨ asymptoticCone ℝ (Z ω : Set E) = univ := by
  filter_upwards [ae_all_iff.2 fun n ↦ hs.ae_eq_empty_or_mem_asymptoticCone hZ (denseSeq E n)]
    with ω hω
  refine or_iff_not_imp_left.2 fun hne ↦ ?_
  rw [← isClosed_asymptoticCone.closure_eq, ← dense_iff_closure_eq]
  exact (denseRange_denseSeq E).mono (range_subset_iff.2 fun n ↦ (hω n).resolve_left hne)

/-- **Convex stationary sets are trivial.** A stationary random closed set that is almost surely
convex, in a separable and σ-compact space, is almost surely empty or the whole space. -/
theorem IsStationary.ae_eq_empty_or_eq_univ_of_convex (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (hconv : ∀ᵐ ω ∂P, Convex ℝ (Z ω : Set E)) :
    ∀ᵐ ω ∂P, (Z ω : Set E) = ∅ ∨ (Z ω : Set E) = univ := by
  filter_upwards [hs.ae_eq_empty_or_asymptoticCone_eq_univ hZ, hconv] with ω hω hc
  refine (Z ω : Set E).eq_empty_or_nonempty.imp_right fun ⟨x, hx⟩ ↦ eq_univ_of_forall fun y ↦ ?_
  have hyx : y - x ∈ asymptoticCone ℝ (Z ω : Set E) := by
    rw [hω.resolve_left (nonempty_of_mem hx).ne_empty]
    exact mem_univ _
  simpa using hc.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone (Z ω).isClosed zero_le_one hyx hx

end Module

/-- **Stationary sets are unbounded.** In a nontrivial σ-compact normed space, in particular in
`ℝ^d` with `d ≥ 1`, a stationary random closed set is almost surely empty or unbounded. In the
trivial space the whole space is stationary, nonempty and bounded. -/
theorem IsStationary.ae_eq_empty_or_not_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SigmaCompactSpace E] [Nontrivial E] [IsFiniteMeasure P]
    {Z : Ω → Closeds E} (hs : IsStationary P Z) (hZ : AEMeasurable Z P) :
    ∀ᵐ ω ∂P, (Z ω : Set E) = ∅ ∨ ¬ Bornology.IsBounded (Z ω : Set E) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  filter_upwards [hs.ae_eq_empty_or_mem_asymptoticCone hZ u] with ω hω
  exact hω.imp_right fun h hb ↦ hu (asymptoticCone_subset_singleton_of_bounded hb h)

end Stationary

section Isotropic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {Z : Ω → Closeds E}

/-- A random closed set `Z` is **isotropic** under `P` when its law is invariant under every linear
isometry `f` of the space, including the improper ones. Here `(Z ω).preimage f.symm.continuous` is
the closed set `f '' Z ω`. -/
def IsIsotropic (P : Measure Ω) (Z : Ω → Closeds E) : Prop :=
  ∀ f : E ≃ₗᵢ[ℝ] E, P.map (fun ω ↦ (Z ω).preimage f.symm.continuous) = P.map Z

theorem isIsotropic_iff : IsIsotropic P Z ↔
    ∀ f : E ≃ₗᵢ[ℝ] E, P.map (fun ω ↦ (Z ω).preimage f.symm.continuous) = P.map Z :=
  Iff.rfl

/-- Isotropy is a property of the law: a random closed set is isotropic exactly when every linear
isometry, acting on closed sets, preserves its law. -/
theorem isIsotropic_iff_measurePreserving (hZ : AEMeasurable Z P) : IsIsotropic P Z ↔
    ∀ f : E ≃ₗᵢ[ℝ] E, MeasurePreserving (fun F : Closeds E ↦ F.preimage f.symm.continuous)
      (P.map Z) (P.map Z) :=
  forall_congr' fun f ↦ map_preimage_eq_map_iff_measurePreserving hZ f.symm.continuous

/-- If every image `f '' Z` under a linear isometry `f` is almost surely obtained from `Z` by a
measure-preserving map of the probability space, then `Z` is isotropic. -/
theorem isIsotropic_of_measurePreserving (hZ : AEMeasurable Z P) {T : (E ≃ₗᵢ[ℝ] E) → Ω → Ω}
    (hT : ∀ f, MeasurePreserving (T f) P P)
    (hTZ : ∀ f : E ≃ₗᵢ[ℝ] E, ∀ᵐ ω ∂P, Z (T f ω) = (Z ω).preimage f.symm.continuous) :
    IsIsotropic P Z :=
  fun f ↦ map_preimage_eq_map_of_measurePreserving hZ f.symm.continuous (hT f) (hTZ f)

/-- **Isotropy from the capacity functional.** A random closed set is isotropic exactly when its
capacity functional is invariant under linear isometries on compact sets. -/
theorem isIsotropic_iff_capacity [IsFiniteMeasure P] (hZ : AEMeasurable Z P) :
    IsIsotropic P Z ↔
      ∀ (f : E ≃ₗᵢ[ℝ] E) (C : Set E), IsCompact C → capacity P Z (f '' C) = capacity P Z C :=
  forall_congr' fun f ↦ map_preimage_symm_eq_map_iff_capacity hZ f.toHomeomorph

end Isotropic

end TauCeti.RandomClosedSet
