/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Finite coordinate truncation in Lp of sequences

Finite coordinate truncations of sequence-valued functions preserve the `Lp` norm bound.
When both exponents are finite, they converge strongly along exhausting finite coordinate sets.
-/

public noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology lp

namespace MeasureTheory.Lp

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [DecidableEq ι]
  [NontriviallyNormedField 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Retain a finite set of spatial coordinates in an `Lp` sequence-valued function. -/
def coordinateTruncation (s : Finset ι) :
    Lp ℓ^p(ι, 𝕜) q μ →L[𝕜] Lp ℓ^p(ι, 𝕜) q μ :=
  (lp.diagonalTruncation (p := p) (1 : ℓ^∞(ι, 𝕜)) s).compLpL q μ

/-- Coordinate truncation is the lift of diagonal truncation to `Lp`. -/
theorem coordinateTruncation_def (s : Finset ι) :
    coordinateTruncation (μ := μ) (q := q) s =
      (lp.diagonalTruncation (p := p) (1 : ℓ^∞(ι, 𝕜)) s).compLpL q μ :=
  (rfl)

/-- Spatial truncation of an `Lp` class acts almost everywhere pointwise. -/
theorem coeFn_coordinateTruncation (s : Finset ι) (F : Lp ℓ^p(ι, 𝕜) q μ) :
    coordinateTruncation s F =ᵐ[μ]
      fun t ↦ lp.diagonalTruncation (1 : ℓ^∞(ι, 𝕜)) s (F t) :=
  (lp.diagonalTruncation (1 : ℓ^∞(ι, 𝕜)) s).coeFn_compLpL F

/-- Truncation to the empty set is the zero operator. -/
@[simp]
theorem coordinateTruncation_empty :
    coordinateTruncation (μ := μ) (𝕜 := 𝕜) (p := p) (q := q) (∅ : Finset ι) = 0 := by
  ext1 F
  simp only [zero_apply]
  apply Lp.ext
  filter_upwards [coeFn_coordinateTruncation (∅ : Finset ι) F, Lp.coeFn_zero ℓ^p(ι, 𝕜) q μ]
    with t ht hz
  rw [ht, hz]
  simp

/-- Truncation fixes exactly the functions supported almost everywhere on the retained set. -/
theorem coordinateTruncation_eq_self_iff (s : Finset ι) (F : Lp ℓ^p(ι, 𝕜) q μ) :
    coordinateTruncation s F = F ↔ ∀ᵐ t ∂μ, ∀ i ∉ s, F t i = 0 := by
  constructor
  · intro h
    have hp := coeFn_coordinateTruncation s F
    rw [h] at hp
    filter_upwards [hp] with t ht i hi
    simpa [hi] using congrArg (fun x : ℓ^p(ι, 𝕜) ↦ x i) ht
  · intro h
    apply Lp.ext
    filter_upwards [h, coeFn_coordinateTruncation s F] with t ht hF
    rw [hF]
    ext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, ht i hi]

/-- Spatial truncation does not increase the `Lp` norm. -/
theorem norm_coordinateTruncation_le (s : Finset ι) :
    ‖coordinateTruncation (μ := μ) (𝕜 := 𝕜) (p := p) (q := q) s‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compLpL_le _).trans
    (lp.norm_diagonalTruncation_le _ _ zero_le_one (by simp))

/-- Coordinate truncation is nonexpansive. -/
theorem norm_coordinateTruncation_apply_le (s : Finset ι)
    (F : Lp ℓ^p(ι, 𝕜) q μ) : ‖coordinateTruncation s F‖ ≤ ‖F‖ := by
  have h := (coordinateTruncation (μ := μ) (𝕜 := 𝕜) (p := p) (q := q) s).le_opNorm F
  exact h.trans ((mul_le_mul_of_nonneg_right (norm_coordinateTruncation_le
    (μ := μ) (𝕜 := 𝕜) (p := p) (q := q) s) (norm_nonneg F)).trans_eq (one_mul _))

/-- Retaining the same coordinates twice is the same as retaining them once. -/
@[simp]
theorem coordinateTruncation_idempotent (s : Finset ι)
    (F : Lp ℓ^p(ι, 𝕜) q μ) :
    coordinateTruncation s (coordinateTruncation s F) = coordinateTruncation s F := by
  simp only [coordinateTruncation_def, ContinuousLinearMap.compLpL_compLpL]
  congr 2
  ext x i
  by_cases hi : i ∈ s <;> simp [hi]

/-- The norm of the coordinate truncation error decreases as more coordinates are retained. -/
theorem norm_coordinateTruncation_sub_le (F : Lp ℓ^p(ι, 𝕜) q μ) {s t : Finset ι}
    (h : s ⊆ t) : ‖coordinateTruncation t F - F‖ ≤ ‖coordinateTruncation s F - F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_coordinateTruncation t F, coeFn_coordinateTruncation s F,
    Lp.coeFn_sub (coordinateTruncation t F) F, Lp.coeFn_sub (coordinateTruncation s F) F]
    with x ht hs h₁ h₂
  simp only [h₁, h₂, Pi.sub_apply, ht, hs]
  exact lp.norm_diagonalTruncation_one_sub_le (F x) fun i hi hn ↦ (hn (h hi)).elim

/-- The net of all finite spatial truncations converges strongly for finite exponents,
including when the coordinate type is uncountable. -/
theorem tendsto_coordinateTruncation_apply (hp : p ≠ ∞) (hq : q ≠ ∞)
    (F : Lp ℓ^p(ι, 𝕜) q μ) : Tendsto (fun s ↦ coordinateTruncation s F) atTop (𝓝 F) := by
  classical
  obtain ⟨A, hA, hsupport⟩ := (Lp.aestronglyMeasurable F).exists_countable_lp_support hp
  have : Countable A := hA.to_subtype
  let s (n : Finset A) : Finset ι := n.map (Function.Embedding.subtype _)
  let P (n : Finset A) := lp.diagonalTruncation (p := p) (1 : ℓ^∞(ι, 𝕜)) (s n)
  have hM : ∀ n, MemLp (fun t ↦ P n (F t)) q μ := fun n ↦ (P n).comp_memLp' (Lp.memLp F)
  have hbound : ∀ n, ‖P n‖ ≤ 1 := fun n ↦
    lp.norm_diagonalTruncation_le _ _ zero_le_one (by simp)
  have hpoint : ∀ᵐ t ∂μ, Tendsto (fun n ↦ P n (F t)) atTop (𝓝 (F t)) := by
    filter_upwards [hsupport] with t ht
    have he : Tendsto (fun v : Finset ι ↦ lp.diagonalTruncation (1 : ℓ^∞(ι, 𝕜)) v (F t))
        atTop (𝓝 (F t)) := by
      simpa using lp.tendsto_diagonalTruncation_apply hp (1 : ℓ^∞(ι, 𝕜)) (F t)
    apply TauCeti.tendsto_atTop_of_dist_le (fun n ↦ P n (F t)) _ _
      (fun u ↦ u.subtype (· ∈ A)) he
    intro u v hv
    have hnorm := lp.norm_diagonalTruncation_one_sub_le (F t) (s := u) (t := s v)
      (fun i hi hnot ↦ ht i fun hiA ↦ hnot
        (Finset.mem_map.mpr ⟨⟨i, hiA⟩, hv (Finset.mem_subtype.mpr hi), rfl⟩))
    simpa only [_root_.dist_eq_norm] using hnorm
  have hlim := TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hq (l := atTop) hM (v := F) (u := F)
    Filter.EventuallyEq.rfl (fun n ↦ Eventually.of_forall fun t ↦ by
      simpa only [one_mul] using (P n).le_of_opNorm_le (hbound n) (F t))
    hpoint
  have hconv : Tendsto (fun n ↦ coordinateTruncation (s n) F) atTop (𝓝 F) := by
    refine hlim.congr fun n ↦ ?_
    apply Lp.ext
    filter_upwards [(hM n).coeFn_toLp, coeFn_coordinateTruncation (s n) F] with t ht hu
    exact ht.trans hu.symm
  exact TauCeti.tendsto_atTop_of_dist_le _ _ F s hconv fun _ _ hv ↦ by
    simpa only [_root_.dist_eq_norm] using norm_coordinateTruncation_sub_le F hv

/-- Strong convergence along any family exhausting the finite coordinate sets. -/
theorem tendsto_coordinateTruncation_apply_of_tendsto (hp : p ≠ ∞) (hq : q ≠ ∞)
    {J : Type*} {l : Filter J} (s : J → Finset ι) (hs : Tendsto s l atTop)
    (F : Lp ℓ^p(ι, 𝕜) q μ) : Tendsto (fun n ↦ coordinateTruncation (s n) F) l (𝓝 F) :=
  (tendsto_coordinateTruncation_apply hp hq F).comp hs

end MeasureTheory.Lp
