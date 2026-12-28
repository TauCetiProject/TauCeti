/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Probability.Process.MartingaleApproximation
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.Data.Fintype.Lattice
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Tight
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Aldous
import TauCeti.Probability.Process.SkorokhodSpace.Map.Law
import TauCeti.Probability.Process.SkorokhodSpace.Map.Pi

/-!
# Tightness through martingale approximations

Let `X i` be random càdlàg paths in a topological space `E`, on probability spaces which may depend
on `i` and adapted to filtrations `F i`, and let `D` be the set of bounded continuous functions
`g : E → ℝ` for which the real processes `g (X i)` are martingale approximable along the cofinite
filter (`TauCeti.IsMartingaleApproximable`). The set `D` is closed for uniform convergence
(`TauCeti.IsMartingaleApproximable.isClosed_setOf_comp`). If `f : E → ℝ` is bounded and continuous,
and `f` and `f ^ 2` are uniform limits of functions of `D`, then the laws of the real paths
`f (X i)` are tight for the J1 topology. If this holds for each of countably many functions `f j`,
then the laws of the paths `t ↦ (f j (X i t))_j` in the product `κ → ℝ` are tight. This is stronger
than tightness of the laws of each `f j (X i)`, since the time changes for the J1 topology are
common to all coordinates.

In particular this holds for all sequences in an algebra of bounded continuous functions contained
in the uniform closure of `D`, which is the theorem of Ethier and Kurtz. The conclusion concerns the
processes `f j (X i)`, not the paths `X i` themselves, which may fail to be tight.

For a sequence, the cofinite filter is `atTop`, and the approximation and the bound on the drifts
are conditions on upper limits (`TauCeti.isMartingaleApproximable_iff_limsup`). They follow from the
conditions with suprema over the family, which are martingale approximability along `⊤`
(`TauCeti.IsMartingaleApproximable.mono`). For a finite family the cofinite filter is `⊥`, and the
hypotheses always hold.

## Main statements

* `TauCeti.Cadlag.isTightMeasureSet_map_pi_of_isMartingaleApproximable`: finitely many functions,
  with the supremum distance on `κ → ℝ`.
* `TauCeti.Cadlag.isTightMeasureSet_map_piCountable_of_isMartingaleApproximable`: countably many
  functions, with a distance inducing the product topology on `κ → ℝ`.
* `TauCeti.Cadlag.isTightMeasureSet_map_of_isMartingaleApproximable`: a single function.
* `TauCeti.Cadlag.isTightMeasureSet_map_zeroAtInfty_of_isMartingaleApproximable`: every function
  vanishing at infinity, if the approximable ones are dense in `C₀(E, ℝ)`.

## Proof

For finitely many functions, the proof verifies Aldous's criterion, whose condition on the
increments holds for each coordinate by
`TauCeti.IsMartingaleApproximable.exists_eventually_measure_le_dist_le`, hence for all of them
together. Neither the filtrations nor the approximating processes need any regularity in time.
Countably many functions reduce to finitely many by
`Topology.IsInducing.isTightMeasureSet_cadlag_iff_forall_finset_map`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.4 and Remark 9.5(b), and Problem 23 for countable products.
* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal ZeroAtInfty

namespace TauCeti.Cadlag

variable {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E}

/-- **Joint tightness through martingale approximations**, for finitely many functions (Ethier and
Kurtz, Chapter 3, Theorem 9.4, with Remark 9.5(b)). Let `X i` be random càdlàg paths in `E`, on
probability spaces which may depend on `i` and adapted to filtrations `F i`, and let `f j` be
finitely many bounded continuous functions. If each `f j` and its square are uniform limits of
bounded continuous functions `g` for which the family of processes `g (X i)` is martingale
approximable along the cofinite filter, then the laws of the paths `t ↦ (f j (X i t))_j` form a
tight set for the J1 topology. -/
theorem isTightMeasureSet_map_pi_of_isMartingaleApproximable {κ : Type*} [Fintype κ]
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) {f : κ → E →ᵇ ℝ}
    (hf : ∀ j, f j ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite})
    (hf2 : ∀ j, f j ^ 2 ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map (fun e j ↦ f j e) (X i ω)) := by
  have hfc : Continuous fun e j ↦ f j e := continuous_pi fun j ↦ (f j).continuous
  have hXf (i : ι) (j : κ) : Adapted (F i) fun t ω ↦ f j (X i ω t) := fun t ↦
    (f j).continuous.measurable.comp (hX i t)
  rw [(IsMartingaleApproximable.isClosed_setOf_comp (l := cofinite)
    fun i t ω ↦ X i ω t).closure_eq] at hf hf2
  simp only [mem_ofPred_eq, FunLike.coe_pow, Pi.pow_apply] at hf hf2
  have hinc (j : κ) := (hf j).exists_eventually_measure_le_dist_le (hf2 j)
    (fun i ↦ (hXf i j).stronglyAdapted)
    (fun i ω ↦ (X i ω).isCadlag.isRightContinuous.continuous_comp (f j).continuous)
    (K := ‖f j‖₊) fun i t ω ↦ (f j).norm_coe_le_norm _
  refine isTightMeasureSet_of_forall_exists_eventually_measure_le_dist_le (F := F)
    (X := fun i ω ↦ map (fun e j ↦ f j e) (X i ω))
    (fun i t ↦ by
      simpa only [map_apply _ hfc, Function.comp_def] using hfc.measurable.comp (hX i t))
    dense_univ (fun t _ ↦ ?_) fun N ε hε η hη ↦ ?_
  · -- The values at time `t` are bounded by `‖f‖`.
    simp only [map_apply _ hfc]
    refine IsBoundedInProbabilityAlong.isTightMeasureSet_range_map <|
      isBoundedInProbabilityAlong_of_norm_le (C := ‖f‖) <| .of_forall fun i ↦ .of_forall fun ω ↦ ?_
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun j ↦
      ((f j).norm_coe_le_norm _).trans (norm_le_pi_norm f j)
  · -- An increment of size at least `ε` has a coordinate of size at least `ε`.
    obtain ⟨η', hη', hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' κ
    choose δ hδ hle using fun j ↦ hinc j N hε (hη' j)
    obtain ⟨δ', hδ', hδle⟩ := Finite.exists_pos_forall_le_of_pos δ
    refine ⟨δ', hδ', (eventually_all.2 hle).mono fun i hi τ hτ hτN u hu ↦ ?_⟩
    calc μ i {ω | ε ≤ dist (map (fun e j ↦ f j e) (X i ω) (τ ω + u))
          (map (fun e j ↦ f j e) (X i ω) (τ ω))}
        ≤ μ i (⋃ j, {ω | ε ≤ dist (f j (X i ω (τ ω + u))) (f j (X i ω (τ ω)))}) := by
          refine measure_mono fun ω hω ↦ ?_
          simpa [map_apply _ hfc, dist_pi_lt_iff hε] using not_lt.2 hω.out
      _ ≤ ∑' j, η' j := (measure_iUnion_le _).trans <|
          tsum_le_tsum fun j ↦ hi j τ hτ hτN u (hu.trans (hδle j (hδ j)))
      _ ≤ η := hsum.le

/-- **Joint tightness through martingale approximations**, for countably many functions (Ethier and
Kurtz, Chapter 3, Theorem 9.4). In the setting of
`TauCeti.Cadlag.isTightMeasureSet_map_pi_of_isMartingaleApproximable`, the functions `f j` may be
indexed by a countable type `κ` with a chosen encoding. The laws of the paths `t ↦ (f j (X i t))_j`
then form a tight set for the J1 topology of the product distance `PiCountable.edist` on `κ → ℝ`.
This distance depends on the encoding, but it always induces the product topology. -/
theorem isTightMeasureSet_map_piCountable_of_isMartingaleApproximable {κ : Type*} [Encodable κ]
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) {f : κ → E →ᵇ ℝ}
    (hf : ∀ j, f j ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite})
    (hf2 : ∀ j, f j ^ 2 ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
    letI : PseudoEMetricSpace (κ → ℝ) := PiCountable.pseudoEMetricSpace
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map (fun e j ↦ f j e) (X i ω)) := by
  let : PseudoEMetricSpace (κ → ℝ) := PiCountable.pseudoEMetricSpace
  have hfc : Continuous fun e j ↦ f j e := continuous_pi fun j ↦ (f j).continuous
  refine (IsInducing.id.isTightMeasureSet_cadlag_iff_forall_finset_map
    (f := fun j (v : κ → ℝ) ↦ v j) (range_id (α := κ → ℝ) ▸ isClosed_univ)).2 fun J ↦ ?_
  have hJ : Continuous fun (v : κ → ℝ) (j : J) ↦ v j := by fun_prop
  simpa only [← range_comp, Function.comp_def,
    hJ.map_cadlagMap_map_comp hfc fun _ ↦ (hX _).measurable] using
    isTightMeasureSet_map_pi_of_isMartingaleApproximable hX (f := fun j : J ↦ f j)
      (fun j ↦ hf j) fun j ↦ hf2 j

/-- **Tightness through martingale approximations** (the real-valued case of Ethier and Kurtz,
Chapter 3, Theorem 9.4, with Remark 9.5(b)). Let `X i` be random càdlàg paths in `E`, on probability
spaces which may depend on `i` and adapted to filtrations `F i`. If a bounded continuous function
`f` and its square are both uniform limits of bounded continuous functions `g` for which the family
of processes `g (X i)` is martingale approximable along the cofinite filter, then the laws of the
paths `f (X i)` form a tight set for the J1 topology. -/
theorem isTightMeasureSet_map_of_isMartingaleApproximable
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t) {f : E →ᵇ ℝ}
    (hf : f ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite})
    (hf2 : f ^ 2 ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map f (X i ω)) := by
  have hfc : Continuous fun e (_ : Unit) ↦ f e := continuous_pi fun _ ↦ f.continuous
  have h0 : Continuous fun v : Unit → ℝ ↦ v () := continuous_apply ()
  simpa only [← range_comp, Function.comp_def,
    h0.map_cadlagMap_map_comp hfc fun _ ↦ (hX _).measurable] using
    (isTightMeasureSet_map_pi_of_isMartingaleApproximable hX (fun _ : Unit ↦ hf)
      fun _ ↦ hf2).map_of_r1Space h0.cadlagMap

/-- **Tightness through martingale approximations, for functions vanishing at infinity.** Let `X i`
be random càdlàg paths in `E`, on probability spaces which may depend on `i` and adapted to
filtrations `F i`. If the functions `g` vanishing at infinity for which the family of processes
`g (X i)` is martingale approximable along the cofinite filter are dense in `C₀(E, ℝ)`, then for
every `f` vanishing at infinity the laws of the paths `f (X i)` form a tight set for the J1
topology. -/
theorem isTightMeasureSet_map_zeroAtInfty_of_isMartingaleApproximable
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    (hD : Dense {g : C₀(E, ℝ) |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) (f : C₀(E, ℝ)) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map f (X i ω)) := by
  have h (g : C₀(E, ℝ)) : g.toBCF ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite} :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.closure_preimage_subset _ (hD g)
  refine isTightMeasureSet_map_of_isMartingaleApproximable (f := f.toBCF) hX (h f) ?_
  convert h (f * f) using 1
  ext
  simp [sq]

end TauCeti.Cadlag
