/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Probability.Process.SkorokhodSpace.MartingaleApproximation
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Map.OnePoint
import TauCeti.Probability.Process.SkorokhodSpace.Map.Tight
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.ContinuousMap.CompactConvergence.StoneWeierstrass

/-!
# Tightness and convergence of paths through martingale approximations

Let `X i` be random càdlàg paths in `E`, on probability spaces which may depend on `i` and adapted
to filtrations `F i`. The file `TauCeti.Probability.Process.SkorokhodSpace.MartingaleApproximation`
gives tightness of the laws of the real paths `f (X i)`, for functions `f` such that `f` and `f ^ 2`
are uniform limits of functions `g` for which the processes `g (X i)` are martingale approximable
along the cofinite filter. This file deduces statements on the paths `X i` themselves, in two
settings.

* Under compact containment: on every bounded time interval, up to small probability, the paths stay
  in a compact set, the same for all `i`. The laws of the `X i` are then tight if the functions `f`
  as above approximate every bounded continuous function uniformly on compact sets. By the
  Stone–Weierstrass theorem, it suffices that they contain an algebra separating the points of `E`.
* In a locally compact second countable space `E`, without compact containment: it suffices that the
  functions `f` vanishing at infinity for which the processes `f (X i)` are martingale approximable
  are dense in `C₀(E, ℝ)`. No condition on the squares `f ^ 2` is needed, since these functions form
  a closed set, which is then all of `C₀(E, ℝ)`. The laws of the `X i` are tight as laws of paths in
  the one-point compactification of `E`, since paths may escape to infinity. If moreover the
  finite-dimensional laws converge to those of a random path in `E`, the paths converge in law in
  `E`.

For Markov processes `X i` with a common generator `A`, the bounded functions `f` in its domain with
`A f` bounded are martingale approximable, by Dynkin's formula. If the generators depend on `i`,
bounds on the drifts which are uniform in `i` are needed.

If the index set is finite, then the cofinite filter is trivial and the conditions of martingale
approximability always hold.

## Main statements

* `TauCeti.Cadlag.isTightMeasureSet_of_isMartingaleApproximable`: tightness under compact
  containment, for a set of functions.
* `TauCeti.Cadlag.isTightMeasureSet_of_isMartingaleApproximable_of_separatesPoints`: the same for an
  algebra of functions separating points.
* `TauCeti.Cadlag.isTightMeasureSet_map_onePoint_of_isMartingaleApproximable`: tightness in the
  one-point compactification.
* `TauCeti.Cadlag.tendstoInDistribution_of_isMartingaleApproximable`: convergence in law in a
  locally compact space.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 9.1, Corollary 9.3 and Theorem 9.4, pp. 142–145, which are combined here.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal ZeroAtInfty

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {F : ∀ i, Filtration ℝ≥0 (m i)}
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → Cadlag E}

/-! ### Compact containment -/

/-- **Tightness of paths through martingale approximations** (Ethier and Kurtz, Chapter 3, Theorems
9.1 and 9.4). Let `X i` be random càdlàg paths in `E`, on probability spaces which may depend on `i`
and adapted to filtrations `F i`. Suppose that

* for every `T` and `η > 0` there is a compact set `K` such that each `X i` leaves `K` during
  `[0, T]` with probability at most `η`; and
* the set `H` of bounded continuous functions approximates every bounded continuous function
  uniformly on compact sets, and each `f ∈ H` and its square are uniform limits of bounded
  continuous functions `g` for which the family of processes `g (X i)` is martingale approximable
  along the cofinite filter.

Then the laws of the `X i` form a tight set for the J1 topology. The space `E` need be neither
complete nor separable. -/
theorem isTightMeasureSet_of_isMartingaleApproximable
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    (hK : ∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
      ∀ i, μ i {ω | ∃ t ≤ T, X i ω t ∉ K} ≤ η)
    {H : Set (E →ᵇ ℝ)} (hH : ∀ f : E →ᵇ ℝ, ⇑f ∈ closureOnCompacts ((⇑) '' H))
    (hf : ∀ f ∈ H, f ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite})
    (hf2 : ∀ f ∈ H, f ^ 2 ∈ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  -- The space `E` is not assumed separable, so it is not immediate that `X i` is almost everywhere
  -- measurable. The other indices do not matter for tightness.
  refine isTightMeasureSet_range_map_of_aemeasurable <|
    (isTightMeasureSet_iff_map (forall_mem_image.2 fun f _ ↦ f.continuous) hH).2
      ⟨fun T η hη ↦ ?_, forall_mem_image.2 fun f hfH ↦ ?_⟩
  · obtain ⟨K, hKc, hKμ⟩ := hK T η hη
    refine ⟨closure K, hKc.closure, forall_mem_image.2 fun i hXi ↦ ?_⟩
    have hm : MeasurableSet {x : Cadlag E | ∃ t ≤ T, x t ∉ closure K} := by
      simpa [compl_ofPred] using
        (isClosed_closure (s := K)).measurableSet_cadlag_setOf_forall_mem_apply_mem (Iic T)
          |>.compl
    rw [Measure.map_apply_of_aemeasurable hXi hm]
    refine (measure_mono ?_).trans (hKμ i)
    rintro ω ⟨t, ht, hω⟩
    exact ⟨t, ht, fun h ↦ hω (subset_closure h)⟩
  · refine (isTightMeasureSet_map_of_isMartingaleApproximable hX (hf f hfH) (hf2 f hfH)).subset
      (forall_mem_image.2 <| forall_mem_image.2 fun i hXi ↦ ⟨i, ?_⟩)
    exact (AEMeasurable.map_map_of_aemeasurable
      f.continuous.cadlagMap.measurable.aemeasurable hXi).symm

/-- **Tightness of paths through martingale approximations, for an algebra of functions** (Ethier
and Kurtz, Chapter 3, Theorems 9.1 and 9.4). Let `X i` be random càdlàg paths in `E`, on probability
spaces which may depend on `i` and adapted to filtrations `F i`, which satisfy the compact
containment condition: for every `T` and `η > 0` there is a compact set `K` such that each `X i`
leaves `K` during `[0, T]` with probability at most `η`. Let `A` be an algebra of bounded continuous
functions which contains the constants and separates the points of `E`. If each `f ∈ A` is a uniform
limit of bounded continuous functions `g` for which the family of processes `g (X i)` is martingale
approximable along the cofinite filter, then the laws of the `X i` form a tight set for the J1
topology. -/
theorem isTightMeasureSet_of_isMartingaleApproximable_of_separatesPoints
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    (hK : ∀ T : ℝ≥0, ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧
      ∀ i, μ i {ω | ∃ t ≤ T, X i ω t ∉ K} ≤ η)
    {A : Subalgebra ℝ (E →ᵇ ℝ)}
    (hA : (A.map (BoundedContinuousFunction.toContinuousMapₐ ℝ)).SeparatesPoints)
    (hAX : (A : Set (E →ᵇ ℝ)) ⊆ closure {g : E →ᵇ ℝ |
      IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite}) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  refine isTightMeasureSet_of_isMartingaleApproximable hX hK (H := A) (fun f ↦ ?_)
    (fun f hf ↦ hAX hf) fun f hf ↦ hAX (pow_mem hf 2)
  simpa [image_image] using hA.denseOnCompacts.mem_closureOnCompacts f.continuous

/-! ### Functions vanishing at infinity -/

/-- If the functions `f` vanishing at infinity for which the family of processes `f (X i)` is
martingale approximable are dense in `C₀(E, ℝ)`, then the laws of the paths `f (X i)` are tight for
every `f` vanishing at infinity. -/
private theorem isTightMeasureSet_map_zeroAtInfty (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    (hD : Dense {f : C₀(E, ℝ) |
      IsMartingaleApproximable F μ (fun i t ω ↦ f (X i ω t)) cofinite}) (f : C₀(E, ℝ)) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map f (X i ω)) := by
  have hclosed : IsClosed {f : C₀(E, ℝ) |
      IsMartingaleApproximable F μ (fun i t ω ↦ f (X i ω t)) cofinite} :=
    (IsMartingaleApproximable.isClosed_setOf_comp fun i t ω ↦ X i ω t).preimage
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have h (g : C₀(E, ℝ)) : IsMartingaleApproximable F μ (fun i t ω ↦ g (X i ω t)) cofinite :=
    hclosed.closure_subset (hD g)
  refine isTightMeasureSet_map_of_isMartingaleApproximable (f := f.toBCF) hX
    (subset_closure (h f)) (subset_closure ?_)
  simpa [sq] using h (f * f)

/-- **Tightness in the one-point compactification through martingale approximations** (Ethier and
Kurtz, Chapter 3, Corollary 9.3 and Theorem 9.4). Let `X i` be random càdlàg paths in `E`, on
probability spaces which may depend on `i` and adapted to filtrations `F i`. Suppose that the
functions `f` vanishing at infinity for which the family of processes `f (X i)` is martingale
approximable along the cofinite filter are dense in `C₀(E, ℝ)`. Let `G` be the one-point
compactification of `E` with an extended distance inducing its topology, given by a homeomorphism
`e : OnePoint E ≃ₜ G`. Then the laws of the `X i`, as laws of paths in `G`, form a tight set for the
J1 topology.

Such a `G` exists exactly when `E` is weakly locally compact and second countable. -/
theorem isTightMeasureSet_map_onePoint_of_isMartingaleApproximable
    {G : Type*} [PseudoEMetricSpace G] (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    (e : OnePoint E ≃ₜ G)
    (hD : Dense {f : C₀(E, ℝ) |
      IsMartingaleApproximable F μ (fun i t ω ↦ f (X i ω t)) cofinite}) :
    IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ map (fun x : E ↦ e x) (X i ω)) := by
  have : CompactSpace G := e.compactSpace
  have : SecondCountableTopology G := EMetric.secondCountable_of_sigmaCompact G
  have he : IsInducing fun x : E ↦ e x :=
    e.isInducing.comp OnePoint.isOpenEmbedding_coe.isInducing
  have : SecondCountableTopology E := he.secondCountableTopology
  have hXm (i : ι) : Measurable (X i) :=
    -- The Borel σ-algebra of `E` may be smaller than the given one.
    (@measurable_iff_eval E _ _ (borel E) (@BorelSpace.mk E _ (borel E) rfl) _ _ _).2 fun _ ↦
      (hX i).measurable.mono le_rfl OpensMeasurableSpace.borel_le
  have h := (dense_univ.cadlag_isTightMeasureSet_map_onePoint_iff e
    (S := range fun i ↦ (μ i).map (X i))).2 fun f _ ↦ by
      simpa only [← range_comp, comp_def,
        Measure.map_map (map_continuous f).cadlagMap.measurable (hXm _)] using
        isTightMeasureSet_map_zeroAtInfty hX hD f
  simpa only [← range_comp, comp_def,
    Measure.map_map he.continuous.cadlagMap.measurable (hXm _)] using h

/-- **Convergence in law through martingale approximations** (Ethier and Kurtz, Chapter 3, Corollary
9.3 and Theorem 9.4). Let `E` be weakly locally compact and second countable. Let `X i` be random
càdlàg paths in `E`, on probability spaces which may depend on `i` and adapted to filtrations `F i`,
and let `Z` be a random càdlàg path in `E`. Suppose that

* the functions `f` vanishing at infinity for which the family of processes `f (X i)` is martingale
  approximable along the cofinite filter are dense in `C₀(E, ℝ)`; and
* the finite-dimensional laws of the `X i` at the times of a dense set `S` converge to those of `Z`.

Then `X i → Z` in distribution for the J1 topology. No compact containment condition is assumed;
the limit is assumed to have its paths in `E`. -/
theorem tendstoInDistribution_of_isMartingaleApproximable [BorelSpace E]
    [WeaklyLocallyCompactSpace E] [SecondCountableTopology E] {L : Filter ι} {Ω' : Type*}
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → Cadlag E}
    (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    (hD : Dense {f : C₀(E, ℝ) |
      IsMartingaleApproximable F μ (fun i t ω ↦ f (X i ω t)) cofinite})
    {S : Set ℝ≥0} (hS : Dense S)
    (hfdd : ∀ J : Finset ℝ≥0, ↑J ⊆ S →
      TendstoInDistribution (fun i ω (t : J) ↦ X i ω t) L (fun ω (t : J) ↦ Z ω t) μ μ') :
    TendstoInDistribution X L Z μ μ' :=
  dense_univ.cadlag_tendstoInDistribution_of_isTight_map
    (fun f _ ↦ isTightMeasureSet_map_zeroAtInfty hX hD f) hS hfdd

end TauCeti.Cadlag
