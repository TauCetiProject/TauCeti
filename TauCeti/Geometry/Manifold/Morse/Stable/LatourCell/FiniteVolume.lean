/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Corners
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Breaks

/-!
# Forms are integrable over the unstable manifolds

Let `X` be an adapted pseudo-gradient of a Morse function `f` on a compact manifold `M`, and `x` a
critical point of index `k`. The unstable manifold `W^u(x)` is the image of an embedding `u` of a
`k`-dimensional vector space `V`. It is in general not closed in `M`, so it is not clear that a
`k`-form on `M` has an integral over it.

Under the Morse–Smale condition it does. This file shows that the pullback `u^* φ` of every
continuous `k`-form `φ` on `M` is integrable over `V`, for every such embedding `u`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.integrable_mpullback_of_range_eq_unstableSet`); in
particular `W^u(x)` has finite volume for every Riemannian metric on `M`. The proof uses the
compactification of `W^u(x)` by the broken half-trajectories starting at `x`, the Latour cell
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`):

* the cell is compact, and has a corner chart at each of its points, in which the unbroken
  half-trajectories are the points with no vanishing corner coordinate
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isCornerChartAt_morseLatourCell`);
* the map sending a half-trajectory to its end is injective on the unbroken ones, with image
  `W^u(x)`, and in the corner charts it extends to a map which is `C¹` near the corner;
* hence every point of the cell has a neighbourhood over which `u^* φ` is integrable
  (`TauCeti.IsCornerChartAt.exists_mem_nhds_integrableOn_mpullback`), and finitely many of these
  cover the cell.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.integrable_mpullback_of_range_eq_unstableSet`: the
  pullback of a continuous `k`-form along an embedding with image `W^u(x)` is integrable.

## References

* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

open Function Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {k : ℕ} {φ : RoughForm 𝓘(ℝ, E) M ℝ k}

namespace IsAdaptedPseudoGradient

/-- **Forms are integrable near each point of a Latour cell.** Every point `w` of the Latour cell of
a critical point `x` of index `k` has a neighbourhood `A` such that the pullback of a continuous
`k`-form along an embedding with image `W^u(x)` is integrable over the parameters of the ends of the
unbroken half-trajectories of `A`. -/
private theorem IsMorseSmale.exists_mem_nhds_integrableOn_morseLatourCell (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {ι : Type*} [Countable ι] {c : ι → ℝ}
    (hc : ∀ i (y : criticalPoints 𝓘(ℝ, E) f), c i ≠ f y) {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = k) {u : V → M}
    (hu : IsSmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, E) 1 u) (hrange : range u = hX.flow.unstableSet x)
    (hφ : IsSmoothForm 𝓘(ℝ, E) 0 φ) (b : Module.Basis (Fin k) ℝ V) (w : hX.morseLatourCell c x) :
    ∃ A ∈ 𝓝 w, IntegrableOn (fun c ↦ mpullback 𝓘(ℝ, V) 𝓘(ℝ, E) u φ c b)
      (u ⁻¹' ((fun w : hX.morseLatourCell c x ↦ w.val.1) ''
        ((hX.morseLatourCellBoundary c x)ᶜ ∩ A))) b.addHaar := by
  have := hf.finite_criticalPoints.to_subtype
  -- The unbroken half-trajectories are determined by their ends, the points of `W^u(x)`.
  have hinj : InjOn (fun w : hX.morseLatourCell c x ↦ w.val.1)
      (hX.morseLatourCellBoundary c x)ᶜ := fun w hw w' _ hww' ↦
    morseLatourCell_eq_of_forall_exists_snd_apply_eq hc hww' fun _ q ⟨ab, hab⟩ ↦ absurd (hab ▸
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense q) ab) hw
  have hNu : MapsTo (fun w : hX.morseLatourCell c x ↦ w.val.1)
      (hX.morseLatourCellBoundary c x)ᶜ (range u) := fun w hw ↦
    hrange ▸ hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw
  cases nonempty_fintype {q : criticalPoints 𝓘(ℝ, E) f //
    w ∈ range (hX.morseLatourCellComp hc x q)}
  obtain ⟨m, O, δ, χ, G, hm, hC, hsub, hχ, -⟩ :=
    h.exists_isCornerChartAt_morseLatourCell hf hc hdense w
  -- A half-trajectory near `w` is unbroken exactly when no gluing parameter vanishes.
  have hN (w' : O) : w'.val ∈ (hX.morseLatourCellBoundary c x)ᶜ ↔ ∀ q, (χ w').val.1 q ≠ 0 := by
    rw [mem_compl_iff, hX.morseLatourCellBoundary_eq_iUnion_range hc x hdense, mem_iUnion]
    exact ⟨fun hw' q hq ↦ hw' ⟨q, (hχ w' q).2 hq⟩,
      fun hw' ⟨q, hq⟩ ↦ hw' ⟨q, hsub w' w'.property q hq⟩ ((hχ w' _).1 hq)⟩
  exact hC.exists_mem_nhds_integrableOn_mpullback hφ hu b
    (by rw [finrank_euclideanSpace_fin, add_comm, hm, hx]) hinj hN hNu

/-- **Forms are integrable over the unstable manifolds.** For a Morse–Smale adapted pseudo-gradient
of a Morse function on a compact manifold, let `u` be a `C¹` embedding of a vector space with image
the unstable manifold of a critical point `x` of index `k`. Then the pullback along `u` of every
continuous `k`-form on `M` is integrable: its coefficient on a basis `b` is integrable for the Haar
measure of `b`. -/
theorem IsMorseSmale.integrable_mpullback_of_range_eq_unstableSet (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {x : criticalPoints 𝓘(ℝ, E) f}
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = k) {u : V → M}
    (hu : IsSmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, E) 1 u) (hrange : range u = hX.flow.unstableSet x)
    (hφ : IsSmoothForm 𝓘(ℝ, E) 0 φ) (b : Module.Basis (Fin k) ℝ V) :
    Integrable (fun c ↦ mpullback 𝓘(ℝ, V) 𝓘(ℝ, E) u φ c b) b.addHaar := by
  -- Record broken half-trajectories on a countable dense set of regular levels.
  obtain ⟨S, hSc, hSd, hS⟩ := hf.exists_countable_dense_forall_apply_notMem
  have := hSc.to_subtype
  let c : S → ℝ := Subtype.val
  have hc (i : S) (y : criticalPoints 𝓘(ℝ, E) f) : c i ≠ f y := fun hi ↦
    hS y y.property (hi ▸ i.property)
  have hdense (y : criticalPoints 𝓘(ℝ, E) f) : Ioo (f y) (f x) ⊆ closure (range c) := by
    rw [Subtype.range_coe, hSd.closure_eq]
    exact subset_univ _
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  -- By compactness, it suffices to integrate over the ends near each half-trajectory.
  have key : IntegrableOn (fun c ↦ mpullback 𝓘(ℝ, V) 𝓘(ℝ, E) u φ c b)
      (u ⁻¹' ((fun w : hX.morseLatourCell c x ↦ w.val.1) ''
        ((hX.morseLatourCellBoundary c x)ᶜ ∩ univ))) b.addHaar := by
    refine isCompact_univ.induction_on (p := fun A ↦ IntegrableOn
      (fun c ↦ mpullback 𝓘(ℝ, V) 𝓘(ℝ, E) u φ c b) (u ⁻¹' ((fun w : hX.morseLatourCell c x ↦
        w.val.1) '' ((hX.morseLatourCellBoundary c x)ᶜ ∩ A))) b.addHaar) (by simp)
      (fun A B hAB hB ↦ hB.mono_set (preimage_mono (image_mono (inter_subset_inter_right _ hAB))))
      (fun A B hA hB ↦ by
        rw [inter_union_distrib_left, image_union, preimage_union]; exact hA.union hB)
      fun w _ ↦ ?_
    rw [nhdsWithin_univ]
    exact h.exists_mem_nhds_integrableOn_morseLatourCell hf hc hdense hx hu hrange hφ b w
  -- Every point of `W^u(x)` is the end of an unbroken half-trajectory.
  refine integrableOn_univ.1 (key.mono_set fun a _ ↦ ?_)
  have ha : u a ∈ hX.flow.unstableSet x := hrange ▸ mem_range_self a
  exact ⟨hX.morseLatourCellOfMemUnstableSet c ha,
    ⟨hX.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary c ha, mem_univ _⟩,
    congrArg Prod.fst (hX.coe_morseLatourCellOfMemUnstableSet c ha)⟩

end IsAdaptedPseudoGradient

end TauCeti
