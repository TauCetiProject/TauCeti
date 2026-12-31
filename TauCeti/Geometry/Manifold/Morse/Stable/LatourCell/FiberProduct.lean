/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.CornerChart
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner
import TauCeti.Geometry.Manifold.Corners.FiberProduct
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Breaks
import TauCeti.LinearAlgebra.Dimension.LinearMap
import TauCeti.Topology.Order.Interval.Basic

/-!
# Fibre products with a Latour cell

Let `X` be a Morse–Smale pseudo-gradient of a Morse function `f` on a compact boundaryless manifold
`M`, and let `Ū(x)` be the Latour cell of a critical point `x`, the space of broken
half-trajectories leaving `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), with the map to
`M` that sends a half-trajectory to its end. Let `L` be a space with a map `g : L → M`. The fibre
product `L ×_M Ū(x)` is the space of pairs of a point of `L` and a half-trajectory of `X` which ends
at its image. The spaces of configurations in the comparison of two Morse functions are of this
form: in the continuation spaces along a map `φ`, `L` is a Latour cell of the other function, mapped
by `φ` applied to the end, and in the parametrized spaces along a homotopy it is the product of
`[0, 1]` with such a cell.

This file charts the fibre product at the corners. Suppose that `g` is of class `C¹` in a corner
chart of `L` (`TauCeti.IsCornerChartAt`), and that along the stratum of its centre it is transverse
to the unstable manifold of `X` containing the end of the half-trajectory. Then the fibre product is
a corner ball near this point, whose depth coordinates are those of the chart of `L` and one for
each break of the half-trajectory
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct`). In the
corner charts of the Latour cell the derivative of the end along the stratum reaches the tangent
space of that unstable manifold (`IsMorseSmale.exists_isCornerChartAt_morseLatourCell`), so this is
a transverse fibre product of corner charts
(`TauCeti.IsCornerChartAt.exists_homeomorph_cornerBall_fiberProduct`).

The half-trajectories of `X` arriving at a critical point `r` are those of `-X` leaving it, so the
other half of a configuration lies in a Latour cell of `-X`. For it the statement is translated back
to `X`: the transversality is to the stable manifolds of `X`, and the dimension is given by the
index of `r` for `f`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct_neg`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct`: corner
  charts of the fibre product of a map with a Latour cell.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct_neg`: the
  same for a Latour cell of the reversed pseudo-gradient `-X`, in terms of `f` and `X`.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories as fibre products).
-/

public section

open Function Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*}
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {c : ι → ℝ} {x : criticalPoints 𝓘(ℝ, E) f}
  {L κ F : Type*} [TopologicalSpace L] [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {O : Set L} {δ : ℝ} {χ : O ≃ₜ cornerBall κ F δ} {g : L → M}
  {G : (κ → ℝ) × F → M}

/-- **Fibre products with a Latour cell are manifolds with corners.** Let `X` satisfy the
Morse–Smale condition, and record broken half-trajectories on countably many levels that avoid the
critical values and are dense between `f x` and every lower critical value. Let `w` be a point of
the fibre product `S = L ×_M Ū(x)` of a map `g : L → M` with the end map of the Latour cell of `x`,
and let `χ` be a corner chart of `L` at the first component of `w`, modelled on
`[0, δ)^κ × B(0, δ)` in `(κ → ℝ) × F`, in which `g` is of class `C¹` and transverse, along the
stratum, to the unstable manifold containing its value.

Then `S` is homeomorphic near `w` to a corner ball in `(κ ⊕ β → ℝ) × ℝ^m`, where `β` is the set of
breaks of the half-trajectory of `w` and `m + |β| + dim M = dim F + ind x`. The depth coordinates in
`κ` are those of the chart `χ`. The half-trajectory of a point near `w` breaks only at breaks of
that of `w`, and it breaks at one of them exactly when its coordinate there vanishes. -/
theorem IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) [Countable ι]
    {S : Set (L × hX.morseLatourCell c x)} (hS : ∀ p, p ∈ S ↔ g p.1 = p.2.val.1) {w : S}
    (hχ : IsCornerChartAt 𝓘(ℝ, E) χ w.val.1 g G)
    (htrans : ∀ q : M, g w.val.1 ∈ hX.flow.unstableSet q →
      (LinearMap.range (((mfderiv 𝓘(ℝ, (κ → ℝ) × F) 𝓘(ℝ, E) G 0).toLinearMap :
          (κ → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (κ → ℝ) F)) : Submodule ℝ E) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) (g w.val.1)) = ⊤) :
    ∃ (m : ℕ) (O' : Set S) (δ' : ℝ)
      (χ' : O' ≃ₜ cornerBall (κ ⊕ {q : criticalPoints 𝓘(ℝ, E) f //
        w.val.2 ∈ range (hX.morseLatourCellComp hc x q)}) (EuclideanSpace ℝ (Fin m)) δ'),
      m + Nat.card {q : criticalPoints 𝓘(ℝ, E) f //
          w.val.2 ∈ range (hX.morseLatourCellComp hc x q)} + finrank ℝ E =
        finrank ℝ F + manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      IsOpen O' ∧ w ∈ O' ∧ 0 < δ' ∧ ∀ w' : O',
        (∃ hw' : w'.val.val.1 ∈ O, ∀ i, (χ' w').val.1 (.inl i) = (χ ⟨_, hw'⟩).val.1 i) ∧
        (∀ q, w'.val.val.2 ∈ range (hX.morseLatourCellComp hc x q) →
          w.val.2 ∈ range (hX.morseLatourCellComp hc x q)) ∧
        ∀ q, w'.val.val.2 ∈ range (hX.morseLatourCellComp hc x q.val) ↔
          (χ' w').val.1 (.inr q) = 0 := by
  have := hf.finite_criticalPoints.to_subtype
  cases nonempty_fintype {q : criticalPoints 𝓘(ℝ, E) f //
    w.val.2 ∈ range (hX.morseLatourCellComp hc x q)}
  obtain ⟨m₁, O₁, δ₁, χ₁, G₁, hm₁, hχ₁, hsub₁, hz₁, ht₁⟩ :=
    h.exists_isCornerChartAt_morseLatourCell hf hc hdense w.val.2
  have hw : g w.val.1 = w.val.2.val.1 := (hS _).1 w.property
  -- The derivative of the end along the stratum reaches the unstable manifold containing the end.
  obtain ⟨q, -, hq⟩ := exists_fst_morseLatourCell_mem_unstableSet hc w.val.2
  have htrans := htrans q (hw ▸ hq)
  rw [hw] at htrans
  replace htrans := top_le_iff.1 (htrans.ge.trans (sup_le_sup_left (ht₁ q hq) _))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le'
    (LinearMap.finrank_le_add_of_range_sup_range_eq_top htrans)
  rw [finrank_euclideanSpace_fin] at hm
  obtain ⟨O', δ', χ', hO', hwO', hδ', hχ'⟩ := hχ.exists_homeomorph_cornerBall_fiberProduct hS hχ₁
    htrans (F := EuclideanSpace ℝ (Fin m))
    (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hm])
  refine ⟨m, O', δ', χ', by rw [Nat.card_eq_fintype_card]; omega, hO', hwO', hδ', fun w' ↦ ?_⟩
  obtain ⟨hw₀, hw₁, hl, hr⟩ := hχ' w'
  exact ⟨⟨hw₀, hl⟩, hsub₁ _ hw₁, fun q ↦ hr q ▸ hz₁ ⟨_, hw₁⟩ q⟩

/-- **Fibre products with a Latour cell of the reversed pseudo-gradient.** Let `X` satisfy the
Morse–Smale condition, let `r` be a critical point, and let `S = L ×_M Ū(r)` be the fibre product of
a map `g : L → M` with the end map of the Latour cell of `r` for `-X`, the space of broken
half-trajectories of `X` arriving at `r`. The countably many levels `c` avoid the critical values
and are dense between `f r` and every higher critical value. Let `w` be a point of `S`, and let `χ`
be a corner chart of `L` at the first component of `w`, modelled on `[0, δ)^κ × B(0, δ)` in
`(κ → ℝ) × F`, in which `g` is of class `C¹` and transverse, along the stratum, to the stable
manifold of `X` containing its value.

Then `S` is homeomorphic near `w` to a corner ball in `(κ ⊕ β → ℝ) × ℝ^m`, where `β` is the set of
breaks of the half-trajectory of `w` and `m + |β| + ind r = dim F`, with the index of `r` for `f`.
The depth coordinates are as in `exists_homeomorph_cornerBall_fiberProduct`. -/
theorem IsMorseSmale.exists_homeomorph_cornerBall_fiberProduct_neg (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (z : criticalPoints 𝓘(ℝ, E) (-f)), (-c) i ≠ (-f) z)
    {r : criticalPoints 𝓘(ℝ, E) (-f)}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f r) (f y) ⊆ closure (range c)) [Countable ι]
    {S : Set (L × (hX.neg hf).morseLatourCell (-c) r)} (hS : ∀ p, p ∈ S ↔ g p.1 = p.2.val.1) {w : S}
    (hχ : IsCornerChartAt 𝓘(ℝ, E) χ w.val.1 g G)
    (htrans : ∀ q : M, g w.val.1 ∈ hX.flow.stableSet q →
      (LinearMap.range (((mfderiv 𝓘(ℝ, (κ → ℝ) × F) 𝓘(ℝ, E) G 0).toLinearMap :
          (κ → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (κ → ℝ) F)) : Submodule ℝ E) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) (g w.val.1)) = ⊤) :
    ∃ (m : ℕ) (O' : Set S) (δ' : ℝ)
      (χ' : O' ≃ₜ cornerBall (κ ⊕ {q : criticalPoints 𝓘(ℝ, E) (-f) //
        w.val.2 ∈ range ((hX.neg hf).morseLatourCellComp hc r q)}) (EuclideanSpace ℝ (Fin m)) δ'),
      m + Nat.card {q : criticalPoints 𝓘(ℝ, E) (-f) //
          w.val.2 ∈ range ((hX.neg hf).morseLatourCellComp hc r q)} +
        manifoldMorseIndex 𝓘(ℝ, E) f r = finrank ℝ F ∧
      IsOpen O' ∧ w ∈ O' ∧ 0 < δ' ∧ ∀ w' : O',
        (∃ hw' : w'.val.val.1 ∈ O, ∀ i, (χ' w').val.1 (.inl i) = (χ ⟨_, hw'⟩).val.1 i) ∧
        (∀ q, w'.val.val.2 ∈ range ((hX.neg hf).morseLatourCellComp hc r q) →
          w.val.2 ∈ range ((hX.neg hf).morseLatourCellComp hc r q)) ∧
        ∀ q, w'.val.val.2 ∈ range ((hX.neg hf).morseLatourCellComp hc r q.val) ↔
          (χ' w').val.1 (.inr q) = 0 := by
  obtain ⟨m, O', δ', χ', hm, hχ'⟩ :=
    (h.neg hf).exists_homeomorph_cornerBall_fiberProduct hf.neg hc
      (fun y ↦ Ioo_neg_neg_subset_closure_range_neg (hdense (Set.equivOfEq criticalPoints_neg y)))
      hS hχ fun q hq ↦ by
        rw [← hX.stableSet_eq_unstableSet_neg hf] at hq ⊢
        exact htrans q hq
  have hr : r.val ∈ criticalPoints 𝓘(ℝ, E) f := criticalPoints_neg.subset r.property
  have hind := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hr).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  exact ⟨m, O', δ', χ', by omega, hχ'⟩

end IsAdaptedPseudoGradient

end TauCeti
