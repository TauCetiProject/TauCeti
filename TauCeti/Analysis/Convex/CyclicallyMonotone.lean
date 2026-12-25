/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.Analysis.Convex.MonotoneSet
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Pairing

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Monotone and cyclically monotone sets

Let `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` be a bilinear pairing of real vector spaces. A set `Γ ⊆ E × F` is
monotone when `0 ≤ B (x₁ - x₂) (y₁ - y₂)` for any two of its points `(x₁, y₁)` and `(x₂, y₂)`, and
cyclically monotone when no rearrangement of the second coordinates of finitely many of its points
increases the sum of the `B x y`. A cyclically monotone set is monotone. The converse holds when `B`
has rank at most one, in particular when `E` is a line, and fails in general: the graph of the
rotation of the plane by a right angle is monotone but not cyclically monotone.

The graph of a subdifferential is cyclically monotone, so a monotone set that is not cyclically
monotone is contained in no such graph.

## Main results

* `TauCeti.IsCyclicallyMonotone.isMonotoneSet`: a cyclically monotone set is monotone.
* `TauCeti.isCyclicallyMonotone_pairingCost_iff_isMonotoneSet`: for a pairing of rank at most one, a
  set is cyclically monotone exactly when it is monotone.
* `TauCeti.maximal_isCyclicallyMonotone_pairingCost_iff_maximal_isMonotoneSet`: for such a pairing,
  the maximal cyclically monotone sets are the maximal monotone sets.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Chapter 22.
-/

public section

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {Γ : Set (E × F)}

/-- A cyclically monotone set is monotone. -/
theorem IsCyclicallyMonotone.isMonotoneSet (h : IsCyclicallyMonotone (pairingCost B) Γ) :
    IsMonotoneSet B Γ := isMonotoneSet_iff.2 fun p hp q hq ↦ by
  have hswap := h.add_le_add_swap (x₁ := p.1) (y₁ := p.2) (x₂ := q.1) (y₂ := q.2) hp hq
  simp only [pairingCost_apply] at hswap
  rw [apply_fst_sub_fst_snd_sub_snd]
  linarith

/-- For a pairing of rank at most one, a set is cyclically monotone exactly when it is monotone.
The rank condition holds when `E` has dimension at most one, by `LinearMap.rank_le_domain`. -/
theorem isCyclicallyMonotone_pairingCost_iff_isMonotoneSet (hB : B.rank ≤ 1) :
    IsCyclicallyMonotone (pairingCost B) Γ ↔ IsMonotoneSet B Γ := by
  refine ⟨IsCyclicallyMonotone.isMonotoneSet, fun h ↦ ?_⟩
  -- A pairing of rank at most one is a product `B x y = φ x * ψ y`.
  have : Module.Free ℝ B.range := Module.Free.of_divisionRing ℝ B.range
  obtain ⟨ψ, hψ⟩ := (rank_submodule_le_one_iff' B.range).1 hB
  choose φ hφ using fun x ↦ Submodule.mem_span_singleton.1 (hψ (B.mem_range_self x))
  have hmul (x : E) (y : F) : B x y = φ x * ψ y := by
    rw [← hφ, LinearMap.smul_apply, smul_eq_mul]
  have hmono := (isMonotoneSet_iff_monovaryOn hmul).1 h
  rw [isCyclicallyMonotone_pairingCost_iff]
  intro n x y hxy σ
  have hvary : Monovary (fun i ↦ φ (x i)) (fun i ↦ ψ (y i)) := fun i j hij ↦
    hmono (hxy i) (hxy j) hij
  simpa only [hmul] using hvary.sum_mul_comp_perm_le_sum_mul (σ := σ)

/-- For a pairing of rank at most one, the maximal cyclically monotone sets are the maximal monotone
sets. -/
theorem maximal_isCyclicallyMonotone_pairingCost_iff_maximal_isMonotoneSet (hB : B.rank ≤ 1) :
    Maximal (IsCyclicallyMonotone (pairingCost B)) Γ ↔ Maximal (IsMonotoneSet B) Γ := by
  simp only [Maximal, isCyclicallyMonotone_pairingCost_iff_isMonotoneSet hB]

end TauCeti
