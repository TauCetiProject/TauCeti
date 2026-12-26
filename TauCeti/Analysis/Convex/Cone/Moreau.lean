/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Convex.NormalCone.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Moreau's decomposition for closed convex cones

Let `K` be a closed convex cone (a `ProperCone ℝ H`) in a real Hilbert space `H`, and let
`K° = {c | -c ∈ K*}` be its polar cone, the negative of the dual cone `K* = ProperCone.innerDual K`.
Every `x : H` is uniquely the sum `x = a + b` of an element `a ∈ K` and an element `b ∈ K°` that
are orthogonal, `⟪a, b⟫ = 0`; moreover `a` is the nearest point of `K` to `x` and `b` is the
nearest point of `K°` to `x` (Moreau's decomposition).

Equivalently, `x - a` is normal to `K` at `a`: the vectors normal to a cone at one of its points `a`
are those of the polar cone that are orthogonal to `a`
(`TauCeti.mem_normalCone_pointedCone_iff`).

## Main results

* `TauCeti.exists_unique_moreau_decomposition`: Moreau's decomposition for a closed convex cone in
  a real Hilbert space.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Theorem 6.30, p. 123.
* J.-J. Moreau, *Décomposition orthogonale d'un espace hilbertien selon deux cônes mutuellement
  polaires*, C. R. Acad. Sci. Paris 255 (1962), 238–240.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Moreau's decomposition.** Let `K` be a closed convex cone in a real Hilbert space. Every `x`
is the sum `a + b` of an element `a ∈ K` and an element `b` of the polar cone (`-b` in the dual
cone `ProperCone.innerDual K`) with `⟪a, b⟫ = 0`; the summands are the nearest points of `K` and of
the polar cone to `x`, and they are the only such orthogonal pair summing to `x`. -/
theorem exists_unique_moreau_decomposition (K : ProperCone ℝ H) (x : H) :
    ∃ a b : H, a ∈ K ∧ -b ∈ ProperCone.innerDual (K : Set H) ∧ a + b = x ∧ ⟪a, b⟫ = 0 ∧
      IsMinOn (fun c => ‖x - c‖) (K : Set H) a ∧
      IsMinOn (fun c => ‖x - c‖) {c | -c ∈ ProperCone.innerDual (K : Set H)} b ∧
      ∀ a' b' : H, a' ∈ K → -b' ∈ ProperCone.innerDual (K : Set H) → a' + b' = x →
        ⟪a', b'⟫ = 0 → a' = a ∧ b' = b := by
  -- The nearest point `a` of `K` to `x`; the displacement `x - a` is normal to `K` at `a`.
  obtain ⟨a, ha, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex ⟨0, K.zero_mem⟩ K.isClosed.isComplete K.convex x
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero K.convex ha).1 hmin
  have hnormal : innerSL ℝ (x - a) ∈ normalCone (K : Set H) a := by
    simpa only [mem_normalCone_iff, innerSL_apply_apply] using hvar
  -- So `x - a` lies in the polar cone and is orthogonal to `a`.
  obtain ⟨hle, horth⟩ := (mem_normalCone_pointedCone_iff (K := (K : PointedCone ℝ H)) ha).1 hnormal
  have hpolar : -(x - a) ∈ ProperCone.innerDual (K : Set H) := by
    refine ProperCone.mem_innerDual.2 fun k hk ↦ ?_
    rw [inner_neg_right, real_inner_comm, neg_nonneg, ← innerSL_apply_apply ℝ]
    exact hle k hk
  rw [innerSL_apply_apply, real_inner_comm] at horth
  refine ⟨a, x - a, ha, hpolar, add_sub_cancel a x, horth,
    (K.convex.isMinOn_norm_sub_iff_real_inner_le_zero ha).2 hvar,
    ((ProperCone.innerDual (K : Set H)).convex.neg.isMinOn_norm_sub_iff_real_inner_le_zero
      hpolar).2 fun c hc ↦ ?_,
    fun a' b' ha' hb' hab' horth' ↦ ?_⟩
  · -- `⟪x - (x - a), c - (x - a)⟫ = ⟪a, c⟫ - ⟪a, x - a⟫ = ⟪a, c⟫ ≤ 0` for `c` in the polar cone.
    have h := ProperCone.mem_innerDual.1 hc ha
    rw [sub_sub_cancel, inner_sub_right, horth, sub_zero]
    rw [inner_neg_right] at h
    linarith
  -- Uniqueness: `‖a - a'‖ ^ 2 = ⟪a - a', b' - (x - a)⟫ = ⟪a, b'⟫ + ⟪a', x - a⟫ ≤ 0`.
  have h₁ := ProperCone.mem_innerDual.1 hb' ha
  have h₂ := ProperCone.mem_innerDual.1 hpolar ha'
  rw [inner_neg_right] at h₁ h₂
  have hb'eq : b' = x - a' := eq_sub_of_add_eq' hab'
  subst hb'eq
  have hsq : ‖a - a'‖ ^ 2 = ⟪a, x - a'⟫ + ⟪a', x - a⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at horth horth' ⊢
    rw [real_inner_comm a a']
    linarith
  have hnorm : ‖a - a'‖ = 0 := by nlinarith [norm_nonneg (a - a')]
  obtain rfl : a' = a := (sub_eq_zero.1 (norm_eq_zero.1 hnorm)).symm
  exact ⟨rfl, rfl⟩

end TauCeti
