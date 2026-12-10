/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Moreau's decomposition for closed convex cones

Let `K` be a closed convex cone (a `ProperCone ℝ H`) in a real Hilbert space `H`, and let
`K° = {c | -c ∈ K*}` be its polar cone, the negative of the dual cone `K* = ProperCone.innerDual K`.
Every `x : H` is uniquely the sum `x = a + b` of an element `a ∈ K` and an element `b ∈ K°` that
are orthogonal, `⟪a, b⟫ = 0`; moreover `a` is the nearest point of `K` to `x` and `b` is the
nearest point of `K°` to `x` (Moreau's decomposition).

The point `a` is the nearest point of `K` to `x`, which exists in a complete space
(`exists_norm_eq_iInf_of_complete_convex`). The variational inequality
`⟪x - a, c - a⟫ ≤ 0` for `c ∈ K` (`norm_eq_iInf_iff_real_inner_le_zero`), tested at `c = 0`,
`c = 2 • a` and `c = a + k` for `k ∈ K`, shows that `b = x - a` is orthogonal to `a` and lies in
`K°`. Then `b` satisfies the variational inequality of `K°`, since `⟪x - b, c - b⟫ = ⟪a, c⟫ ≤ 0`
for `c ∈ K°`. For uniqueness, two decompositions give
`‖a - a'‖ ^ 2 = ⟪a - a', b' - b⟫ = ⟪a, b'⟫ + ⟪a', b⟫ ≤ 0`.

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
  -- A point satisfying the variational inequality of a convex set is a nearest point.
  have hnear {S : Set H} (hS : Convex ℝ S) {v : H} (hv : v ∈ S)
      (h : ∀ w ∈ S, ⟪x - v, w - v⟫ ≤ 0) : IsMinOn (fun c => ‖x - c‖) S v := by
    have heq := (norm_eq_iInf_iff_real_inner_le_zero hS hv).2 h
    exact isMinOn_iff.2 fun w hw ↦ heq ▸
      ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : S)
  -- The nearest point `a` of `K` to `x` and its variational inequality.
  obtain ⟨a, ha, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex ⟨0, K.zero_mem⟩ K.isClosed.isComplete K.convex x
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero K.convex ha).1 hmin
  -- Testing at `0` and `2 • a` gives `⟪a, x - a⟫ = 0`.
  have horth : ⟪a, x - a⟫ = 0 := by
    have h₀ := hvar 0 K.zero_mem
    have h₂ := hvar ((2 : ℝ) • a) (K.smul_mem ha zero_le_two)
    rw [zero_sub, inner_neg_right] at h₀
    rw [show (2 : ℝ) • a - a = a by module] at h₂
    rw [real_inner_comm]
    linarith
  -- Testing at `a + k` shows that `x - a` is in the polar cone.
  have hpolar : -(x - a) ∈ ProperCone.innerDual (K : Set H) := by
    refine ProperCone.mem_innerDual.2 fun k hk ↦ ?_
    have h := hvar (a + k) (K.add_mem ha hk)
    rw [add_sub_cancel_left, real_inner_comm] at h
    rw [inner_neg_right]
    linarith
  refine ⟨a, x - a, ha, hpolar, add_sub_cancel a x, horth, hnear K.convex ha hvar,
    hnear (ProperCone.innerDual (K : Set H)).convex.neg hpolar fun c hc ↦ ?_,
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
