/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Topology.Order.Compact
public import TauCeti.LinearAlgebra.Ray
import Mathlib.Tactic.FunProp

/-!
# Norm estimates and partitions of rays

`TauCeti.sameRay_of_partition` chains ray relations along a finite ordered partition of an
interval in a linear order, provided a map `w` vanishes at a point of the interval only if it
vanishes at every earlier point. For a map into a normed additive group, this vanishing condition
follows from monotonicity of the norm. No compatibility between the norm and scalar
multiplication is needed.

For vectors on distinct rays, the difference of nonnegative multiples controls the sum of
the coefficients. This gives a uniform separation estimate for the two outgoing rays.

## Main results

* `TauCeti.sameRay_of_partition_of_monotoneOn_norm`: rays chain through a partition when the norm
  is nondecreasing.
* `TauCeti.exists_mul_add_le_norm_sub_of_not_sameRay`: distinct rays have a uniform
  lower bound for differences of nonnegative multiples.
-/

public section

open Set

namespace TauCeti

variable {R α F : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [LinearOrder α] [NormedAddCommGroup F] [Module R F] {w : α → F}

/-- **Rays chain through a partition, normed form.** If a map `w` into a normed additive group with
an ordered scalar module structure lies, on each piece of an ordered partition, on the ray of its
value at the end of that piece, and its norm is nondecreasing, then every value lies on the ray of
the final value. -/
theorem sameRay_of_partition_of_monotoneOn_norm {k : ℕ} (τ : Fin (k + 2) → α)
    (hτ : ∀ i : Fin (k + 1), τ i.castSucc ≤ τ i.succ)
    (hpiece : ∀ i : Fin (k + 1), ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      SameRay R (w t) (w (τ i.succ)))
    (hmono : MonotoneOn (fun t ↦ ‖w t‖) (Icc (τ 0) (τ (Fin.last (k + 1)))))
    {t : α} (ht : t ∈ Icc (τ 0) (τ (Fin.last (k + 1)))) :
    SameRay R (w t) (w (τ (Fin.last (k + 1)))) :=
  sameRay_of_partition τ hτ hpiece (fun _ hs _ hu hsu hu0 ↦ by simpa [hu0] using hmono hs hu hsu)
    ht

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference of nonnegative multiples of vectors on distinct rays has norm bounded
below by a positive constant times the sum of the coefficients. -/
theorem exists_mul_add_le_norm_sub_of_not_sameRay {v₁ v₂ : E} (h : ¬ SameRay ℝ v₁ v₂) :
    ∃ m > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → m * (a + b) ≤ ‖a • v₁ - b • v₂‖ := by
  have hc : IsCompact (segment ℝ v₁ (-v₂)) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn ⟨v₁, left_mem_segment ℝ v₁ (-v₂)⟩
    continuous_norm.continuousOn
  have hz0 : z ≠ 0 := by
    intro heq
    have hr : SameRay ℝ (-v₁) (-v₂) := by
      simpa [heq] using mem_segment_iff_sameRay.1 hz
    exact h hr.of_neg
  refine ⟨‖z‖, norm_pos_iff.2 hz0, fun a b ha hb ↦ ?_⟩
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · rw [← hab, mul_zero]
    exact norm_nonneg _
  have hv : (a / (a + b)) • v₁ + (b / (a + b)) • (-v₂) ∈ segment ℝ v₁ (-v₂) :=
    mem_segment_iff_div.2 ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • v₁ - b • v₂ =
      (a + b) • ((a / (a + b)) • v₁ + (b / (a + b)) • (-v₂)) := by
    simp [smul_add, smul_smul, mul_div_cancel₀, hab.ne', sub_eq_add_neg]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hab]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hmin hv) hab.le)

end Separation

end TauCeti
