/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Monotone
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional

/-!
# Local domination of normal functionals

Below each nonzero positive operator there is a nonzero positive operator `b` such that
a given normal functional is bounded above in real part on `[0, b]` by a multiple of a
vector functional. This estimate is used to transfer strong convergence on bounded sets
between representations.

## References

J. Peterson, *Notes on von Neumann Algebras* (2013), Lemma 4.2.1 and Proposition 4.2.2
(iv) ⇒ (i), pp. 59–60. We adapt the maximality argument for projections to intervals
below arbitrary positive operators. We compare real parts of two normal functionals,
requiring only that the comparison functional have positive real part at the upper endpoint.
-/

public section

open Filter Topology Set
open scoped InnerProductSpace

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

variable {φ ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ}

/-- On a nontrivial subinterval of the positive interval below `t`, the real part of a
normal functional is dominated by a positive multiple of that of any normal functional
strictly positive in real part at `t`. -/
theorem IsNormalFunctional.exists_le_mul_re_on_Icc
    (hφ : M.IsNormalFunctional φ) (hψ : M.IsNormalFunctional ψ)
    {t : M.toStarSubalgebra} (ht : 0 ≤ t) (hψt : 0 < (ψ t).re) :
    ∃ b : M.toStarSubalgebra, 0 < b ∧ b ≤ t ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc 0 b, (φ x).re ≤ r * (ψ x).re := by
  obtain ⟨r, hr₀, hr₁⟩ := exists_pos_lt_mul hψt (φ t).re
  let s : Set M.toStarSubalgebra := {a | 0 ≤ a ∧ a ≤ t ∧ r * (ψ a).re ≤ (φ a).re}
  have hs : (0 : M.toStarSubalgebra) ∈ s := by simp [s, ht]
  suffices ∃ a, Maximal (· ∈ s) a by
    obtain ⟨a, ⟨ha, hat, ha'⟩, hmax⟩ := this
    have hne : a ≠ t := by
      rintro rfl
      exact hr₁.not_ge ha'
    refine ⟨t - a, sub_pos.mpr (lt_of_le_of_ne hat hne), sub_le_self _ ha, r, hr₀, ?_⟩
    intro x hx
    by_contra! h
    have hax : a + x ∈ s := by
      refine ⟨add_nonneg ha hx.1, le_sub_iff_add_le'.mp hx.2, ?_⟩
      rw [map_add, map_add, Complex.add_re, Complex.add_re, mul_add]
      exact add_le_add ha' h.le
    have hx₀ := (add_le_iff_nonpos_right a).mp (hmax hax (le_add_of_nonneg_right hx.1))
    simp [le_antisymm hx₀ hx.1] at h
  refine exists_maximal_of_monotone_stronglyClosed ⟨0, hs⟩ ⟨t, fun _ h ↦ h.2.1⟩ ?_
  intro ι _ _ _ x y hx hm hl
  have hm' : Monotone (fun i ↦ (x i : H →L[ℂ] H)) := hm
  have hy := ContinuousLinearMap.isLUB_of_tendsto_pointwise hm'
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hl)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(hx i).1.trans (hy.1 (mem_range_self i)), hy.2 ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (hx j).2.1
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul
    (hψ.tendsto (x := x) (y := y) hm' hl).re)
    (hφ.tendsto (x := x) (y := y) hm' hl).re (.of_forall fun i ↦ (hx i).2.2)

/-- Below a nonzero positive operator `t` there is a nonzero positive operator `b` such that
a fixed positive multiple of a vector functional bounds the real part of `φ` on `[0, b]`. -/
theorem IsNormalFunctional.exists_le_mul_inner_on_Icc
    (hφ : M.IsNormalFunctional φ) {t : M.toStarSubalgebra} (ht : 0 < t) :
    ∃ b : M.toStarSubalgebra, 0 < b ∧ b ≤ t ∧
      ∃ (ξ : H) (r : ℝ), 0 < r ∧ ∀ x ∈ Icc 0 b, (φ x).re ≤ r * (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re := by
  obtain ⟨ξ, hξ⟩ := exists_innerLinearMap_re_pos ht
  obtain ⟨b, hb, hbt, hr⟩ := hφ.exists_le_mul_re_on_Icc
    (M.isNormalFunctional_innerLinearMap ξ ξ) ht.le hξ
  simp only [innerLinearMap_apply] at hr
  exact ⟨b, hb, hbt, ξ, hr⟩

end VonNeumannAlgebra
