/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.AddVal

/-!
# The grade of a closed ball of a split norm

The lattice chain of a split norm uses the least norm value on each closed ball as its grade.
For a nonempty finite basis over a division ring with a discrete rank-one valuation, this
grade is the minimum of the thresholds rounded up separately in each coordinate.

## Main results

* `Module.Basis.inf_addValuation_smul_basis` evaluates the weighted minimum on a scalar
  multiple of a finite basis vector for any additive valuation into `WithTop ℝ` on a ring.
* `Module.Basis.isLeast_image_of_eq_inf_normalizedRealAddVal` computes the grade for a
  nonempty finite basis over a division ring with a discrete rank-one valuation when the
  norm is the minimum of the normalized coordinate valuations shifted by real weights.
* `Module.Basis.setOf_le_eq_setOf_inf_ceil` recovers the same closed ball at this grade
  under the same hypotheses.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un
  corps local*, Bull. Soc. Math. France 112 (1984), §§1.5, 1.8(i), pp. 264, 267.
* `TauCeti.RingTheory.Valuation.Discrete.AddVal` for normalization and surjectivity.
* `TauCeti.NumberTheory.LocalField.RealAddValuation` for the local field specialization.
-/

public section

namespace Module.Basis

variable {K V ι : Type*} [AddCommMonoid V] [Fintype ι]

-- Ordinary simp rewrites the coordinates to Finsupp.single before this formula can apply.
/-- For a finite basis `b` over a ring, an additive valuation `v` and real weights `w`,
the weighted minimum of the coordinate valuations on `a • b i` equals `v a + w i`. -/
theorem inf_addValuation_smul_basis [Ring K] [Module K V] (b : Basis ι K V)
    (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ) (i : ι) (a : K) :
    (Finset.univ.inf fun j ↦ v (b.repr (a • b i) j) + w j) = v a + w i := by
  classical
  rw [← b.repr_symm_single, LinearEquiv.apply_symm_apply]
  refine le_antisymm (Finset.inf_le_of_le (Finset.mem_univ i) ?_) (Finset.le_inf ?_)
  · rw [Finsupp.single_eq_same]
  · intro j _
    by_cases h : j = i
    · subst j
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, AddValuation.map_zero, WithTop.top_add]
      exact le_top

variable {Γ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ]
  [Module K V] [Nonempty ι]

/-- For a nonempty finite basis `b` over a division ring with a discrete rank-one valuation
`v`, suppose `α` is the minimum of the normalized coordinate valuations shifted by `w`.
The least value of `α` on `{x | r ≤ α x}` is the minimum of `⌈r - w i⌉ + w i`. -/
theorem isLeast_image_of_eq_inf_normalizedRealAddVal (b : Basis ι K V)
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (w : ι → ℝ)
    {α : V → WithTop ℝ} (hα : ∀ x, α x = Finset.univ.inf fun i ↦
      v.normalizedRealAddVal (b.repr x i) + w i) (r : ℝ) :
    IsLeast (α '' {x | (r : WithTop ℝ) ≤ α x})
      ↑(Finset.univ.inf' Finset.univ_nonempty fun i ↦ (⌈r - w i⌉ : ℝ) + w i) := by
  classical
  let g (i : ι) := (⌈r - w i⌉ : ℝ) + w i
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
    obtain ⟨a, ha⟩ := v.intAddVal_surjective (↑⌈r - w i⌉ : WithTop ℤ)
    have heq : α (a • b i) = ↑(Finset.univ.inf' Finset.univ_nonempty g) := by
      rw [hα, b.inf_addValuation_smul_basis, Valuation.normalizedRealAddVal_eq_map, ha]
      rw [WithTop.map_coe, ← WithTop.coe_add, hc]
    refine ⟨a • b i, ?_, heq⟩
    rw [Set.mem_ofPred_eq, heq, hc, WithTop.coe_le_coe]
    exact sub_le_iff_le_add.mp (Int.le_ceil (r - w i))
  · rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, hα, Finset.le_inf_iff] at hx
    rw [hα, Finset.le_inf_iff]
    intro j hj
    by_cases hz : b.repr x j = 0
    · rw [hz, AddValuation.map_zero, WithTop.top_add]
      exact le_top
    specialize hx j hj
    obtain ⟨m, hm⟩ := v.exists_int_normalizedRealAddVal (v.ne_zero_iff.mpr hz)
    rw [hm, ← WithTop.coe_add, WithTop.coe_le_coe] at hx ⊢
    apply (Finset.inf'_le g hj).trans
    exact add_le_add_left (Int.cast_le.mpr (Int.ceil_le.mpr (sub_le_iff_le_add.mpr hx))) _

/-- For a nonempty finite basis over a division ring with a discrete rank-one valuation,
if `α` is the minimum of the normalized coordinate valuations shifted by `w`, then the
closed ball at `r` is also the closed ball at its least value. -/
theorem setOf_le_eq_setOf_inf_ceil (b : Basis ι K V)
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (w : ι → ℝ)
    {α : V → WithTop ℝ} (hα : ∀ x, α x = Finset.univ.inf fun i ↦
      v.normalizedRealAddVal (b.repr x i) + w i) (r : ℝ) :
    {x | (r : WithTop ℝ) ≤ α x} =
      {x | ↑(Finset.univ.inf' Finset.univ_nonempty fun i ↦ (⌈r - w i⌉ : ℝ) + w i) ≤ α x} := by
  have h := b.isLeast_image_of_eq_inf_normalizedRealAddVal v w hα r
  obtain ⟨y, hy, heq⟩ := h.1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ h.2 ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  rw [← heq] at hx
  exact le_trans hy hx

end Module.Basis
