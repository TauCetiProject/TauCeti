/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.NumberTheory.LocalField.RealAddValuation

/-!
# The grade of a closed ball of a split norm

The lattice chain of a split norm uses the least norm value on each closed ball as its grade.
For a nonempty finite basis over a nonarchimedean local field, this value is the minimum
of the thresholds rounded up separately in each coordinate.

## Main results

* `Module.Basis.inf_normalizedRealAddVal_smul_basis` evaluates the weighted minimum on a
  scalar multiple of a basis vector over a nonarchimedean local field.
* `Module.Basis.isLeast_image_of_eq_inf_normalizedRealAddVal` computes the attained grade
  for a norm given by the minimum of the weighted coordinate valuations.
* `Module.Basis.setOf_le_eq_setOf_inf_ceil` recovers the same closed ball at this grade
  under the same hypotheses.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un
  corps local*, Bull. Soc. Math. France 112 (1984), §§1.5, 1.8(i), pp. 264, 267.
* `TauCeti.NumberTheory.LocalField.RealAddValuation` for the normalized coordinate valuation.
-/

public section

open ValuativeRel TauCeti

namespace Module.Basis

variable {K V ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- For a finite basis over a nonarchimedean local field, only the coordinate at `i` can
contribute a finite value to the weighted minimum on `a • b i`. -/
theorem inf_normalizedRealAddVal_smul_basis (b : Basis ι K V) (w : ι → ℝ) (i : ι) (a : K) :
    (Finset.univ.inf fun j ↦
      (valuation K).normalizedRealAddVal (b.repr (a • b i) j) + w j) =
      (valuation K).normalizedRealAddVal a + w i := by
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

variable [Nonempty ι]

/-- For a nonempty finite basis `b` over a nonarchimedean local field, suppose `α` is the
minimum of the normalized coordinate valuations shifted by the real weights `w`.
The least value of `α` on `{x | r ≤ α x}` is the minimum of `⌈r - w i⌉ + w i`. -/
theorem isLeast_image_of_eq_inf_normalizedRealAddVal (b : Basis ι K V) (w : ι → ℝ)
    {α : V → WithTop ℝ} (hα : ∀ x, α x = Finset.univ.inf fun i ↦
      (valuation K).normalizedRealAddVal (b.repr x i) + w i) (r : ℝ) :
    IsLeast (α '' {x | (r : WithTop ℝ) ≤ α x})
      ↑(Finset.univ.inf' Finset.univ_nonempty fun i ↦ (⌈r - w i⌉ : ℝ) + w i) := by
  classical
  let g (i : ι) := (⌈r - w i⌉ : ℝ) + w i
  let c := Finset.univ.inf' Finset.univ_nonempty g
  have hrc : r ≤ c :=
    Finset.le_inf' _ _ fun j _ ↦ sub_le_iff_le_add.mp (Int.le_ceil (r - w j))
  have lower (x : V) (hx : (r : WithTop ℝ) ≤ α x) : (c : WithTop ℝ) ≤ α x := by
    rw [hα, Finset.le_inf_iff] at hx ⊢
    intro j hj
    by_cases hz : b.repr x j = 0
    · rw [hz, AddValuation.map_zero, WithTop.top_add]
      exact le_top
    specialize hx j hj
    rw [normalizedRealAddVal_valuation_of_ne_zero hz, ← WithTop.coe_add, WithTop.coe_le_coe]
      at hx ⊢
    apply (Finset.inf'_le g hj).trans
    exact add_le_add_left (Int.cast_le.mpr (Int.ceil_le.mpr (sub_le_iff_le_add.mpr hx))) _
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    have hc : g i = c := le_antisymm (Finset.le_inf' _ _ hmin) (Finset.inf'_le g hi)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
    let x := (π : K) ^ ⌈r - w i⌉ • b i
    have heq : α x = (c : WithTop ℝ) := by
      rw [hα, b.inf_normalizedRealAddVal_smul_basis]
      rw [normalizedRealAddVal_valuation_zpow_of_ne_zero hπ0,
        normalizedRealAddVal_valuation_irreducible hπ, WithTop.untop₀_one, mul_one]
      rw [← WithTop.coe_add, ← hc]
    exact ⟨x, (WithTop.coe_le_coe.mpr hrc).trans heq.ge, heq⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact lower x hx

/-- Under the same splitting hypothesis on a nonempty finite basis over a nonarchimedean
local field, the closed ball at `r` is also the closed ball at its least value. -/
theorem setOf_le_eq_setOf_inf_ceil (b : Basis ι K V) (w : ι → ℝ)
    {α : V → WithTop ℝ} (hα : ∀ x, α x = Finset.univ.inf fun i ↦
      (valuation K).normalizedRealAddVal (b.repr x i) + w i) (r : ℝ) :
    {x | (r : WithTop ℝ) ≤ α x} =
      {x | ↑(Finset.univ.inf' Finset.univ_nonempty fun i ↦ (⌈r - w i⌉ : ℝ) + w i) ≤ α x} := by
  have h := b.isLeast_image_of_eq_inf_normalizedRealAddVal w hα r
  obtain ⟨y, hy, heq⟩ := h.1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ h.2 ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  rw [← heq] at hx
  exact le_trans hy hx

end Module.Basis
