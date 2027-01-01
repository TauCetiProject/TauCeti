/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.PositiveCone

/-!
# The Jordan exponential

The Jordan exponential `jordanExp` applies `Real.exp` through the spectral functional calculus.
It evaluates on zero, the unit, and scalar multiples of the unit (`jordanExp_zero`,
`jordanExp_one`, `jordanExp_smul_one`), acts componentwise on any complete system
(`jordanExp_eq_sum_of_isCompleteSystem`), and in a finite-dimensional formally real real Jordan
algebra maps onto the positive cone (`range_jordanExp`).

## Main definitions

* `TauCeti.Jordan.jordanExp`: the Jordan exponential `spectralMap ℝ Real.exp`.

## Main results

* `TauCeti.Jordan.jordanExp_mem_posCone` and `TauCeti.Jordan.range_jordanExp`: `jordanExp` maps
  `J` onto `posCone ℝ J`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Sections II.3 and III.2.
-/

public section

noncomputable section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section JordanExp

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J]

/-- The Jordan exponential `spectralMap ℝ Real.exp`. -/
def jordanExp (u : J) : J := spectralMap ℝ Real.exp u

/-- Definition of the Jordan exponential in terms of the functional calculus. -/
theorem jordanExp_def (u : J) : jordanExp u = spectralMap ℝ Real.exp u := (rfl)

/-- The Jordan exponential of zero is the unit. -/
@[simp]
theorem jordanExp_zero : jordanExp (0 : J) = 1 := by simp [jordanExp_def]

/-- The Jordan exponential of the unit is `Real.exp 1 • 1`. -/
@[simp]
theorem jordanExp_one : jordanExp (1 : J) = Real.exp 1 • (1 : J) := by simp [jordanExp_def]

/-- The Jordan exponential of a scalar multiple of the unit applies `Real.exp` to the scalar. -/
@[simp]
theorem jordanExp_smul_one (c : ℝ) : jordanExp (c • (1 : J)) = Real.exp c • (1 : J) := by
  simp [jordanExp_def]

/-- The Jordan exponential acts componentwise on a complete system. -/
theorem jordanExp_eq_sum_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → ℝ}
    (hp : IsCompleteSystem p) {u : J} (hu : u = ∑ i, a i • p i) :
    jordanExp u = ∑ i, Real.exp (a i) • p i :=
  spectralMap_eq_sum_of_isCompleteSystem hp hu Real.exp

section Finite

variable [Module.Finite ℝ J] [IsFormallyReal J]

/-- The exponential takes values in the positive cone. -/
theorem jordanExp_mem_posCone (u : J) : jordanExp u ∈ posCone ℝ J := by
  obtain ⟨n, p, a, hp, -, hrep⟩ := spectralResolution ℝ u
  exact (mem_posCone_iff_pos_of_spectral hp (jordanExp_eq_sum_of_isCompleteSystem hp hrep)).mpr
    fun i ↦ Real.exp_pos (a i)

/-- The exponential maps onto the positive cone. -/
theorem range_jordanExp : Set.range (jordanExp (J := J)) = posCone ℝ J := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr jordanExp_mem_posCone) fun x hx ↦
    ⟨spectralMap ℝ Real.log x, ?_⟩
  rw [jordanExp_def, ← spectralMap_comp]
  exact (spectralMap_eq_iff.mpr fun μ hμ ↦ Real.exp_log (mem_posCone.mp hx μ hμ)).trans
    (spectralMap_id x)

end Finite

end JordanExp

end TauCeti.Jordan
