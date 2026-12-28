/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Geometry.Toric.Algebraic.Counterexamples
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Full

/-!
# Examples: integral lattices and full lattices

The range of an integral lattice is a full lattice
(`TauCeti.Toric.isFullLattice_range_of_isIntegralLattice`), and likewise the inclusion of a full
lattice is an integral lattice (`TauCeti.Toric.isIntegralLattice_subtype_of_isFullLattice`).

* The standard coordinatewise inclusion `ℤ^d → ℝ^d` is an integral lattice, so its range is a
  full lattice (`TauCeti.Examples.ToricLattice.isFullLattice_range_intCast`).
* Injectivity of `i` is not enough: the additive map `ℤ² → ℝ`, `(a, b) ↦ a + b * √2`, is
  injective but not an integral lattice
  (`TauCeti.Examples.ToricLattice.exists_injective_not_isIntegralLattice`).
* The range of that map is not a full lattice either: it contains the `ℤ`-linearly independent
  pair `1`, `√2`, which is not linearly independent over `ℝ`
  (`TauCeti.Examples.ToricLattice.not_isFullLattice_range_sqrtTwoLineMap`).

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.2.
-/

public section

open TauCeti.Toric

namespace TauCeti.Examples.ToricLattice

/-- The standard coordinatewise inclusion `ℤ^d → ℝ^d` is an integral lattice, hence its range
is a full lattice. -/
theorem isFullLattice_range_intCast (d : ℕ) :
    (LinearMap.range ((Int.castAddHom ℝ).compLeft (Fin d)).toIntLinearMap).IsFullLattice ℝ :=
  isFullLattice_range_of_isIntegralLattice (isIntegralLattice_intCast d)

/-- The set `{1, √2}` lies in the range of the additive map `(a, b) ↦ a + b * √2`. -/
private theorem subset_range_sqrtTwoLineMap :
    ({1, Real.sqrt 2} : Set ℝ) ⊆
      (LinearMap.range sqrtTwoLineMap.toIntLinearMap : Submodule ℤ ℝ) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨(1, 0), by simp [sqrtTwoLineMap_apply]⟩
  · exact ⟨(0, 1), by simp [sqrtTwoLineMap_apply]⟩

/-- The set `{1, √2}` is linearly independent over `ℤ` and lies in the range of the additive map
`(a, b) ↦ a + b * √2`. -/
private theorem linearIndepOn_int_range_sqrtTwoLineMap :
    ({1, Real.sqrt 2} : Set ℝ) ⊆
      (LinearMap.range sqrtTwoLineMap.toIntLinearMap : Submodule ℤ ℝ) ∧
    LinearIndepOn ℤ id ({1, Real.sqrt 2} : Set ℝ) := by
  refine ⟨subset_range_sqrtTwoLineMap, ?_⟩
  rw [LinearIndepOn.pair_iff (i := (1 : ℝ)) (j := Real.sqrt 2) id
    irrational_sqrt_two.ne_one.symm]
  intro c d hcd
  have h : sqrtTwoLineMap (c, d) = 0 := by
    rw [sqrtTwoLineMap_apply]
    simpa [zsmul_eq_mul, mul_comm] using hcd
  have hzero : (c, d) = (0, 0) := sqrtTwoLineMap_injective (by simpa using h)
  exact Prod.ext_iff.mp hzero

/-- `{1, √2}` is linearly dependent over `ℝ`: `√2 • 1 = √2`. -/
private theorem not_linearIndepOn_real_sqrtTwo :
    ¬ LinearIndepOn ℝ id ({1, Real.sqrt 2} : Set ℝ) := by
  intro hli
  exact ((linearIndepOn_pair_iff (K := ℝ) (v := id) (i := (1 : ℝ)) (j := Real.sqrt 2)
    irrational_sqrt_two.ne_one.symm one_ne_zero).mp hli (Real.sqrt 2)) (by simp)

/-- The range of `(a, b) ↦ a + b * √2` is not a full lattice: it contains the `ℤ`-linearly
independent pair `1`, `√2`, which is not linearly independent over `ℝ`. -/
theorem not_isFullLattice_range_sqrtTwoLineMap :
    ¬ (LinearMap.range sqrtTwoLineMap.toIntLinearMap).IsFullLattice ℝ := by
  intro hfull
  obtain ⟨hsub, hliZ⟩ := linearIndepOn_int_range_sqrtTwoLineMap
  exact not_linearIndepOn_real_sqrtTwo (hfull.linearIndepOn _ hsub hliZ)

/-- **Injectivity is not enough for an integral lattice.** The additive map `ℤ² → ℝ`,
`(a, b) ↦ a + b * √2`, is injective but is not an integral lattice. -/
theorem exists_injective_not_isIntegralLattice :
    ∃ i : ℤ × ℤ →+ ℝ, Function.Injective i ∧ ¬ IsIntegralLattice i :=
  ⟨sqrtTwoLineMap, sqrtTwoLineMap_injective, not_isIntegralLattice_sqrtTwoLineMap⟩

end TauCeti.Examples.ToricLattice
