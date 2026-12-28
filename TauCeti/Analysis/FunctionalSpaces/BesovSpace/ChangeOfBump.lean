/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.DyadicPartition

/-!
# Independence of inhomogeneous Besov spaces from the bump function

The definition of the inhomogeneous Besov space `B^s_{p,q}` (`TauCeti.BesovSpace`) is relative to
a chosen smooth bump function `φ : E → ℝ`, but the space itself is not: the Besov spaces built from
two bump functions `φ` and `φ'` contain the same tempered distributions, with equivalent norms.

Indeed, the Littlewood–Paley functions of `φ'` form a smooth dyadic partition, and the blocks of any
such partition give an equivalent norm on the Besov space of `φ`
(`TauCeti.BesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`).

## Main declarations

* `TemperedDistribution.MemBesov.of_bump`: a tempered distribution in `B^s_{p,q}` for `φ` lies in
  `B^s_{p,q}` for any other bump function `φ'`.
* `TauCeti.BesovSpace.bumpEquiv`: the identity on tempered distributions is an isomorphism of
  normed spaces between the Besov spaces built from two bump functions `φ` and `φ'`.

## References

* H. Triebel, *Theory of Function Spaces*, Section 2.3.2.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

/-- **Independence of the bump function.** A tempered distribution in the Besov space `B^s_{p,q}`
built from the Littlewood–Paley partition of `φ` lies in the Besov space `B^s_{p,q}` built from any
other bump function `φ'`. -/
theorem MemBesov.of_bump {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (φ' : ContDiffBump (0 : E)) :
    u.MemBesov φ' s p q := by
  have hφ := φ.isDyadicPartition_inhomogeneousLittlewoodPaley
  exact (memBesov_iff_of_isDyadicPartition hφ).2 ((memBesov_iff_of_isDyadicPartition hφ).1 hu)

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The Besov norms built from two bump functions are comparable: there is `C`, depending only on
`φ`, `φ'` and `s`, with `‖u‖_{B'} ≤ C ‖u‖_B`. -/
private theorem exists_norm_toBesovSpace_of_bump_le (φ' : ContDiffBump (0 : E)) :
    ∃ C : ℝ, ∀ u : BesovSpace F φ s p q,
      ‖(u.memBesov_toDistr.of_bump φ').toBesovSpace‖ ≤ C * ‖u‖ := by
  have hφ' := φ'.isDyadicPartition_inhomogeneousLittlewoodPaley
  obtain ⟨C, -, hC⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hφ' φ s
  refine ⟨C, fun u ↦ ?_⟩
  -- The weighted blocks of `u` for `φ'` are those of its image.
  have hu : weightedDyadicBlocks hφ'.toIsDyadicFamily u =
      (u.memBesov_toDistr.of_bump φ').toBesovSpace.weightedBlocks :=
    (weightedDyadicBlocks_eq_iff _).2 fun j ↦ by
      rw [coe_weightedBlocks_apply, MemBesov.toDistr_toBesovSpace, littlewoodPaleyBlock_apply]
  rw [← norm_weightedBlocks, ← hu]
  exact (hC u).1

variable (F) in
/-- **Independence of the bump function.** The Besov spaces `B^s_{p,q}` built from the
Littlewood–Paley partitions of two bump functions `φ` and `φ'` consist of the same tempered
distributions, with equivalent norms: the identity on tempered distributions is an isomorphism of
normed spaces between them (Triebel, *Theory of Function Spaces*, Section 2.3.2). -/
def bumpEquiv (φ φ' : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace F φ s p q ≃L[ℂ] BesovSpace F φ' s p q :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun u := (u.memBesov_toDistr.of_bump φ').toBesovSpace
      invFun v := (v.memBesov_toDistr.of_bump φ).toBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp)
      left_inv _ := ext (by simp)
      right_inv _ := ext (by simp) }
    _ _ (exists_norm_toBesovSpace_of_bump_le φ').choose_spec
    (exists_norm_toBesovSpace_of_bump_le φ).choose_spec

@[simp]
theorem toDistr_bumpEquiv (φ' : ContDiffBump (0 : E)) (u : BesovSpace F φ s p q) :
    (bumpEquiv F φ φ' s p q u).toDistr = u.toDistr :=
  MemBesov.toDistr_toBesovSpace _

@[simp]
theorem bumpEquiv_symm (φ' : ContDiffBump (0 : E)) :
    (bumpEquiv F φ φ' s p q).symm = bumpEquiv F φ' φ s p q :=
  ContinuousLinearEquiv.ext <| funext fun u ↦
    ext <| (MemBesov.toDistr_toBesovSpace _).trans (toDistr_bumpEquiv φ u).symm

end TauCeti.BesovSpace
