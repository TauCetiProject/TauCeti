/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.DyadicPartition

/-!
# Independence of homogeneous Besov spaces from the bump function

The definition of the homogeneous Besov space `\dot B^s_{p,q}` (`TauCeti.HomogeneousBesovSpace`)
is relative to a chosen smooth bump function `φ : E → ℝ`, but the space itself is not: the
homogeneous Besov spaces built from two bump functions `φ` and `φ'` contain the same tempered
distributions, with equivalent seminorms.

Indeed, the homogeneous Littlewood–Paley functions of `φ'` form a smooth homogeneous dyadic
partition (`ContDiffBump.isHomogeneousDyadicPartition_littlewoodPaley`), and the blocks of any such
partition give an equivalent seminorm on the homogeneous Besov space of `φ`
(`TauCeti.HomogeneousBesovSpace.exists_norm_weightedDyadicBlocks_le_and_norm_le`).

## Main declarations

* `TemperedDistribution.MemHomogeneousBesov.of_bump`: a tempered distribution in `\dot B^s_{p,q}`
  for `φ` lies in `\dot B^s_{p,q}` for any other bump function `φ'`.
* `TauCeti.HomogeneousBesovSpace.bumpEquiv`: the identity on tempered distributions is an
  isomorphism of seminormed spaces between the homogeneous Besov spaces built from two bump
  functions `φ` and `φ'`.

## References

* H. Triebel, *Theory of Function Spaces*, Chapter 5.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

/-- **Independence of the bump function.** A tempered distribution in the homogeneous Besov
space `\dot B^s_{p,q}` built from the Littlewood–Paley partition of `φ` lies in the homogeneous
Besov space `\dot B^s_{p,q}` built from any other bump function `φ'`. -/
theorem MemHomogeneousBesov.of_bump {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (φ' : ContDiffBump (0 : E)) : u.MemHomogeneousBesov φ' s p q := by
  have hφ := φ.isHomogeneousDyadicPartition_littlewoodPaley
  exact (memHomogeneousBesov_iff_of_isHomogeneousDyadicPartition hφ).2
    ((memHomogeneousBesov_iff_of_isHomogeneousDyadicPartition hφ).1 hu)

end TemperedDistribution

namespace TauCeti.HomogeneousBesovSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The homogeneous Besov seminorms built from two bump functions are comparable: there is `C`,
depending only on `F`, `φ`, `φ'`, `s`, `p` and `q`, with `‖u‖_{\dot B'} ≤ C ‖u‖_{\dot B}`. -/
private theorem exists_norm_toHomogeneousBesovSpace_of_bump_le (φ' : ContDiffBump (0 : E)) :
    ∃ C : ℝ, ∀ u : HomogeneousBesovSpace F φ s p q,
      ‖(u.memHomogeneousBesov_toDistr.of_bump φ').toHomogeneousBesovSpace‖ ≤ C * ‖u‖ := by
  have hφ' := φ'.isHomogeneousDyadicPartition_littlewoodPaley
  obtain ⟨C, -, hC⟩ := exists_norm_weightedDyadicBlocks_le_and_norm_le (F := F) hφ' φ s
  refine ⟨C, fun u ↦ ?_⟩
  -- The weighted blocks of `u` for `φ'` are those of its image.
  have hu : weightedDyadicBlocks hφ'.toIsHomogeneousDyadicFamily u =
      (u.memHomogeneousBesov_toDistr.of_bump φ').toHomogeneousBesovSpace.weightedBlocks :=
    (weightedDyadicBlocks_eq_iff _).2 fun j ↦ by
      rw [coe_weightedBlocks_apply, MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace,
        homogeneousLittlewoodPaleyBlock_apply]
  rw [← norm_weightedBlocks, ← hu]
  exact (hC u).1

variable (F) in
/-- **Independence of the bump function.** The homogeneous Besov spaces `\dot B^s_{p,q}` built
from the Littlewood–Paley partitions of two bump functions `φ` and `φ'` consist of the same
tempered distributions, with equivalent seminorms: the identity on tempered distributions is an
isomorphism of seminormed spaces between them (Triebel, *Theory of Function Spaces*, Chapter 5).
At the level of the predicate this is `TemperedDistribution.MemHomogeneousBesov.of_bump`. -/
def bumpEquiv (φ φ' : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    HomogeneousBesovSpace F φ s p q ≃L[ℂ] HomogeneousBesovSpace F φ' s p q :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun u := (u.memHomogeneousBesov_toDistr.of_bump φ').toHomogeneousBesovSpace
      invFun v := (v.memHomogeneousBesov_toDistr.of_bump φ).toHomogeneousBesovSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp)
      left_inv _ := ext (by simp)
      right_inv _ := ext (by simp) }
    _ _ (exists_norm_toHomogeneousBesovSpace_of_bump_le φ').choose_spec
    (exists_norm_toHomogeneousBesovSpace_of_bump_le φ).choose_spec

@[simp]
theorem toDistr_bumpEquiv (φ' : ContDiffBump (0 : E)) (u : HomogeneousBesovSpace F φ s p q) :
    (bumpEquiv F φ φ' s p q u).toDistr = u.toDistr :=
  MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace _

@[simp]
theorem bumpEquiv_symm (φ' : ContDiffBump (0 : E)) :
    (bumpEquiv F φ φ' s p q).symm = bumpEquiv F φ' φ s p q :=
  ContinuousLinearEquiv.ext <| funext fun u ↦
    ext <| (MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace _).trans
      (toDistr_bumpEquiv φ u).symm

end TauCeti.HomogeneousBesovSpace
