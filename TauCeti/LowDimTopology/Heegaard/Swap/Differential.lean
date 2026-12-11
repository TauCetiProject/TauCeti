/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.Transpose
public import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
public import TauCeti.LowDimTopology.Heegaard.Swap.Basic
import TauCeti.Algebra.Module.GradedModule.Transpose

/-!
# The chain complexes of the diagram of `-Y`

Exchanging the roles of the `α`- and `β`-curves of a pointed Heegaard diagram of `Y` gives a
diagram of `-Y` (`TauCeti.HeegaardRegionSystem.swap`). It has the same generators, and a domain
connects `x` to `y` in it exactly when it connects `y` to `x` in the original diagram, with the
same Maslov index and the same multiplicities at the basepoints. So the domains counted by the
differentials of the exchanged diagram from `x` to `y` are those counted by the differentials of
the original one from `y` to `x` (`TauCeti.HeegaardRegionSystem.hatDomains_swap`,
`TauCeti.HeegaardRegionSystem.minusDomains_swap`): the matrices of the hat and minus differentials
of the diagram of `-Y` are the transposes of those of the diagram of `Y`. This is the chain-level
form of the duality between the Heegaard Floer homology of `-Y` and the Heegaard Floer cohomology
of `Y` (Ozsváth–Szabó, *Properties and applications*, Proposition 2.5).

Consequences for the combinatorial complexes of `TauCeti.LowDimTopology.Heegaard.HatDifferential`
and `TauCeti.LowDimTopology.Heegaard.MinusDifferential`:

* The hat and minus differentials of the exchanged diagram square to zero exactly when those of
  the original diagram do
  (`TauCeti.HeegaardRegionSystem.hatDifferential_swap_comp_self_eq_zero_iff`,
  `TauCeti.HeegaardRegionSystem.minusDifferential_swap_comp_self_eq_zero_iff`).
* Over the field `𝔽₂` a matrix and its transpose have the same rank
  (`TauCeti.HeegaardRegionSystem.finrank_range_hatDifferential_swap`), so the hat homologies of
  the two diagrams have the same dimension
  (`TauCeti.HeegaardRegionSystem.finrank_hatHomology_swap`), and their stable hat invariants agree
  (`TauCeti.HeegaardRegionSystem.hatStableClass_swap`).
* The Maslov gradings of the exchanged diagram are the negatives of those of the original one
  (`TauCeti.HeegaardRegionSystem.isMaslovGrading_swap_iff`), matching the duality between the
  degree `q` part of the homology of `-Y` and the degree `-q` part of the cohomology of `Y`.
  Degree by degree, the hat homology of the diagram of `-Y` in degree `q` has the dimension of the
  hat homology of the diagram of `Y` in degree `-q`
  (`TauCeti.HeegaardRegionSystem.IsMaslovGrading.finrank_hatHomologyGrading_swap_piece`): the block
  of the hat differential of one diagram between two degrees is the transpose of the block of the
  other between the negated degrees
  (`TauCeti.InternalGrading.finrank_homology_finsupp_piece_neg_eq_of_transpose`).

As throughout these files, the differentials count domains, and `∂ ∘ ∂ = 0` is a hypothesis
wherever a homology is formed.

## Main results

* `TauCeti.HeegaardRegionSystem.hatDomains_swap`,
  `TauCeti.HeegaardRegionSystem.hatCoefficient_swap`: the hat differential of the exchanged
  diagram is the transposed count.
* `TauCeti.HeegaardRegionSystem.minusDomains_swap`,
  `TauCeti.HeegaardRegionSystem.minusCoefficient_swap`: the same for the minus differential.
* `TauCeti.HeegaardRegionSystem.hatDifferential_swap_comp_self_eq_zero_iff`,
  `TauCeti.HeegaardRegionSystem.minusDifferential_swap_comp_self_eq_zero_iff`: the differentials of
  the two diagrams square to zero together.
* `TauCeti.HeegaardRegionSystem.finrank_range_hatDifferential_swap`: the hat differentials of the
  two diagrams have the same rank.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomology_swap`: the hat homologies of the two diagrams
  have the same dimension.
* `TauCeti.HeegaardRegionSystem.hatStableClass_swap`: the two diagrams have the same stable hat
  invariant.
* `TauCeti.HeegaardRegionSystem.isMaslovGrading_swap_iff`: the Maslov gradings of the exchanged
  diagram are the negated Maslov gradings of the original one.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.finrank_hatHomologyGrading_swap_piece`: the hat
  homology of the exchanged diagram in degree `q` has the dimension of the hat homology of the
  original diagram in degree `-q`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 and Proposition 2.5 (the diagram
  `(Σ, β, α, z)` of `-Y` and the duality between the homology of `-Y` and the cohomology of `Y`).
-/

public section

open Module Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-! ### The hat differential -/

section Hat

/-- **The hat domains of the exchanged diagram.** The domains counted by the hat differential of
the exchanged diagram from `x` to `y` are those counted by the hat differential of the original
diagram from `y` to `x`. -/
@[simp]
theorem hatDomains_swap (χ : Region → ℤ) (x y : H.Generator) :
    H.swap.hatDomains χ (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) = H.hatDomains χ y x := by
  ext D
  simp only [mem_hatDomains_iff, isDomainBetween_swap, swap_basepoint, maslovIndex_swap]
  rw [H.maslovIndex_comm χ x y]

/-- **The hat differential of the exchanged diagram is the transposed count**: its coefficient
from `x` to `y` is the coefficient of the original diagram from `y` to `x`. -/
@[simp]
theorem hatCoefficient_swap (χ : Region → ℤ) (x y : H.Generator) :
    H.swap.hatCoefficient χ (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) =
      H.hatCoefficient χ y x := by
  rw [hatCoefficient_def, hatCoefficient_def, hatDomains_swap]

/-- The coefficient of the hat differential of the exchanged diagram between any two of its
generators, read in the original diagram. -/
theorem hatCoefficient_swap_eq (χ : Region → ℤ) (x' y' : H.swap.Generator) :
    H.swap.hatCoefficient χ x' y' =
      H.hatCoefficient χ (H.swapGeneratorEquiv.symm y') (H.swapGeneratorEquiv.symm x') := by
  simpa using hatCoefficient_swap χ (H.swapGeneratorEquiv.symm x') (H.swapGeneratorEquiv.symm y')

/-- The hat differential of the exchanged diagram squares to zero exactly when that of the
original diagram does: its square is the transpose of the original square. -/
theorem hatDifferential_swap_comp_self_eq_zero_iff (χ : Region → ℤ) :
    H.swap.hatDifferential χ ∘ₗ H.swap.hatDifferential χ = 0 ↔
      H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 := by
  rw [hatDifferential_def, hatDifferential_def]
  exact Finsupp.linearCombination_equivFunOnFinite_symm_comp_self_eq_zero_iff_of_transpose
    H.swapGeneratorEquiv.symm fun x' y' => hatCoefficient_swap_eq χ y' x'

/-- The hat differentials of the exchanged and of the original diagram have ranges of the same
dimension over `𝔽₂`, since the matrix of one is the transpose of the matrix of the other. -/
theorem finrank_range_hatDifferential_swap (χ : Region → ℤ) :
    finrank (ZMod 2) (LinearMap.range (H.swap.hatDifferential χ)) =
      finrank (ZMod 2) (LinearMap.range (H.hatDifferential χ)) := by
  rw [hatDifferential_def, hatDifferential_def]
  exact Finsupp.finrank_range_linearCombination_equivFunOnFinite_symm_eq_of_transpose
    H.swapGeneratorEquiv.symm H.swapGeneratorEquiv.symm fun x' y' => hatCoefficient_swap_eq χ y' x'

/-- **The hat homology of the diagram of `-Y`.** When the hat differential squares to zero, the
hat homologies of the exchanged and of the original diagram have the same dimension over `𝔽₂`:
both are the number of generators minus twice the rank of the differential. -/
theorem finrank_hatHomology_swap {χ : Region → ℤ}
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    finrank (ZMod 2)
        (H.swap.hatHomology χ ((hatDifferential_swap_comp_self_eq_zero_iff χ).mpr hd)) =
      finrank (ZMod 2) (H.hatHomology χ hd) := by
  have hd' := (hatDifferential_swap_comp_self_eq_zero_iff χ).mpr hd
  have h : finrank (ZMod 2) (H.hatHomology χ hd) +
      2 * finrank (ZMod 2) (LinearMap.range (H.hatDifferential χ)) =
        finrank (ZMod 2) (H.Generator →₀ ZMod 2) :=
    LinearMap.finrank_homology_add_two_mul_finrank_range _ hd
  have h' : finrank (ZMod 2) (H.swap.hatHomology χ hd') +
      2 * finrank (ZMod 2) (LinearMap.range (H.swap.hatDifferential χ)) =
        finrank (ZMod 2) (H.swap.Generator →₀ ZMod 2) :=
    LinearMap.finrank_homology_add_two_mul_finrank_range _ hd'
  rw [finrank_range_hatDifferential_swap, (Finsupp.domLCongr H.swapGeneratorEquiv.symm).finrank_eq]
    at h'
  omega

/-- **The stable hat invariant of the diagram of `-Y`** is that of the diagram of `Y`: the hat
homologies have the same dimension, and the basepoints are the same. -/
theorem hatStableClass_swap [Fintype Basepoint] {χ : Region → ℤ}
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    H.swap.hatStableClass χ ((hatDifferential_swap_comp_self_eq_zero_iff χ).mpr hd) =
      H.hatStableClass χ hd := by
  rw [hatStableClass_def, hatStableClass_def, stableClass_def, stableClass_def,
    finrank_hatHomology_swap]

end Hat

/-! ### The minus differential -/

section Minus

/-- **The minus domains of the exchanged diagram.** The domains counted by the minus differential
of the exchanged diagram from `x` to `y` are those counted by the minus differential of the
original diagram from `y` to `x`. -/
@[simp]
theorem minusDomains_swap (χ : Region → ℤ) (x y : H.Generator) :
    H.swap.minusDomains χ (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) =
      H.minusDomains χ y x := by
  ext D
  simp only [mem_minusDomains_iff, isDomainBetween_swap, maslovIndex_swap]
  rw [H.maslovIndex_comm χ x y]

variable [Fintype Basepoint]

/-- **The minus differential of the exchanged diagram is the transposed count**: its coefficient
from `x` to `y` is the coefficient of the original diagram from `y` to `x`, the counted domains
having the same multiplicities at the basepoints. -/
@[simp]
theorem minusCoefficient_swap (χ : Region → ℤ) (x y : H.Generator) :
    H.swap.minusCoefficient χ (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) =
      H.minusCoefficient χ y x := by
  rw [minusCoefficient_def, minusCoefficient_def, minusDomains_swap, swap_basepoint]

/-- The coefficient of the minus differential of the exchanged diagram between any two of its
generators, read in the original diagram. -/
theorem minusCoefficient_swap_eq (χ : Region → ℤ) (x' y' : H.swap.Generator) :
    H.swap.minusCoefficient χ x' y' =
      H.minusCoefficient χ (H.swapGeneratorEquiv.symm y') (H.swapGeneratorEquiv.symm x') := by
  simpa using
    minusCoefficient_swap χ (H.swapGeneratorEquiv.symm x') (H.swapGeneratorEquiv.symm y')

/-- The minus differential of the exchanged diagram squares to zero exactly when that of the
original diagram does: its square is the transpose of the original square. -/
theorem minusDifferential_swap_comp_self_eq_zero_iff (χ : Region → ℤ) :
    H.swap.minusDifferential χ ∘ₗ H.swap.minusDifferential χ = 0 ↔
      H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0 := by
  rw [minusDifferential_def, minusDifferential_def]
  exact Finsupp.linearCombination_equivFunOnFinite_symm_comp_self_eq_zero_iff_of_transpose
    H.swapGeneratorEquiv.symm fun x' y' => minusCoefficient_swap_eq χ y' x'

end Minus

/-! ### Maslov gradings -/

section Grading

variable [Fintype Basepoint]

/-- **The Maslov gradings of the diagram of `-Y`** are the negated Maslov gradings of the diagram
of `Y`: a domain from `x` to `y` in the exchanged diagram is a domain from `y` to `x` in the
original one, with the same Maslov index and the same multiplicities at the basepoints. -/
theorem isMaslovGrading_swap_iff {χ : Region → ℤ} {gr : H.Generator → ℚ} :
    H.swap.IsMaslovGrading χ (fun x' => -gr (H.swapGeneratorEquiv.symm x')) ↔
      H.IsMaslovGrading χ gr := by
  refine ⟨fun h => ⟨fun {x y D} hD => ?_⟩, fun h => ⟨fun {x' y' D} hD => ?_⟩⟩
  · have := h.sub_eq ((isDomainBetween_swap (H := H)).mpr hD)
    simp only [Equiv.symm_apply_apply, maslovIndex_swap, swap_basepoint,
      H.maslovIndex_comm χ y x] at this
    linarith
  · obtain ⟨x, rfl⟩ := H.swapGeneratorEquiv.surjective x'
    obtain ⟨y, rfl⟩ := H.swapGeneratorEquiv.surjective y'
    have := h.sub_eq ((isDomainBetween_swap (H := H)).mp hD)
    simp only [Equiv.symm_apply_apply, maslovIndex_swap, swap_basepoint]
    rw [H.maslovIndex_comm χ y x] at this
    linarith

/-- **The graded hat homology of the diagram of `-Y`.** For a Maslov grading `gr` of the diagram
of `Y` whose hat differential squares to zero, grade the diagram of `-Y` by the negated grading
(`TauCeti.HeegaardRegionSystem.isMaslovGrading_swap_iff`). Its hat homology in degree `q` has the
dimension over `𝔽₂` of the hat homology of the diagram of `Y` in degree `-q`: the hat differential
of the diagram of `-Y` is the transpose of that of `Y`, and the block of one between two degrees is
the transpose of the block of the other between the negated degrees. -/
theorem IsMaslovGrading.finrank_hatHomologyGrading_swap_piece {χ : Region → ℤ}
    {gr : H.Generator → ℚ} (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ) :
    finrank (ZMod 2) (((isMaslovGrading_swap_iff.mpr h).hatHomologyGrading
        ((hatDifferential_swap_comp_self_eq_zero_iff χ).mpr hd)).piece q) =
      finrank (ZMod 2) ((h.hatHomologyGrading hd).piece (-q)) := by
  rw [hatHomologyGrading_def, hatHomologyGrading_def]
  exact InternalGrading.finrank_homology_finsupp_piece_neg_eq_of_transpose
    H.swapGeneratorEquiv.symm h.isHomogeneous_hatDifferential hd (fun x' y' => by
      rw [hatDifferential_single_apply, hatDifferential_single_apply, hatCoefficient_swap_eq]) _ q

end Grading

end HeegaardRegionSystem

end TauCeti
