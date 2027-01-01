/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.TwistedReduction
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.TwistedReduction

/-!
# Reduction to minimal displacement in the Iwahori–Weyl group of GL

An element `g` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n` of `GL_n`, with translation part `a` and
permutation `r`, acts on `ℚ ^ n` by `(g y) (r i) = y i + a (r i)`. This file proves that every
element reduces, by conjugations with simple reflections that do not increase the length, to an
element `g` that moves a point `y` of the closed fundamental alcove `y 0 ≥ y 1 ≥ ⋯ ≥ y 0 - 1` by a
vector `ν` which is invariant under the permutation of `g`. This is the statement
`RootPairing.Base.exists_twistedReduces_root'_eq` for the diagonal root datum, in coordinates. The
values of the roots only show that the permutation changes `ν` by a constant. The constant is `0`,
since a permutation does not change the sum of the coordinates.

## Main results

* `TauCeti.GeneralLinear.exists_twistedReduces_minimalDisplacement`: the reduction in coordinates.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, §2.
-/

public section

open Equiv RootPairing
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- The values of the roots `e_i - e_j` at a point of the rational coroot space are the differences
of the coordinates of a vector. -/
private theorem exists_root'_eq_sub (x : (diagonalRootDatum.{u} n).RationalCorootSpace) :
    ∃ y : Fin n → ℚ, ∀ p : DiagonalRootIndex.{u} n,
      (diagonalRootDatum.{u} n).rationalRootSystem.root' p x = y p.val.1.down - y p.val.2.down := by
  refine ⟨fun i ↦ ((diagonalRootDatum.{u} n).baseChange ℚ).toLinearMap
    (1 ⊗ₜ Finsupp.single (.up i) 1) x, fun p ↦ ?_⟩
  have hroot : ((diagonalRootDatum.{u} n).baseChange ℚ).root p =
      1 ⊗ₜ Finsupp.single p.val.1 1 - 1 ⊗ₜ Finsupp.single p.val.2 1 := by
    simp [diagonalRoot_eq_coordinateRoot, SplitTorus.coordinateRoot_def, TensorProduct.tmul_sub]
  simp [root'_rationalRootSystem_apply, root', hroot]

variable [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]

/-- **Reduction to minimal displacement in coordinates.** Every element `w` of the Iwahori–Weyl
group `ℤ ^ (n + 1) ⋊ S_(n + 1)` of `GL_(n + 1)` reduces, by conjugations with simple reflections
that do not increase the length, to an element `g` that moves a point `y` of the closed fundamental
alcove `y 0 ≥ ⋯ ≥ y n ≥ y 0 - 1` by a vector `ν` which is invariant under the permutation of `g`. -/
theorem exists_twistedReduces_minimalDisplacement
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∃ g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)),
      (MonoidHom.id _).TwistedReduces (diagonalRootBase n).iwahoriWeylLength
        (fun s ↦ Subgroup.inclusion (affineWeylGroup_le_extendedAffineWeylGroup _)
          ((diagonalRootBase n).componentAffineWeylCoxeterSystem.simple s))
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w)
        (diagonalExtendedAffineWeylGroupMulEquiv _ g) ∧
      ∃ y ν : Fin (n + 1) → ℚ, Antitone y ∧ (∀ i j, y i - y j ≤ 1) ∧
        (∀ i, y i + (g.left (g.right i)).toAdd = y (g.right i) + ν i) ∧
        ∀ i, ν (g.right i) = ν i := by
  obtain ⟨g, hg, x, hx₀, hx₁, hx⟩ := (diagonalRootBase n).exists_twistedReduces_root'_eq
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ w)
  obtain ⟨g, rfl⟩ := (diagonalExtendedAffineWeylGroupMulEquiv _).surjective g
  obtain ⟨y, hy⟩ := exists_root'_eq_sub x
  let ν i := y i + (g.left (g.right i)).toAdd - y (g.right i)
  have hroot (a b : Fin (n + 1)) (hab : a ≠ b) (z) : (diagonalRootDatum.{u} (n + 1)).root'
      ⟨(.up (g.right a), .up (g.right b)), by simpa using hab⟩
        ((diagonalExtendedAffineWeylGroupMulEquiv _ g).val z) =
      (diagonalRootDatum.{u} (n + 1)).root' ⟨(.up a, .up b), by simpa using hab⟩ z +
        ((g.left (g.right a)).toAdd - (g.left (g.right b)).toAdd) := by
    simp [diagonalRootDatum_root'_apply]
    ring
  -- The defect of invariance of `ν` is the same in all coordinates.
  have hconst (a b : Fin (n + 1)) : ν (g.right a) - ν a = ν (g.right b) - ν b := by
    rcases eq_or_ne a b with rfl | hab
    · rfl
    have := hx _ _ _ _ _ (hroot _ _ (g.right.injective.ne hab)) (hroot a b hab)
    simp only [hy, Int.cast_sub] at this
    simp only [ν]
    linarith
  have hsum : ∑ i, (ν (g.right i) - ν i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp g.right ν, sub_self]
  refine ⟨g, hg, y, ν, Fin.antitone_iff_succ_le.2 fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := hx₀ (diagonalSimpleRootIndex n i) (by simp)
    rw [hy] at this
    simpa using this
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simpa [hy] using hx₁ ⟨(.up i, .up j), by simpa using hij⟩
  · simp [ν]
  · rw [Finset.sum_congr rfl fun j _ ↦ hconst j i] at hsum
    simpa [sub_eq_zero, Nat.cast_add_one_ne_zero] using hsum

end TauCeti.GeneralLinear
