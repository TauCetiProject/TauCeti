/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Crossing
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Crossing
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Crossing forms of paths of Lagrangian graphs in `ℂⁿ`

On `ℂⁿ` with the symplectic form `Im ⟪·, ·⟫`, a pair of real matrices `X` and `Y` gives the real
linear map `x ↦ X x + i Y x` from `ℝⁿ` (`Matrix.complexFrame X Y`). A path of Lagrangian subspaces
`Λ t` of `ℂⁿ` framed this way, by `Z t = X t + i Y t` with velocity `X' t + i Y' t`, has the
crossing form `TauCeti.SymplecticForm.lagrangianCrossingForm` of Robbin and Salamon

`u ↦ Im ⟪X u + i Y u, X' u + i Y' u⟫ = ⟨X u, Y' u⟩ - ⟨Y u, X' u⟩`

(`Matrix.im_inner_complexFrame`, with `ω = Im ⟪·, ·⟫` unfolded by
`TauCeti.imInnerSymplecticForm_apply`), their formula for the crossing form in a frame.

For the graph `{x + i A x}` of a real matrix `A`, framed by `x ↦ x + i A x` with velocity
`x ↦ i A' x`, the frame sends exactly the kernel of `A` into the real subspace `ℝⁿ`
(`Matrix.comap_complexFrame_one_realSubspace`), and the crossing form relative to `ℝⁿ` is the
form `x ↦ x ⬝ᵥ A' x` on the kernel of `A`, the crossing form `Matrix.crossingForm A A'` of the path
of matrices (`Matrix.lagrangianCrossingFormComplexFrameIsometryEquiv`). So the crossing form
formula for the Maslov index of a path of graphs reads in terms of the crossing forms of the path of
Lagrangian subspaces
(`Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_souriau_eq_cayley`): the
crossing form `ω (Z u, Z' u)`, with the position first, computes the Maslov index
`Matrix.UnitaryGroup.maslovIndex` with its standard sign.

## Main definitions

* `Matrix.lagrangianCrossingFormComplexFrameIsometryEquiv`: the crossing form of the graph
  `{x + i A x}` relative to `ℝⁿ` is the crossing form of the matrices `A` and `A'`.

## Main results

* `Matrix.UnitaryGroup.maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_souriau_eq_cayley`:
  the Maslov index of a path of graphs is the crossing count of the path of Lagrangian subspaces.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Sections 1 and 2 (the crossing form in a frame `X + i Y`, and the Maslov index of a path with
  regular crossings).
-/

public section

noncomputable section

open Set TauCeti
open scoped unitInterval

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The crossing form of a path of graphs.** For `ω = Im ⟪·, ·⟫` on `ℂⁿ`, the crossing form of
the frame `x ↦ x + i A x` with velocity `x ↦ i A' x`, relative to the real subspace `ℝⁿ`, is the
crossing form `x ↦ x ⬝ᵥ A' x` of `A` and `A'` on the kernel of `A`. -/
def lagrangianCrossingFormComplexFrameIsometryEquiv (A A' : Matrix n n ℝ) :
    ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
      (complexFrame 1 A) (complexFrame 0 A')).IsometryEquiv (crossingForm A A') where
  toLinearEquiv := LinearEquiv.ofEq _ _ (comap_complexFrame_one_realSubspace A)
  map_app' u := by
    simp only [SymplecticForm.lagrangianCrossingForm_apply, imInnerSymplecticForm_apply,
      im_inner_complexFrame]
    simp

@[simp]
theorem coe_lagrangianCrossingFormComplexFrameIsometryEquiv_apply (A A' : Matrix n n ℝ)
    (u : (realSubspace n).comap (complexFrame 1 A)) :
    (lagrangianCrossingFormComplexFrameIsometryEquiv A A' u : n → ℝ) = u :=
  (rfl)

/-- The crossing form of the path of graphs relative to `ℝⁿ` and the crossing form of the matrices
have the same signature. -/
theorem sigPos_sub_sigNeg_lagrangianCrossingForm_complexFrame (A A' : Matrix n n ℝ) :
    (sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame 1 A) (complexFrame 0 A')) : ℤ) -
        sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
          (realSubspace n) (complexFrame 1 A) (complexFrame 0 A')) =
      (sigPos (crossingForm A A') : ℤ) - sigNeg (crossingForm A A') := by
  have h : QuadraticMap.Equivalent _ _ := ⟨lagrangianCrossingFormComplexFrameIsometryEquiv A A'⟩
  rw [h.sigPos_eq, h.sigNeg_eq]

namespace UnitaryGroup

/-- **The Maslov index is the crossing count of the path of Lagrangian graphs.** Let `t ↦ A t` be
a path of real symmetric matrices on `[0, 1]`, and `γ` a path of unitary frames of the Lagrangian
graphs `Λ t = {x + i A t x}`, so that the Souriau maps of `γ` are the Cayley transforms of `A`.
Suppose that at every crossing `t ∈ [0, 1]`, where `A t` is singular, `A` has derivative `A' t`
within `[0, 1]`, entry by entry, and the crossing form of `Λ` relative to `ℝⁿ`, read in the frame
`x ↦ x + i A t x` with velocity `x ↦ i A' t x`, is nondegenerate. Then the Maslov index of `γ` is
the sum of the signatures of these crossing forms, the crossings at the endpoints counting one
half. -/
theorem maslovIndex_eq_lagrangianCrossingForm_add_finsum_of_souriau_eq_cayley
    {U V : unitaryGroup n ℂ} (γ : Path U V) {A A' : ℝ → Matrix n n ℝ}
    (hAc : ContinuousOn A (Icc 0 1)) (hA : ∀ t ∈ Icc (0 : ℝ) 1, (A t).IsHermitian)
    (hγ : ∀ t : I, (souriau (γ t) : Matrix n n ℂ) = cayley ((A t).map ((↑) : ℝ → ℂ)))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det = 0 →
      ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' t i j) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det = 0 →
      ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
        (complexFrame 1 (A t)) (complexFrame 0 (A' t))).Nondegenerate) :
    maslovIndex γ =
      (((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame 1 (A 0)) (complexFrame 0 (A' 0))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame 1 (A 0)) (complexFrame 0 (A' 0))) +
        ((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame 1 (A 1)) (complexFrame 0 (A' 1))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame 1 (A 1)) (complexFrame 0 (A' 1)))) : ℤ) : ℝ) / 2 +
      ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
        ((sigPos ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame 1 (A t)) (complexFrame 0 (A' t))) : ℤ) -
          sigNeg ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm
            (realSubspace n) (complexFrame 1 (A t)) (complexFrame 0 (A' t)))) : ℤ) : ℝ) := by
  simp only [sigPos_sub_sigNeg_lagrangianCrossingForm_complexFrame]
  exact maslovIndex_eq_crossingForm_add_finsum_of_souriau_eq_cayley γ hAc hA hγ hd
    fun t ht h ↦ (lagrangianCrossingFormComplexFrameIsometryEquiv _ _).nondegenerate_iff.1
      (hreg t ht h)

end UnitaryGroup

end Matrix
