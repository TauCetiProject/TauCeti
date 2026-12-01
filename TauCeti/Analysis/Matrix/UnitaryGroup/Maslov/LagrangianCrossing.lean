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

(`Matrix.imInnerSymplecticForm_complexFrame`), their formula for the crossing form in a frame.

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

* `Matrix.complexFrame`: the real linear map `x ↦ X x + i Y x` from `ℝⁿ` to `ℂⁿ`.
* `Matrix.lagrangianCrossingFormComplexFrameIsometryEquiv`: the crossing form of the graph
  `{x + i A x}` relative to `ℝⁿ` is the crossing form of the matrices `A` and `A'`.

## Main results

* `Matrix.imInnerSymplecticForm_complexFrame`: the symplectic form `Im ⟪·, ·⟫` on two vectors
  `X u + i Y u` and `X' u' + i Y' u'`.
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

variable {n : Type*} [Fintype n]

/-- The real linear map `x ↦ X x + i Y x` from `ℝⁿ` to `ℂⁿ` given by two real matrices: a frame
of the real subspace it spans, read in real and imaginary parts. -/
def complexFrame (X Y : Matrix n n ℝ) : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℂ n where
  toFun x := WithLp.toLp 2 fun i ↦ ⟨(X *ᵥ x) i, (Y *ᵥ x) i⟩
  map_add' x y := PiLp.ext fun i ↦ Complex.ext (by simp [mulVec_add]) (by simp [mulVec_add])
  map_smul' c x := PiLp.ext fun i ↦ Complex.ext (by simp [mulVec_smul]) (by simp [mulVec_smul])

/-- The coordinates of `X x + i Y x`. -/
@[simp]
theorem complexFrame_apply (X Y : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    complexFrame X Y x i = ⟨(X *ᵥ x) i, (Y *ᵥ x) i⟩ :=
  (rfl)

/-- **The symplectic form in frames.** For `ω = Im ⟪·, ·⟫` on `ℂⁿ`,
`ω (X u + i Y u, X' u' + i Y' u') = ⟨X u, Y' u'⟩ - ⟨Y u, X' u'⟩`. -/
theorem imInnerSymplecticForm_complexFrame (X Y X' Y' : Matrix n n ℝ) (u u' : n → ℝ) :
    imInnerSymplecticForm (EuclideanSpace ℂ n) (complexFrame X Y u) (complexFrame X' Y' u') =
      X *ᵥ u ⬝ᵥ Y' *ᵥ u' - Y *ᵥ u ⬝ᵥ X' *ᵥ u' := by
  simp only [imInnerSymplecticForm_apply, PiLp.inner_apply, Complex.im_sum, dotProduct,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_im]
  ring

variable [DecidableEq n]

/-- The frame `x ↦ x + i A x` of the graph of `A` sends exactly the kernel of `A` into the real
subspace `ℝⁿ`. -/
theorem comap_complexFrame_one_realSubspace (A : Matrix n n ℝ) :
    (realSubspace n).comap (complexFrame 1 A) = LinearMap.ker A.mulVecLin := by
  ext x
  simp [mem_realSubspace, funext_iff]

/-- **The crossing form of a path of graphs.** For `ω = Im ⟪·, ·⟫` on `ℂⁿ`, the crossing form of
the frame `x ↦ x + i A x` with velocity `x ↦ i A' x`, relative to the real subspace `ℝⁿ`, is the
crossing form `x ↦ x ⬝ᵥ A' x` of `A` and `A'` on the kernel of `A`. -/
def lagrangianCrossingFormComplexFrameIsometryEquiv (A A' : Matrix n n ℝ) :
    ((imInnerSymplecticForm (EuclideanSpace ℂ n)).lagrangianCrossingForm (realSubspace n)
      (complexFrame 1 A) (complexFrame 0 A')).IsometryEquiv (crossingForm A A') where
  toLinearEquiv := LinearEquiv.ofEq _ _ (comap_complexFrame_one_realSubspace A)
  map_app' u := by
    simp only [SymplecticForm.lagrangianCrossingForm_apply, imInnerSymplecticForm_complexFrame]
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
