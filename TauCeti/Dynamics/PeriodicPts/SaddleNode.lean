/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic

/-!
# The signs of the fixed points at a saddle-node bifurcation

Let `E` be a finite-dimensional real normed space and `φ_τ`, `τ ∈ [0, 1]`, a homotopy of
continuous self-maps of `E`. A *saddle-node bifurcation* on an open set `U ⊆ E`
(`ContinuousMap.Homotopy.IsSaddleNode`) is the situation in which `φ₀` has no fixed point in `U`,
the fixed points of `φ₁` in `U` are two distinct points `p` and `q`, and no fixed point of `φ_τ`
leaves a compact subset of `U` in between. This is how a pair of fixed points is born (or, for the
reversed homotopy, dies) along a generic family of maps, when the derivative at a fixed point
passes through the eigenvalue `1`.

The fixed-point index (`ContinuousMap.fixedPointIndex`) of `φ_τ` on `U` does not depend on `τ`
(`ContinuousMap.fixedPointIndex_eq_of_homotopy`). It vanishes for `φ₀`, which has no fixed point,
and for `φ₁` it is the signed count of the nondegenerate fixed points
(`ContinuousMap.localFixedPointIndex_eq_sign_det`). So the derivatives `P` and `Q` of `φ₁` at `p`
and at `q`, with `1 - P` and `1 - Q` invertible, have opposite signs:

`sign det (1 - Q) = -sign det (1 - P)`

(`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg`). For a periodic orbit of an
area-preserving surface map, `sign det (1 - P)` is the untwisted determinant sign of its orbit
torus, which `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SaddleNode` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsSaddleNode`: a homotopy of self-maps undergoing a saddle-node
  bifurcation on an open set.

## Main results

* `ContinuousMap.Homotopy.IsSaddleNode.setOf_apply_right`: the fixed points of `φ₁` in `U` are
  `p` and `q`.
* `ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg`: the two fixed points born at the
  bifurcation have opposite signs.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Set TopologicalSpace

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)}

/-- A homotopy `H` of continuous self-maps `φ_τ` of `E` undergoes a **saddle-node bifurcation** on
the open set `U`, giving birth to the fixed points `p` and `q` of `φ₁`, when

* the points `(τ, z)` of `[0, 1] × U` with `φ_τ z = z` form a compact set, so that no fixed point
  escapes through the boundary of `U`;
* `φ₀` has no fixed point in `U`;
* the fixed points of `φ₁` in `U` are exactly `p` and `q`, with `p ≠ q`.

Read along the reversed homotopy, this describes the death of a pair of fixed points. -/
structure IsSaddleNode (H : φ₀.Homotopy φ₁) (U : Opens E) (p q : E) : Prop where
  isCompact : IsCompact {x : unitInterval × U | H (x.1, (x.2 : E)) = x.2}
  apply_ne_left : ∀ z ∈ U, φ₀ z ≠ z
  ne : p ≠ q
  setOf_right : {z | z ∈ U ∧ φ₁ z = z} = {p, q}

namespace IsSaddleNode

variable {H : φ₀.Homotopy φ₁} {U : Opens E} {p q : E}

/-- The fixed point `p` lies in `U`. -/
theorem mem_left (hH : H.IsSaddleNode U p q) : p ∈ U :=
  ((Set.ext_iff.1 hH.setOf_right p).2 (by simp)).1

/-- The fixed point `q` lies in `U`. -/
theorem mem_right (hH : H.IsSaddleNode U p q) : q ∈ U :=
  ((Set.ext_iff.1 hH.setOf_right q).2 (by simp)).1

/-- The point `p` is fixed by `φ₁`. -/
theorem apply_left (hH : H.IsSaddleNode U p q) : φ₁ p = p :=
  ((Set.ext_iff.1 hH.setOf_right p).2 (by simp)).2

/-- The point `q` is fixed by `φ₁`. -/
theorem apply_right (hH : H.IsSaddleNode U p q) : φ₁ q = q :=
  ((Set.ext_iff.1 hH.setOf_right q).2 (by simp)).2

/-- The fixed points of `φ₁` in `U`, as a set of points of `U`, are `p` and `q`. -/
theorem setOf_apply_right (hH : H.IsSaddleNode U p q) :
    {z | φ₁.comp U.subtypeVal z = z} =
      {⟨p, hH.mem_left⟩, ⟨q, hH.mem_right⟩} := by
  ext z
  simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_right z

end IsSaddleNode

end Basic

namespace IsSaddleNode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {p q : E}

/-- **The fixed points born at a saddle-node bifurcation have opposite signs**: the derivatives
`P` and `Q` of `φ₁` at its fixed points `p` and `q`, with `1 - P` and `1 - Q` invertible, have
`sign det (1 - Q) = -sign det (1 - P)`. -/
theorem sign_det_one_sub_eq_neg (hH : H.IsSaddleNode U p q) {P Q : E →L[ℝ] E}
    (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q) (hP' : (1 - P).det ≠ 0)
    (hQ' : (1 - Q).det ≠ 0) :
    SignType.sign (1 - Q).det = -SignType.sign (1 - P).det := by
  classical
  let G := H.compContinuousMap U.subtypeVal
  have h := ContinuousMap.fixedPointIndex_eq_of_homotopy G hH.isCompact
  -- At `τ = 1` the fixed points are `p` and `q`.
  have hfin : {z | φ₁.comp U.subtypeVal z = z}.Finite := by
    rw [hH.setOf_apply_right]
    exact Set.toFinite _
  have hs : hfin.toFinset = {⟨p, hH.mem_left⟩, ⟨q, hH.mem_right⟩} := by
    ext z
    rw [Set.Finite.mem_toFinset, hH.setOf_apply_right]
    simp
  -- At `τ = 0` there is no fixed point, so the index vanishes.
  rw [ContinuousMap.fixedPointIndex_eq_zero_of_forall_ne _ fun z ↦ hH.apply_ne_left z z.property,
    ContinuousMap.fixedPointIndex_eq_sum_localFixedPointIndex _ hfin, hs,
    Finset.sum_pair (by simpa [Subtype.ext_iff] using hH.ne),
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) hH.apply_left
      (.of_forall fun _ ↦ by simp) hP hP',
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) hH.apply_right
      (.of_forall fun _ ↦ by simp) hQ hQ'] at h
  -- Signs are determined by their values in `ℤ`.
  exact (by decide : ∀ a b : SignType, (0 : ℤ) = a + b → b = -a) _ _ h

end IsSaddleNode

end ContinuousMap.Homotopy
