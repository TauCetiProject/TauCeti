/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The signs of the fixed points at a saddle-node bifurcation

Let `E` be a finite-dimensional real normed space and `φ_τ`, `τ ∈ [0, 1]`, a homotopy of
continuous self-maps of `E`. A *saddle-node bifurcation* on an open set `U ⊆ E`
(`ContinuousMap.Homotopy.IsSaddleNode`) is the situation in which `φ₀` has no fixed point in `U`,
while the fixed points of `φ₁` in `U` are exactly two distinct points `p` and `q`, and no fixed
point of `φ_τ` leaves a compact subset of `U` in between. This is how a pair of fixed points is
born along a generic family of maps, as a derivative passes through the eigenvalue `1` (or, read
backwards, how a pair dies).

The fixed-point index (`ContinuousMap.fixedPointIndex`) of `φ_τ` on `U` does not depend on `τ`
(`ContinuousMap.fixedPointIndex_eq_of_homotopy`). It vanishes at `τ = 0`, where there is no fixed
point, and at `τ = 1` it is the signed count of the nondegenerate fixed points
(`ContinuousMap.localFixedPointIndex_eq_sign_det`). So the derivatives `P` and `Q` of `φ₁` at `p`
and `q`, with `1 - P` and `1 - Q` invertible, satisfy

`sign det (1 - Q) = -sign det (1 - P)`

(`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg`): the two fixed points are born
with opposite signs. For an area-preserving map of a surface, one of them is elliptic or negative
hyperbolic and the other positive hyperbolic. These are the untwisted signs of the two orbit tori
born at a saddle-node bifurcation, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SaddleNode` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsSaddleNode`: a homotopy of self-maps undergoing a saddle-node
  bifurcation on an open set.

## Main results

* `ContinuousMap.Homotopy.IsSaddleNode.fixedPointIndex_right_eq_zero`: the fixed-point index of
  `φ₁` on `U` is zero.
* `ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg`: the two fixed points born at a
  saddle-node bifurcation have opposite signs.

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

/-- A homotopy `H` of continuous self-maps `φ_τ` of `E` undergoes a **saddle-node bifurcation**
on the open set `U`, giving birth to the fixed points `p` and `q` of `φ₁`, when

* the points `(τ, z)` of `[0, 1] × U` with `φ_τ z = z` form a compact set, so that no fixed point
  escapes through the boundary of `U`;
* `φ₀` has no fixed point in `U`;
* the fixed points of `φ₁` in `U` are exactly `p` and `q`, and `p ≠ q`. -/
structure IsSaddleNode (H : φ₀.Homotopy φ₁) (U : Opens E) (p q : E) : Prop where
  isCompact : IsCompact {p : unitInterval × U | H (p.1, (p.2 : E)) = p.2}
  setOf_left : {z | z ∈ U ∧ φ₀ z = z} = ∅
  setOf_right : {z | z ∈ U ∧ φ₁ z = z} = {p, q}
  ne : p ≠ q

namespace IsSaddleNode

variable {H : φ₀.Homotopy φ₁} {U : Opens E} {p q : E}

/-- The fixed point `p` lies in `U` and is fixed by `φ₁`. -/
theorem mem_and_apply_right_fst (hH : H.IsSaddleNode U p q) : p ∈ U ∧ φ₁ p = p :=
  (Set.ext_iff.1 hH.setOf_right p).2 (by simp)

/-- The fixed point `q` lies in `U` and is fixed by `φ₁`. -/
theorem mem_and_apply_right_snd (hH : H.IsSaddleNode U p q) : q ∈ U ∧ φ₁ q = q :=
  (Set.ext_iff.1 hH.setOf_right q).2 (by simp)

/-- No point of `U` is fixed by `φ₀`. -/
theorem apply_left_ne (hH : H.IsSaddleNode U p q) {z : E} (hz : z ∈ U) : φ₀ z ≠ z :=
  fun h ↦ (Set.ext_iff.1 hH.setOf_left z).1 ⟨hz, h⟩

end IsSaddleNode

end Basic

namespace IsSaddleNode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {p q : E}

/-- The fixed-point index of `φ₁` on `U` is zero, the index of `φ₀`, which has no fixed point
there. -/
theorem fixedPointIndex_right_eq_zero (hH : H.IsSaddleNode U p q) :
    (φ₁.comp U.subtypeVal).fixedPointIndex = 0 := by
  rw [← ContinuousMap.fixedPointIndex_eq_of_homotopy (H.compContinuousMap U.subtypeVal)
    hH.isCompact]
  exact ContinuousMap.fixedPointIndex_eq_zero_of_forall_ne _ fun z ↦ hH.apply_left_ne z.property

/-- **The fixed points born at a saddle-node bifurcation have opposite signs**: the derivatives
`P` and `Q` of `φ₁` at its fixed points `p` and `q`, with `1 - P` and `1 - Q` invertible, have
`sign det (1 - Q) = -sign det (1 - P)`. -/
theorem sign_det_one_sub_eq_neg (hH : H.IsSaddleNode U p q) {P Q : E →L[ℝ] E}
    (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q) (hP' : (1 - P).det ≠ 0)
    (hQ' : (1 - Q).det ≠ 0) :
    SignType.sign (1 - Q).det = -SignType.sign (1 - P).det := by
  classical
  obtain ⟨hpU, hp⟩ := hH.mem_and_apply_right_fst
  obtain ⟨hqU, hq⟩ := hH.mem_and_apply_right_snd
  have h := hH.fixedPointIndex_right_eq_zero
  -- The fixed points of `φ₁` in `U` are `p` and `q`.
  have h₁ : {z | φ₁.comp U.subtypeVal z = z} = ↑({⟨p, hpU⟩, ⟨q, hqU⟩} : Finset U) := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_right z
  rw [ContinuousMap.fixedPointIndex_eq_sum_localFixedPointIndex _ (h₁ ▸ Finset.finite_toSet _)]
    at h
  simp only [h₁, Finset.finite_toSet_toFinset] at h
  rw [Finset.sum_pair (by simpa [Subtype.ext_iff] using hH.ne),
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) hp (.of_forall fun _ ↦ by simp) hP
      hP',
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) hq (.of_forall fun _ ↦ by simp) hQ
      hQ'] at h
  -- Signs are determined by their values in `ℤ`.
  exact (by decide : ∀ a b : SignType, (a : ℤ) + b = 0 → b = -a) _ _ h

end IsSaddleNode

end ContinuousMap.Homotopy
