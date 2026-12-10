/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Logic.Function.Iterate
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

/-!
# The signs of the fixed points at a period doubling

Let `E` be a finite-dimensional real normed space and `φ_τ`, `τ ∈ [0, 1]`, a homotopy of
continuous self-maps of `E`. A *period doubling* on an open set `U ⊆ E`
(`ContinuousMap.Homotopy.IsPeriodDoubling`) is the situation in which a fixed point `p₀` of `φ₀`
is the only point of `U` fixed by `φ₀²`, while the points of `U` fixed by `φ₁²` are a fixed point
`p₁` of `φ₁` together with an orbit `{q, φ₁ q}` of least period two, and no fixed point of `φ_τ²`
leaves a compact subset of `U` in between. This is how a periodic orbit of period two is born
from a fixed point (or, read backwards, dies into it) along a generic family of maps.

This file determines the signs `sign det (1 - D)` of the nondegenerate fixed points involved,
for derivatives `P₀` of `φ₀` at `p₀`, `P₁` of `φ₁` at `p₁`, and `A`, `B` of `φ₁` at `q` and at
`φ₁ q`, so that `B ∘ A` is the derivative of `φ₁²` at `q`. The fixed-point index
(`ContinuousMap.fixedPointIndex`) of `φ_τ²` on `U` does not depend on `τ`
(`ContinuousMap.fixedPointIndex_eq_of_homotopy`), and it is the signed count of the nondegenerate
fixed points (`ContinuousMap.fixedPointIndex_eq_sum_sign_det`). Both points of the new orbit
contribute the same sign, since `det (1 - A B) = det (1 - B A)`. So

`sign det (1 - P₀²) = sign det (1 - P₁²) + 2 sign det (1 - B A)`

(`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_eq_add_two_mul`). The same
argument for `φ_τ` itself, whose only fixed points in `U` are `p₀` and `p₁`, gives
`sign det (1 - P₀) = sign det (1 - P₁)`
(`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_eq`). Since
`det (1 - P²) = det (1 - P) det (1 + P)` (`ContinuousLinearMap.det_one_sub_comp_self`) and every
sign here is `±1`, the two identities force

* `sign det (1 + P₁) = -sign det (1 + P₀)`: the fixed point passes through an eigenvalue `-1`
  (`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_add_eq_neg`);
* `sign det (1 - B A) = sign det (1 - P₀²)`: the orbit of period two has the sign that the fixed
  point traversed twice had before the bifurcation
  (`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_eq`).

The second iterates do not see the sign of `det (1 + B A)`. The fourth iterates do, when the
points `(τ, z)` of `[0, 1] × U` with `φ_τ⁴ z = z` form a compact set and, at `τ = 0` and `τ = 1`,
every point of `U` fixed by `φ_τ⁴` is fixed by `φ_τ²`. These conditions hold, for instance, when
no point of `U` has least period four along the homotopy, but they only constrain the endpoints
and compactness. At a nondegenerate fixed point `x` of `φ²` with derivative `X`, the fourth iterate
has `det (1 - X²) = det (1 - X) det (1 + X)`, and `det (1 + X) ≥ 0` when `X = Y²`
(`ContinuousLinearMap.det_one_add_comp_self_nonneg`). So the index
identity of the fourth iterates
(`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_comp_comp_self_eq_add_two_mul`)
is that of the second iterates with `sign det (1 - B A)` replaced by
`sign det (1 - B A) sign det (1 + B A)`. Comparing the two gives

* `det (1 + B A) > 0` (`ContinuousMap.Homotopy.IsPeriodDoubling.det_one_add_comp_pos`).

For a periodic orbit of an area-preserving surface map these are the changes of the four-twist
labels of its orbit torus in a period doubling, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodDoubling` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsPeriodDoubling`: a homotopy of self-maps undergoing a period doubling
  on an open set.

## Main results

* `ContinuousMap.Homotopy.IsPeriodDoubling.setOf_apply_left`,
  `ContinuousMap.Homotopy.IsPeriodDoubling.setOf_apply_right`: the fixed points of `φ₀` and `φ₁`
  in `U` are `p₀` and `p₁`.
* `ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_eq_add_two_mul`: the index
  identity for the second iterates.
* `ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_eq`: the fixed point keeps the sign
  of `det (1 - P)`.
* `ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_add_eq_neg`: it reverses the sign of
  `det (1 + P)`.
* `ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_eq`: the sign of the new orbit
  of period two.
* `ContinuousMap.Homotopy.IsPeriodDoubling.`
  `sign_det_one_sub_comp_self_comp_comp_self_eq_add_two_mul`: the index identity for the fourth
  iterates, when their fixed points form a compact set and, at the endpoints, are fixed by the
  second iterates.
* `ContinuousMap.Homotopy.IsPeriodDoubling.det_one_add_comp_pos`: the new orbit of period two has
  `det (1 + B A) > 0`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Set TopologicalSpace

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)}

/-- A homotopy `H` of continuous self-maps `φ_τ` of `E` undergoes a **period doubling** on the open
set `U`, from the fixed point `p₀` of `φ₀` to the fixed point `p₁` of `φ₁` and the orbit
`{q, φ₁ q}` of least period two of `φ₁`, when

* the points `(τ, z)` of `[0, 1] × U` with `φ_τ (φ_τ z) = z` form a compact set, so that no fixed
  point of a second iterate escapes through the boundary of `U`;
* `p₀` is the only point of `U` fixed by `φ₀²`, and it is fixed by `φ₀`;
* the points of `U` fixed by `φ₁²` are exactly `p₁`, fixed by `φ₁`, and `q` and `φ₁ q`, with
  `φ₁ q ≠ q`. -/
structure IsPeriodDoubling (H : φ₀.Homotopy φ₁) (U : Opens E) (p₀ p₁ q : E) : Prop where
  isCompact : IsCompact {p : unitInterval × U | H (p.1, H (p.1, (p.2 : E))) = p.2}
  apply_left : φ₀ p₀ = p₀
  apply_right : φ₁ p₁ = p₁
  apply_ne : φ₁ q ≠ q
  setOf_left : {z | z ∈ U ∧ φ₀ (φ₀ z) = z} = {p₀}
  setOf_right : {z | z ∈ U ∧ φ₁ (φ₁ z) = z} = {p₁, q, φ₁ q}

namespace IsPeriodDoubling

variable {H : φ₀.Homotopy φ₁} {U : Opens E} {p₀ p₁ q : E}

/-- The fixed point `p₀` lies in `U`. -/
theorem mem_left (hH : H.IsPeriodDoubling U p₀ p₁ q) : p₀ ∈ U :=
  ((Set.ext_iff.1 hH.setOf_left p₀).2 rfl).1

/-- The fixed point `p₁` lies in `U`. -/
theorem mem_right (hH : H.IsPeriodDoubling U p₀ p₁ q) : p₁ ∈ U :=
  ((Set.ext_iff.1 hH.setOf_right p₁).2 (by simp)).1

/-- The orbit `{q, φ₁ q}` of period two lies in `U`. -/
theorem mem_orbit (hH : H.IsPeriodDoubling U p₀ p₁ q) : q ∈ U ∧ φ₁ q ∈ U :=
  ⟨((Set.ext_iff.1 hH.setOf_right q).2 (by simp)).1,
    ((Set.ext_iff.1 hH.setOf_right (φ₁ q)).2 (by simp)).1⟩

/-- The orbit `{q, φ₁ q}` has period two. -/
theorem apply_apply (hH : H.IsPeriodDoubling U p₀ p₁ q) : φ₁ (φ₁ q) = q :=
  ((Set.ext_iff.1 hH.setOf_right q).2 (by simp)).2

/-- The fixed point `p₁` is not on the orbit of period two. -/
theorem ne_and_ne (hH : H.IsPeriodDoubling U p₀ p₁ q) : p₁ ≠ q ∧ p₁ ≠ φ₁ q := by
  refine ⟨fun h ↦ hH.apply_ne (h ▸ hH.apply_right), fun h ↦ hH.apply_ne ?_⟩
  -- If `p₁ = φ₁ q`, then `φ₁ q = p₁ = φ₁ p₁ = φ₁ (φ₁ q) = q`.
  calc φ₁ q = φ₁ p₁ := by rw [← h, hH.apply_right]
    _ = q := by rw [h, hH.apply_apply]

/-- The only point of `U` fixed by `φ₀` is `p₀`. -/
theorem setOf_apply_left (hH : H.IsPeriodDoubling U p₀ p₁ q) :
    {z | z ∈ U ∧ φ₀ z = z} = {p₀} :=
  Function.setOf_mem_and_apply_eq_of_iterate (n := 2) hH.setOf_left hH.apply_left

/-- The only point of `U` fixed by `φ₁` is `p₁`: the points `q` and `φ₁ q` of the orbit of period
two are not fixed. -/
theorem setOf_apply_right (hH : H.IsPeriodDoubling U p₀ p₁ q) :
    {z | z ∈ U ∧ φ₁ z = z} = {p₁} := by
  ext z
  refine ⟨fun ⟨hzU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · -- A fixed point of `φ₁` is a fixed point of `φ₁²`, so it is `p₁`, `q` or `φ₁ q`.
    have hz' : z ∈ {z | z ∈ U ∧ φ₁ (φ₁ z) = z} := ⟨hzU, by rw [hz, hz]⟩
    rw [hH.setOf_right] at hz'
    rcases hz' with h | h | h
    · exact h
    · exact absurd (h ▸ hz) hH.apply_ne
    · rw [Set.mem_singleton_iff] at h
      rw [h, hH.apply_apply] at hz
      exact absurd hz.symm hH.apply_ne
  · rw [Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hH.mem_right, hH.apply_right⟩

end IsPeriodDoubling

end Basic

namespace IsPeriodDoubling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {p₀ p₁ q : E}

/-- The sign arithmetic of a period doubling: if `a b = a b' + 2 c` for nonzero signs, then
`b' = -b` and `c = a b`. -/
private theorem signType_aux : ∀ a b b' c : SignType, a ≠ 0 → b ≠ 0 → b' ≠ 0 → c ≠ 0 →
    ((a * b : SignType) : ℤ) = ((a * b' : SignType) : ℤ) + 2 * (c : ℤ) → b' = -b ∧ c = a * b := by
  intro a b b' c
  cases a <;> cases b <;> cases b' <;> cases c <;> decide

/-- **The index identity at a period doubling.** The signs of the fixed points of the second
iterates satisfy `sign det (1 - P₀²) = sign det (1 - P₁²) + 2 sign det (1 - B A)`, where `P₀` and
`P₁` are the derivatives of `φ₀` and `φ₁` at their fixed points `p₀` and `p₁`, and `A` and `B` the
derivatives of `φ₁` at the points `q` and `φ₁ q` of the orbit of period two, all nondegenerate. -/
theorem sign_det_one_sub_comp_self_eq_add_two_mul (hH : H.IsPeriodDoubling U p₀ p₁ q)
    {P₀ P₁ A B : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hA : HasFDerivAt φ₁ A q) (hB : HasFDerivAt φ₁ B (φ₁ q)) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hBA : (1 - B ∘L A).det ≠ 0) :
    (SignType.sign (1 - P₀ ∘L P₀).det : ℤ) =
      SignType.sign (1 - P₁ ∘L P₁).det + 2 * SignType.sign (1 - B ∘L A).det := by
  classical
  obtain ⟨hqU, hφqU⟩ := hH.mem_orbit
  obtain ⟨hp₁q, hp₁φq⟩ := hH.ne_and_ne
  let G := (H.comp H).compContinuousMap U.subtypeVal
  have hG := ContinuousMap.fixedPointIndex_eq_of_homotopy G hH.isCompact
  -- At `τ = 0` the only fixed point is `p₀`.
  have h₀ : {z | (φ₀.comp φ₀).comp U.subtypeVal z = z} = {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_left z
  -- At `τ = 1` the fixed points are `p₁`, `q` and `φ₁ q`.
  have h₁ : {z | (φ₁.comp φ₁).comp U.subtypeVal z = z} =
      ↑({⟨p₁, hH.mem_right⟩, ⟨q, hqU⟩, ⟨φ₁ q, hφqU⟩} : Finset U) := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_right z
  rw [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₀,
    ContinuousMap.fixedPointIndex_eq_sum_localFixedPointIndex _ (h₁ ▸ Finset.finite_toSet _)] at hG
  simp only [h₁, Finset.finite_toSet_toFinset] at hG
  rw [Finset.sum_insert (by simp [Subtype.ext_iff, hp₁q, hp₁φq]),
    Finset.sum_pair (by simpa [Subtype.ext_iff] using hH.apply_ne.symm)] at hG
  -- The local indices, by the chain rule at each fixed point.
  have hBA' : (1 - A ∘L B).det ≠ 0 := by rwa [ContinuousLinearMap.det_one_sub_comp_comm]
  rw [localFixedPointIndex_comp_self_eq_sign_det (x := ⟨p₀, _⟩) hH.apply_left hH.apply_left hP₀
      (hH.apply_left.symm ▸ hP₀) hP₀',
    localFixedPointIndex_comp_self_eq_sign_det (x := ⟨p₁, _⟩) hH.apply_right hH.apply_right hP₁
      (hH.apply_right.symm ▸ hP₁) hP₁',
    localFixedPointIndex_comp_self_eq_sign_det (x := ⟨q, _⟩) rfl hH.apply_apply hA hB hBA,
    localFixedPointIndex_comp_self_eq_sign_det (x := ⟨φ₁ q, _⟩) hH.apply_apply rfl hB
      (hH.apply_apply.symm ▸ hA) hBA', ContinuousLinearMap.det_one_sub_comp_comm A B] at hG
  rw [hG]
  ring

/-- **The fixed point keeps the sign of `det (1 - P)`** at a period doubling: the derivatives `P₀`
and `P₁` of `φ₀` and `φ₁` at their fixed points `p₀` and `p₁`, with `1 - P₀` and `1 - P₁`
invertible, have `sign det (1 - P₁) = sign det (1 - P₀)`. -/
theorem sign_det_one_sub_eq (hH : H.IsPeriodDoubling U p₀ p₁ q) {P₀ P₁ : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀).det ≠ 0)
    (hP₁' : (1 - P₁).det ≠ 0) :
    SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det :=
  -- A fixed point of `φ_τ` is a fixed point of `φ_τ²`.
  H.sign_det_one_sub_eq_of_isCompact hH.isCompact
    (fun _ hp ↦ by rw [Set.mem_ofPred_eq, hp, hp])
    hH.setOf_apply_left hH.setOf_apply_right hP₀ hP₁ hP₀' hP₁'

/-- The signs of `det (1 - P₁)`, `det (1 + P₁)` and `det (1 - B A)` from those at `τ = 0`. -/
private theorem sign_det_aux (hH : H.IsPeriodDoubling U p₀ p₁ q) {P₀ P₁ A B : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hA : HasFDerivAt φ₁ A q)
    (hB : HasFDerivAt φ₁ B (φ₁ q)) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hBA : (1 - B ∘L A).det ≠ 0) :
    SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det ∧
      SignType.sign (1 - B ∘L A).det =
        SignType.sign (1 - P₀).det * SignType.sign (1 + P₀).det := by
  have h := hH.sign_det_one_sub_comp_self_eq_add_two_mul hP₀ hP₁ hA hB hP₀' hP₁' hBA
  have ha := hH.sign_det_one_sub_eq hP₀ hP₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
  simp only [ContinuousLinearMap.det_one_sub_comp_self, sign_mul, ha] at h
  exact signType_aux _ _ _ _
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀'))
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hP₀'))
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hP₁'))
    (sign_ne_zero.2 hBA) h

/-- **The fixed point passes through an eigenvalue `-1`** at a period doubling: with the
derivatives of `ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_eq_add_two_mul`,
`sign det (1 + P₁) = -sign det (1 + P₀)`. -/
theorem sign_det_one_add_eq_neg (hH : H.IsPeriodDoubling U p₀ p₁ q) {P₀ P₁ A B : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hA : HasFDerivAt φ₁ A q)
    (hB : HasFDerivAt φ₁ B (φ₁ q)) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hBA : (1 - B ∘L A).det ≠ 0) :
    SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det :=
  (hH.sign_det_aux hP₀ hP₁ hA hB hP₀' hP₁' hBA).1

/-- **The sign of the orbit of period two** born at a period doubling: with the derivatives of
`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_eq_add_two_mul`, the derivative
`B A` of `φ₁²` at `q` has `sign det (1 - B A) = sign det (1 - P₀²)`, the sign of the fixed point
`p₀` of `φ₀²`. -/
theorem sign_det_one_sub_comp_eq (hH : H.IsPeriodDoubling U p₀ p₁ q) {P₀ P₁ A B : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hA : HasFDerivAt φ₁ A q)
    (hB : HasFDerivAt φ₁ B (φ₁ q)) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hBA : (1 - B ∘L A).det ≠ 0) :
    SignType.sign (1 - B ∘L A).det = SignType.sign (1 - P₀ ∘L P₀).det := by
  rw [ContinuousLinearMap.det_one_sub_comp_self, sign_mul]
  exact (hH.sign_det_aux hP₀ hP₁ hA hB hP₀' hP₁' hBA).2

/-- At `τ = 0`, the fourth iterate of a period doubling, when no point of `U` has least period
four for `φ₀`, has the index `sign det (1 - P₀⁴)` on `U`. -/
private theorem fixedPointIndex_left_comp_comp (hH : H.IsPeriodDoubling U p₀ p₁ q)
    (h₀ : ∀ z ∈ U, φ₀ (φ₀ (φ₀ (φ₀ z))) = z → φ₀ (φ₀ z) = z) {P₀ : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₀' : (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det ≠ 0) :
    (((φ₀.comp φ₀).comp (φ₀.comp φ₀)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det := by
  -- The only point of `U` fixed by `φ₀⁴` is `p₀`, where `φ₀²` has derivative `P₀²`.
  have s₀ : {z | z ∈ U ∧ φ₀ (φ₀ (φ₀ (φ₀ z))) = z} = {p₀} := by
    rw [← hH.setOf_left]
    ext z
    exact and_congr_right fun hz ↦ ⟨h₀ z hz, fun h ↦ by rw [h, h]⟩
  have hf₀ : {z | ((φ₀.comp φ₀).comp (φ₀.comp φ₀)).comp U.subtypeVal z = z} =
      {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 s₀ z
  have hP₀₂ : HasFDerivAt (φ₀.comp φ₀) (P₀ ∘L P₀) p₀ :=
    hP₀.comp_self_of_apply_eq hH.apply_left
  have hp₀ : (φ₀.comp φ₀) p₀ = p₀ := by simp [hH.apply_left]
  rw [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ hf₀,
    localFixedPointIndex_comp_self_eq_sign_det (x := ⟨p₀, _⟩) hp₀ hp₀ hP₀₂ hP₀₂ hP₀']

/-- At `τ = 1`, the fourth iterate of a period doubling, when no point of `U` has least period
four for `φ₁`, has the index `sign det (1 - P₁⁴) + 2 sign det (1 - (B A)²)` on `U`. -/
private theorem fixedPointIndex_right_comp_comp (hH : H.IsPeriodDoubling U p₀ p₁ q)
    (h₁ : ∀ z ∈ U, φ₁ (φ₁ (φ₁ (φ₁ z))) = z → φ₁ (φ₁ z) = z) {P₁ A B : E →L[ℝ] E}
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hA : HasFDerivAt φ₁ A q) (hB : HasFDerivAt φ₁ B (φ₁ q))
    (hP₁' : (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det ≠ 0)
    (hBA : (1 - (B ∘L A) ∘L (B ∘L A)).det ≠ 0) :
    (((φ₁.comp φ₁).comp (φ₁.comp φ₁)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det +
        2 * SignType.sign (1 - (B ∘L A) ∘L (B ∘L A)).det := by
  classical
  obtain ⟨hqU, hφqU⟩ := hH.mem_orbit
  obtain ⟨hp₁q, hp₁φq⟩ := hH.ne_and_ne
  -- The points of `U` fixed by `φ₁⁴` are `p₁`, `q` and `φ₁ q`, all fixed by `φ₁²`.
  have s₁ : {z | z ∈ U ∧ φ₁ (φ₁ (φ₁ (φ₁ z))) = z} = {p₁, q, φ₁ q} := by
    rw [← hH.setOf_right]
    ext z
    exact and_congr_right fun hz ↦ ⟨h₁ z hz, fun h ↦ by rw [h, h]⟩
  have hf₁ : {z | ((φ₁.comp φ₁).comp (φ₁.comp φ₁)).comp U.subtypeVal z = z} =
      ↑({⟨p₁, hH.mem_right⟩, ⟨q, hqU⟩, ⟨φ₁ q, hφqU⟩} : Finset U) := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 s₁ z
  rw [ContinuousMap.fixedPointIndex_eq_sum_localFixedPointIndex _ (hf₁ ▸ Finset.finite_toSet _)]
  simp only [hf₁, Finset.finite_toSet_toFinset]
  rw [Finset.sum_insert (by simp [Subtype.ext_iff, hp₁q, hp₁φq]),
    Finset.sum_pair (by simpa [Subtype.ext_iff] using hH.apply_ne.symm)]
  -- `φ₁²` has the derivatives `P₁²` at `p₁`, `B A` at `q` and `A B` at `φ₁ q`, and
  -- `det (1 - (A B)²) = det (1 - (B A)²)`.
  have hP₁₂ : HasFDerivAt (φ₁.comp φ₁) (P₁ ∘L P₁) p₁ :=
    hP₁.comp_self_of_apply_eq hH.apply_right
  have hAB₂ : HasFDerivAt (φ₁.comp φ₁) (A ∘L B) (φ₁ q) :=
    (hH.apply_apply.symm ▸ hA).comp (φ₁ q) hB
  have hcomm : (1 - (A ∘L B) ∘L (A ∘L B)).det = (1 - (B ∘L A) ∘L (B ∘L A)).det := by
    simpa only [ContinuousLinearMap.comp_assoc] using
      ContinuousLinearMap.det_one_sub_comp_comm A (B ∘L A ∘L B)
  have hp₁ : (φ₁.comp φ₁) p₁ = p₁ := by simp [hH.apply_right]
  have hq : (φ₁.comp φ₁) q = q := hH.apply_apply
  have hφq : (φ₁.comp φ₁) (φ₁ q) = φ₁ q := by simp [hH.apply_apply]
  rw [localFixedPointIndex_comp_self_eq_sign_det (x := ⟨p₁, _⟩) hp₁ hp₁ hP₁₂ hP₁₂ hP₁',
    localFixedPointIndex_comp_self_eq_sign_det (x := ⟨q, _⟩) hq hq (hB.comp q hA) (hB.comp q hA)
      hBA,
    localFixedPointIndex_comp_self_eq_sign_det (x := ⟨φ₁ q, _⟩) hφq hφq hAB₂ hAB₂ (hcomm ▸ hBA),
    hcomm]
  ring

/-- **The index identity at a period doubling, for the fourth iterates.** Suppose moreover that
the points `(τ, z)` of `[0, 1] × U` with `φ_τ⁴ z = z` form a compact set, every point of `U` fixed
by `φ₀⁴` is fixed by `φ₀²`, and every point of `U` fixed by `φ₁⁴` is fixed by `φ₁²`; this holds,
for instance, when no point of `U` has least period four along the homotopy. Then, with the
derivatives of `ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_eq_add_two_mul`,
nondegenerate as fixed points of the fourth iterates,
`sign det (1 - P₀⁴) = sign det (1 - P₁⁴) + 2 sign det (1 - (B A)²)`. -/
theorem sign_det_one_sub_comp_self_comp_comp_self_eq_add_two_mul
    (hH : H.IsPeriodDoubling U p₀ p₁ q)
    (hK : IsCompact {x : unitInterval × U |
      H (x.1, H (x.1, H (x.1, H (x.1, (x.2 : E))))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀ (φ₀ (φ₀ (φ₀ z))) = z → φ₀ (φ₀ z) = z)
    (h₁ : ∀ z ∈ U, φ₁ (φ₁ (φ₁ (φ₁ z))) = z → φ₁ (φ₁ z) = z)
    {P₀ P₁ A B : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hA : HasFDerivAt φ₁ A q) (hB : HasFDerivAt φ₁ B (φ₁ q))
    (hP₀' : (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det ≠ 0)
    (hP₁' : (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det ≠ 0)
    (hBA : (1 - (B ∘L A) ∘L (B ∘L A)).det ≠ 0) :
    (SignType.sign (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det : ℤ) =
      SignType.sign (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det +
        2 * SignType.sign (1 - (B ∘L A) ∘L (B ∘L A)).det := by
  -- The index of the fourth iterates `φ_τ⁴` on `U` does not depend on `τ`.
  have hG := ContinuousMap.fixedPointIndex_eq_of_homotopy
    (((H.comp H).comp (H.comp H)).compContinuousMap U.subtypeVal) hK
  rwa [hH.fixedPointIndex_left_comp_comp h₀ hP₀ hP₀',
    hH.fixedPointIndex_right_comp_comp h₁ hP₁ hA hB hP₁' hBA] at hG

/-- **The orbit of period two born at a period doubling has `det (1 + B A) > 0`**, under the
hypotheses of
`ContinuousMap.Homotopy.IsPeriodDoubling.sign_det_one_sub_comp_self_comp_comp_self_eq_add_two_mul`:
the fixed points of `φ_τ⁴` form a compact set and, at `τ = 0` and `τ = 1`, are fixed by `φ_τ²`
(as when no point of `U` has least period four along the homotopy).
The fourth iterates have `sign det (1 - X⁴) = sign det (1 - X²)` at each fixed point, since
`det (1 + Y²) ≥ 0` (`ContinuousLinearMap.det_one_add_comp_self_nonneg`); so their index identity
is that of the second iterates with `sign det (1 - B A)` multiplied by `sign det (1 + B A)`, which
is therefore `1`. -/
theorem det_one_add_comp_pos (hH : H.IsPeriodDoubling U p₀ p₁ q)
    (hK : IsCompact {x : unitInterval × U |
      H (x.1, H (x.1, H (x.1, H (x.1, (x.2 : E))))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀ (φ₀ (φ₀ (φ₀ z))) = z → φ₀ (φ₀ z) = z)
    (h₁ : ∀ z ∈ U, φ₁ (φ₁ (φ₁ (φ₁ z))) = z → φ₁ (φ₁ z) = z)
    {P₀ P₁ A B : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hA : HasFDerivAt φ₁ A q) (hB : HasFDerivAt φ₁ B (φ₁ q))
    (hP₀' : (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det ≠ 0)
    (hP₁' : (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det ≠ 0)
    (hBA : (1 - (B ∘L A) ∘L (B ∘L A)).det ≠ 0) :
    0 < (1 + B ∘L A).det := by
  have h₄ := hH.sign_det_one_sub_comp_self_comp_comp_self_eq_add_two_mul hK h₀ h₁ hP₀ hP₁ hA hB
    hP₀' hP₁' hBA
  have hBA₂ := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hBA
  have h₂ := hH.sign_det_one_sub_comp_self_eq_add_two_mul hP₀ hP₁ hA hB
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁') hBA₂
  -- The factors `det (1 + P₀²)` and `det (1 + P₁²)` are positive.
  have hpos : ∀ X : E →L[ℝ] E, (1 - (X ∘L X) ∘L (X ∘L X)).det ≠ 0 →
      SignType.sign (1 + X ∘L X).det = 1 :=
    fun X hX ↦ sign_pos ((ContinuousLinearMap.det_one_add_comp_self_nonneg X).lt_of_ne'
      (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hX))
  simp only [ContinuousLinearMap.det_one_sub_comp_self (_ ∘L _), sign_mul, hpos _ hP₀',
    hpos _ hP₁', mul_one] at h₄
  -- With `a = sign det (1 - B A) ≠ 0`, the two identities give `a b = a`, so `b = 1`.
  refine sign_eq_one_iff.1 ((by decide : ∀ a b c d : SignType, a ≠ 0 →
    (c : ℤ) = d + 2 * ((a * b : SignType) : ℤ) → (c : ℤ) = d + 2 * a → b = 1) _ _ _ _
    (sign_ne_zero.2 hBA₂) h₄ h₂)

end IsPeriodDoubling

end ContinuousMap.Homotopy
