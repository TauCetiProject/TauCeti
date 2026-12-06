/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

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

For a periodic orbit of an area-preserving surface map these are the changes of the four-twist
labels of its orbit torus in a period doubling, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodDoubling` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsPeriodDoubling`: a homotopy of self-maps undergoing a period doubling
  on an open set.

## Main results

* `ContinuousLinearMap.det_one_sub_comp_self`: `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`.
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

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Set TopologicalSpace

namespace ContinuousLinearMap

variable {R M : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
  [Module R M]

/-- The determinant of `1 - f ∘L f` is `det (1 - f) * det (1 + f)`, by the factorization
`1 - f ∘L f = (1 - f) ∘L (1 + f)`. -/
theorem det_one_sub_comp_self (f : M →L[R] M) :
    (1 - f ∘L f).det = (1 - f).det * (1 + f).det := by
  rw [← det_comp, ← mul_def, ← mul_def]
  congr 1
  noncomm_ring

end ContinuousLinearMap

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
    {z | z ∈ U ∧ φ₀ z = z} = {p₀} := by
  ext z
  refine ⟨fun ⟨hzU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · -- A fixed point of `φ₀` is a fixed point of `φ₀²`.
    have hz' : z ∈ {z | z ∈ U ∧ φ₀ (φ₀ z) = z} := ⟨hzU, by rw [hz, hz]⟩
    rwa [hH.setOf_left] at hz'
  · rw [Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hH.mem_left, hH.apply_left⟩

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

/-- The inclusion of `U` into `E`, as a continuous map on the subtype of the open set `U` (unlike
`ContinuousMap.subtypeVal`, whose source is the subtype of the set `↑U`, so that its simp lemma
does not apply to points of `U`). -/
private def incl (U : Opens E) : C(U, E) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
private theorem incl_apply (z : U) : incl U z = z :=
  (rfl)

/-- The sign arithmetic of a period doubling: if `a b = a b' + 2 c` for nonzero signs, then
`b' = -b` and `c = a b`. -/
private theorem signType_aux : ∀ a b b' c : SignType, a ≠ 0 → b ≠ 0 → b' ≠ 0 → c ≠ 0 →
    ((a * b : SignType) : ℤ) = ((a * b' : SignType) : ℤ) + 2 * (c : ℤ) → b' = -b ∧ c = a * b := by
  intro a b b' c
  cases a <;> cases b <;> cases b' <;> cases c <;> decide

/-- The local index of `φ²` at a fixed point `x` with `φ x = y` and `φ y = x` is
`sign det (1 - B A)`, for derivatives `A` of `φ` at `x` and `B` at `y`. -/
private theorem localFixedPointIndex_comp_eq {φ : C(E, E)} {x : U} {y : E} (hx : φ x = y)
    (hy : φ y = x) {A B : E →L[ℝ] E} (hA : HasFDerivAt φ A x) (hB : HasFDerivAt φ B y)
    (hdet : (1 - B ∘L A).det ≠ 0) :
    ((φ.comp φ).comp (incl U)).localFixedPointIndex x = SignType.sign (1 - B ∘L A).det := by
  refine ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ ∘ φ) ?_ (.of_forall fun _ ↦ rfl)
    ((hx ▸ hB).comp (x : E) hA) hdet
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, incl_apply, hx, hy]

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
  let G := (H.comp H).compContinuousMap (incl U)
  have hG := ContinuousMap.fixedPointIndex_eq_of_homotopy G hH.isCompact
  -- At `τ = 0` the only fixed point is `p₀`.
  have h₀ : {z | (φ₀.comp φ₀).comp (incl U) z = z} = {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_left z
  -- At `τ = 1` the fixed points are `p₁`, `q` and `φ₁ q`.
  have h₁ : {z | (φ₁.comp φ₁).comp (incl U) z = z} =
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
  rw [localFixedPointIndex_comp_eq (x := ⟨p₀, _⟩) hH.apply_left hH.apply_left hP₀
      (hH.apply_left.symm ▸ hP₀) hP₀',
    localFixedPointIndex_comp_eq (x := ⟨p₁, _⟩) hH.apply_right hH.apply_right hP₁
      (hH.apply_right.symm ▸ hP₁) hP₁',
    localFixedPointIndex_comp_eq (x := ⟨q, _⟩) rfl hH.apply_apply hA hB hBA,
    localFixedPointIndex_comp_eq (x := ⟨φ₁ q, _⟩) hH.apply_apply rfl hB
      (hH.apply_apply.symm ▸ hA) hBA', ContinuousLinearMap.det_one_sub_comp_comm A B] at hG
  rw [hG]
  ring

/-- **The fixed point keeps the sign of `det (1 - P)`** at a period doubling: the derivatives `P₀`
and `P₁` of `φ₀` and `φ₁` at their fixed points `p₀` and `p₁`, with `1 - P₀²` and `1 - P₁²`
invertible, have `sign det (1 - P₁) = sign det (1 - P₀)`. -/
theorem sign_det_one_sub_eq (hH : H.IsPeriodDoubling U p₀ p₁ q) {P₀ P₁ : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) :
    SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det := by
  rw [ContinuousLinearMap.det_one_sub_comp_self] at hP₀' hP₁'
  let G := H.compContinuousMap (incl U)
  -- A fixed point of `φ_τ` is a fixed point of `φ_τ²`, so the fixed set of `G` is compact.
  have hG : IsCompact {p : unitInterval × U | G p = p.2} := by
    refine hH.isCompact.of_isClosed_subset
      (isClosed_eq G.continuous (continuous_subtypeVal.comp continuous_snd)) fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, G, compContinuousMap_apply, incl_apply] at hp ⊢
    rw [hp, hp]
  have h := ContinuousMap.fixedPointIndex_eq_of_homotopy G hG
  -- The only fixed points are `p₀` at `τ = 0` and `p₁` at `τ = 1`.
  have h₀ : {z | φ₀.comp (incl U) z = z} = {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_apply_left z
  have h₁ : {z | φ₁.comp (incl U) z = z} = {⟨p₁, hH.mem_right⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_apply_right z
  rw [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₀,
    ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₁,
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₀) hH.apply_left
      (.of_forall fun _ ↦ rfl) hP₀ (left_ne_zero_of_mul hP₀'),
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) hH.apply_right
      (.of_forall fun _ ↦ rfl) hP₁ (left_ne_zero_of_mul hP₁')] at h
  -- Signs are determined by their values in `ℤ`.
  exact (by decide : ∀ a b : SignType, (a : ℤ) = b → a = b) _ _ h.symm

/-- The signs of `det (1 - P₁)`, `det (1 + P₁)` and `det (1 - B A)` from those at `τ = 0`. -/
private theorem sign_det_aux (hH : H.IsPeriodDoubling U p₀ p₁ q) {P₀ P₁ A B : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hA : HasFDerivAt φ₁ A q)
    (hB : HasFDerivAt φ₁ B (φ₁ q)) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hBA : (1 - B ∘L A).det ≠ 0) :
    SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det ∧
      SignType.sign (1 - B ∘L A).det =
        SignType.sign (1 - P₀).det * SignType.sign (1 + P₀).det := by
  have h := hH.sign_det_one_sub_comp_self_eq_add_two_mul hP₀ hP₁ hA hB hP₀' hP₁' hBA
  have ha := hH.sign_det_one_sub_eq hP₀ hP₁ hP₀' hP₁'
  rw [ContinuousLinearMap.det_one_sub_comp_self] at hP₀' hP₁'
  simp only [ContinuousLinearMap.det_one_sub_comp_self, sign_mul, ha] at h
  exact signType_aux _ _ _ _ (sign_ne_zero.2 (left_ne_zero_of_mul hP₀'))
    (sign_ne_zero.2 (right_ne_zero_of_mul hP₀')) (sign_ne_zero.2 (right_ne_zero_of_mul hP₁'))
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

end IsPeriodDoubling

end ContinuousMap.Homotopy
