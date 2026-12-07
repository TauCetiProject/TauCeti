/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# The signs of the periodic points at a resonant bifurcation

Let `E` be a finite-dimensional real normed space and `φ_τ`, `τ ∈ [0, 1]`, a homotopy of
continuous self-maps of `E`. A *resonant bifurcation of order `n`* on an open set `U ⊆ E`
(`ContinuousMap.Homotopy.IsResonantBifurcation`) is the situation in which a fixed point `p₀` of
`φ₀` is the only point of `U` fixed by `φ₀^[n]`, while the points of `U` fixed by `φ₁^[n]` are a
fixed point `p₁` of `φ₁` together with two distinct orbits, through `q` and `q'`, of least period
`n`, and no fixed point of `φ_τ^[n]` leaves a compact subset of `U` in between. For an
area-preserving map of a surface this is how a pair of periodic orbits of period `n` is born from
an elliptic fixed point (or, read backwards, dies into it) along a generic family of maps, when the
rotation of the fixed point passes through a rational multiple `2π k / n` of a full turn: the island
chain of an `n`-th root of unity.

This file determines the signs `sign det (1 - D)` of the nondegenerate periodic points involved,
for derivatives `P₀` of `φ₀` at `p₀` and `P₁` of `φ₁` at `p₁`, and `Q`, `Q'` of `φ₁^[n]` at `q` and
`q'`. The fixed-point index (`ContinuousMap.fixedPointIndex`) of `φ_τ^[n]` on `U` does not depend
on `τ` (`ContinuousMap.fixedPointIndex_eq_of_homotopy`), and it is the signed count of the
nondegenerate fixed points (`ContinuousMap.fixedPointIndex_eq_sum_sign_det`). All points of an
orbit contribute the same sign, since at `φ^[i] q` the derivative of `φ^[n]` is `A B` and at `q` it
is `B A`, with `det (1 - A B) = det (1 - B A)`
(`TauCeti.det_one_sub_fderiv_iterate_iterate_apply`). So

`sign det (1 - P₀ ^ n) = sign det (1 - P₁ ^ n) + n (sign det (1 - Q) + sign det (1 - Q'))`

(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`). When `n ≥ 2`
the last term would have absolute value `2 n ≥ 4` unless the two signs cancel, while the
difference of the first two is at most `2`. Hence

* `sign det (1 - Q') = -sign det (1 - Q)`: the two orbits born together have opposite signs
  (`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq_neg`);
* `sign det (1 - P₁ ^ n) = sign det (1 - P₀ ^ n)`: the fixed point traversed `n` times keeps its
  sign (`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq`).

The same argument for `φ_τ` itself, whose only fixed points in `U` are `p₀` and `p₁` when `n ≥ 2`,
gives `sign det (1 - P₁) = sign det (1 - P₀)`
(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`). For a periodic orbit of an
area-preserving surface map these are the four-twist labels of the orbit tori involved, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Resonance` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsResonantBifurcation`: a homotopy of self-maps undergoing a resonant
  bifurcation of order `n` on an open set.

## Main results

* `TauCeti.det_one_sub_fderiv_iterate_iterate_apply`: `det (1 - d(φ^[n]))` is the same at all
  points of a periodic orbit.
* `ContinuousMap.Homotopy.IsResonantBifurcation.setOf_apply_left`,
  `ContinuousMap.Homotopy.IsResonantBifurcation.setOf_apply_right`: the fixed points of `φ₀` and
  `φ₁` in `U` are `p₀` and `p₁`.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`: the index
  identity for the `n`-th iterates.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`: the fixed point keeps the
  sign of `det (1 - P)`.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq_neg`: the two new orbits have
  opposite signs.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq`: the fixed point keeps the
  sign of `det (1 - P ^ n)`.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Function Set TopologicalSpace

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **`det (1 - d(φ^[n]))` along a periodic orbit.** Let `q` be a point with `φ^[n] q = q` for a
map `φ` differentiable at every point of the orbit of `q`. Then for `i ≤ n` the derivatives of
`φ^[n]` at `φ^[i] q` and at `q` have the same `det (1 - ·)`: they are `A B` and `B A` for the
derivatives `A` of `φ^[i]` at `q` and `B` of `φ^[n - i]` at `φ^[i] q`. -/
theorem det_one_sub_fderiv_iterate_iterate_apply {φ : E → E} {q : E} {n i : ℕ}
    (hq : φ^[n] q = q) (hi : i ≤ n) (hd : ∀ j, DifferentiableAt 𝕜 φ (φ^[j] q)) :
    (1 - fderiv 𝕜 φ^[n] (φ^[i] q)).det = (1 - fderiv 𝕜 φ^[n] q).det := by
  -- Every iterate is differentiable at every point of the orbit.
  have hdi (k j : ℕ) : DifferentiableAt 𝕜 φ^[k] (φ^[j] q) :=
    differentiableAt_iterate fun l _ ↦ by rw [← iterate_add_apply]; exact hd (l + j)
  have hd₀ : DifferentiableAt 𝕜 φ^[i] q := by simpa using hdi i 0
  have hn : φ^[n - i] (φ^[i] q) = q := by rw [← iterate_add_apply, Nat.sub_add_cancel hi, hq]
  -- At `q`, the derivative is `B A`; at `φ^[i] q`, it is `A B`.
  have h₁ : fderiv 𝕜 φ^[n] q = fderiv 𝕜 φ^[n - i] (φ^[i] q) ∘L fderiv 𝕜 φ^[i] q := by
    rw [← fderiv_comp q (hdi _ i) hd₀, ← iterate_add,
      Nat.sub_add_cancel hi]
  have h₂ : fderiv 𝕜 φ^[n] (φ^[i] q) =
      fderiv 𝕜 φ^[i] q ∘L fderiv 𝕜 φ^[n - i] (φ^[i] q) := by
    have h : φ^[n] = φ^[i] ∘ φ^[n - i] := by rw [← iterate_add, Nat.add_sub_cancel' hi]
    have hd₁ : DifferentiableAt 𝕜 φ^[i] (φ^[n - i] (φ^[i] q)) := by rw [hn]; exact hd₀
    rw [h, fderiv_comp _ hd₁ (hdi _ i), hn]
  rw [h₁, h₂, ContinuousLinearMap.det_one_sub_comp_comm]

end TauCeti

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)}

/-- A homotopy `H` of continuous self-maps `φ_τ` of `E` undergoes a **resonant bifurcation of
order `n`** on the open set `U`, from the fixed point `p₀` of `φ₀` to the fixed point `p₁` of `φ₁`
and the orbits of `φ₁` through `q` and `q'`, when

* the points `(τ, z)` of `[0, 1] × U` with `φ_τ^[n] z = z` form a compact set, so that no fixed
  point of an `n`-th iterate escapes through the boundary of `U`;
* `p₀` is the only point of `U` fixed by `φ₀^[n]`, and it is fixed by `φ₀`;
* the points of `U` fixed by `φ₁^[n]` are exactly `p₁`, fixed by `φ₁`, and the points `φ₁^[i] q`
  and `φ₁^[i] q'`, `i < n`, of two distinct orbits of least period `n ≥ 2`. -/
structure IsResonantBifurcation (H : φ₀.Homotopy φ₁) (U : Opens E) (n : ℕ) (p₀ p₁ q q' : E) :
    Prop where
  two_le : 2 ≤ n
  isCompact : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[n] p.2 = p.2}
  apply_left : φ₀ p₀ = p₀
  apply_right : φ₁ p₁ = p₁
  minimalPeriod_eq : minimalPeriod φ₁ q = n
  minimalPeriod_eq' : minimalPeriod φ₁ q' = n
  iterate_ne : ∀ i, φ₁^[i] q ≠ q'
  setOf_left : {z | z ∈ U ∧ φ₀^[n] z = z} = {p₀}
  setOf_right : {z | z ∈ U ∧ φ₁^[n] z = z} =
    insert p₁ ((φ₁^[·] q) '' Iio n ∪ (φ₁^[·] q') '' Iio n)

namespace IsResonantBifurcation

variable {H : φ₀.Homotopy φ₁} {U : Opens E} {n : ℕ} {p₀ p₁ q q' : E}

/-- The fixed point `p₀` lies in `U`. -/
theorem mem_left (hH : H.IsResonantBifurcation U n p₀ p₁ q q') : p₀ ∈ U :=
  ((Set.ext_iff.1 hH.setOf_left p₀).2 rfl).1

/-- The fixed point `p₁` lies in `U`. -/
theorem mem_right (hH : H.IsResonantBifurcation U n p₀ p₁ q q') : p₁ ∈ U :=
  ((Set.ext_iff.1 hH.setOf_right p₁).2 (mem_insert _ _)).1

/-- The points of the orbit of `q` have least period `n`. -/
theorem minimalPeriod_iterate_apply (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    minimalPeriod φ₁ (φ₁^[i] q) = n := by
  rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1
    (hH.minimalPeriod_eq ▸ by have := hH.two_le; omega)), hH.minimalPeriod_eq]

/-- The points of the orbit of `q'` have least period `n`. -/
theorem minimalPeriod_iterate_apply' (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    minimalPeriod φ₁ (φ₁^[i] q') = n := by
  rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1
    (hH.minimalPeriod_eq' ▸ by have := hH.two_le; omega)), hH.minimalPeriod_eq']

/-- The fixed point `p₁` does not lie on the orbit of `q`. -/
theorem iterate_apply_ne (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    φ₁^[i] q ≠ p₁ := fun h ↦ by
  have := hH.minimalPeriod_iterate_apply i
  rw [h, minimalPeriod_eq_one_iff_isFixedPt.2 hH.apply_right] at this
  have := hH.two_le
  omega

/-- The fixed point `p₁` does not lie on the orbit of `q'`. -/
theorem iterate_apply_ne' (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    φ₁^[i] q' ≠ p₁ := fun h ↦ by
  have := hH.minimalPeriod_iterate_apply' i
  rw [h, minimalPeriod_eq_one_iff_isFixedPt.2 hH.apply_right] at this
  have := hH.two_le
  omega

/-- The orbits of `q` and `q'` are disjoint. -/
theorem iterate_apply_ne_iterate_apply (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {i j : ℕ}
    (hj : j ≤ n) : φ₁^[i] q ≠ φ₁^[j] q' := fun h ↦ by
  -- Otherwise `q' = φ₁^[n - j] (φ₁^[j] q') = φ₁^[n - j + i] q`.
  refine hH.iterate_ne (n - j + i) ?_
  have hq' : φ₁^[n] q' = q' := hH.minimalPeriod_eq' ▸ iterate_minimalPeriod
  rw [iterate_add_apply, h, ← iterate_add_apply, Nat.sub_add_cancel hj, hq']

/-- The only point of `U` fixed by `φ₀` is `p₀`. -/
theorem setOf_apply_left (hH : H.IsResonantBifurcation U n p₀ p₁ q q') :
    {z | z ∈ U ∧ φ₀ z = z} = {p₀} := by
  ext z
  refine ⟨fun ⟨hzU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · -- A fixed point of `φ₀` is a fixed point of `φ₀^[n]`.
    have hz' : z ∈ {z | z ∈ U ∧ φ₀^[n] z = z} := ⟨hzU, iterate_fixed hz n⟩
    rwa [hH.setOf_left] at hz'
  · rw [Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hH.mem_left, hH.apply_left⟩

/-- The only point of `U` fixed by `φ₁` is `p₁`: the points of the two orbits have least period
`n ≥ 2`, so they are not fixed. -/
theorem setOf_apply_right (hH : H.IsResonantBifurcation U n p₀ p₁ q q') :
    {z | z ∈ U ∧ φ₁ z = z} = {p₁} := by
  ext z
  refine ⟨fun ⟨hzU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · -- A fixed point of `φ₁` is a fixed point of `φ₁^[n]`, so it is `p₁` or on an orbit.
    have hz' : z ∈ {z | z ∈ U ∧ φ₁^[n] z = z} := ⟨hzU, iterate_fixed hz n⟩
    rw [hH.setOf_right] at hz'
    have h1 := minimalPeriod_eq_one_iff_isFixedPt.2 hz
    have := hH.two_le
    rcases hz' with h | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact h
    · rw [hH.minimalPeriod_iterate_apply i] at h1
      omega
    · rw [hH.minimalPeriod_iterate_apply' i] at h1
      omega
  · rw [Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hH.mem_right, hH.apply_right⟩

end IsResonantBifurcation

end Basic

namespace IsResonantBifurcation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {n : ℕ} {p₀ p₁ q q' : E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The iterates `τ ↦ φ_τ^[n]` of the maps of the homotopy depend continuously on the time and
the point. -/
private theorem continuous_iterate_apply (H : φ₀.Homotopy φ₁) (n : ℕ) :
    Continuous fun p : unitInterval × E ↦ (fun z ↦ H (p.1, z))^[n] p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact H.continuous.comp (continuous_fst.prodMk ih)

/-- The homotopy `τ ↦ φ_τ^[n]` on `U`, from `φ₀^[n]` to `φ₁^[n]`. -/
private def iterateHomotopy (H : φ₀.Homotopy φ₁) (n : ℕ) (U : Opens E) :
    ((⟨φ₀^[n], φ₀.continuous.iterate n⟩ : C(E, E)).comp U.subtypeVal).Homotopy
      ((⟨φ₁^[n], φ₁.continuous.iterate n⟩ : C(E, E)).comp U.subtypeVal) where
  toFun p := (fun z ↦ H (p.1, z))^[n] p.2
  continuous_toFun := (continuous_iterate_apply H n).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  map_zero_left z := by simp
  map_one_left z := by simp

/-- The signs of `det (1 - d(φ₁^[n]))` along one of the two orbits, summed over the orbit. -/
private theorem sum_sign_det_orbit [DecidableEq E] (hm : minimalPeriod φ₁ q = n) {Q : E →L[ℝ] E}
    (hQ : HasFDerivAt φ₁^[n] Q q) (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) :
    ∑ z ∈ (Finset.range n).image (φ₁^[·] q), (SignType.sign (1 - fderiv ℝ φ₁^[n] z).det : ℤ) =
      n * SignType.sign (1 - Q).det := by
  have hq : φ₁^[n] q = q := hm ▸ iterate_minimalPeriod
  rw [Finset.sum_image fun i hi j hj h ↦
      iterate_injOn_Iio_minimalPeriod (f := φ₁) (x := q) (by simpa [hm] using hi)
        (by simpa [hm] using hj) h,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hq
        (Finset.mem_range.1 hi).le hd, hQ.fderiv],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The signs of the fixed points of `φ₁^[n]` in `U`, summed: the fixed point `p₁` and the `n`
points of each orbit. -/
private theorem sum_sign_det_insert_union [DecidableEq E]
    (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {P₁ Q Q' : E →L[ℝ] E}
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q')) :
    ∑ z ∈ insert p₁ ((Finset.range n).image (φ₁^[·] q) ∪ (Finset.range n).image (φ₁^[·] q')),
        (SignType.sign (1 - fderiv ℝ φ₁^[n] z).det : ℤ) =
      SignType.sign (1 - P₁ ^ n).det +
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  rw [Finset.sum_insert (by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun i _ ↦ hH.iterate_apply_ne i, fun i _ ↦ hH.iterate_apply_ne' i⟩),
    Finset.sum_union (Finset.disjoint_left.2 fun z hz hz' ↦ by
      simp only [Finset.mem_image, Finset.mem_range] at hz hz'
      obtain ⟨i, -, rfl⟩ := hz
      obtain ⟨j, hj, h⟩ := hz'
      exact hH.iterate_apply_ne_iterate_apply hj.le h.symm),
    sum_sign_det_orbit hH.minimalPeriod_eq hQ hd, sum_sign_det_orbit hH.minimalPeriod_eq' hQ' hd',
    (hP₁.iterate hH.apply_right n).fderiv]
  ring

/-- The fixed-point index of `φ₁^[n]` on `U` is the signed count of its fixed points `p₁` and the
points of the two orbits. -/
private theorem fixedPointIndex_iterate_right (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₁ Q Q' : E →L[ℝ] E} (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hQ : HasFDerivAt φ₁^[n] Q q)
    (hQ' : HasFDerivAt φ₁^[n] Q' q') (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q))
    (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q')) (hP₁' : (1 - P₁ ^ n).det ≠ 0)
    (hQd : (1 - Q).det ≠ 0) (hQd' : (1 - Q').det ≠ 0) :
    ((⟨φ₁^[n], φ₁.continuous.iterate n⟩ : C(E, E)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - P₁ ^ n).det +
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  classical
  have hq : φ₁^[n] q = q := hH.minimalPeriod_eq ▸ iterate_minimalPeriod
  have hq' : φ₁^[n] q' = q' := hH.minimalPeriod_eq' ▸ iterate_minimalPeriod
  -- The fixed points are `p₁` and the points of the two orbits.
  set T : Finset E := insert p₁ ((Finset.range n).image (φ₁^[·] q) ∪
    (Finset.range n).image (φ₁^[·] q')) with hT
  have hT' : (T : Set E) = {z | z ∈ U ∧ φ₁^[n] z = z} := by
    rw [hH.setOf_right]
    simp [hT, Set.image, Finset.coe_image]
  set f₁ := (⟨φ₁^[n], φ₁.continuous.iterate n⟩ : C(E, E)).comp U.subtypeVal
  have hmemT (z : U) (hz : f₁ z = z) : (z : E) ∈ T := by
    rw [← Finset.mem_coe, hT']
    exact ⟨z.property, by simpa [f₁, Subtype.ext_iff] using hz⟩
  have hfin : {z | f₁ z = z}.Finite :=
    (T.finite_toSet.preimage Subtype.val_injective.injOn).subset hmemT
  -- The derivatives of `φ₁^[n]` at the fixed points, and their nondegeneracy.
  have hdiff (z : E) (hz : z ∈ T) : HasFDerivAt φ₁^[n] (fderiv ℝ φ₁^[n] z) z ∧
      (1 - fderiv ℝ φ₁^[n] z).det ≠ 0 := by
    simp only [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [(hP₁.iterate hH.apply_right n).fderiv]
      exact ⟨hP₁.iterate hH.apply_right n, hP₁'⟩
    · rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hq hi.le hd, hQ.fderiv]
      refine ⟨(TauCeti.differentiableAt_iterate fun l _ ↦ ?_).hasFDerivAt, hQd⟩
      rw [← iterate_add_apply]
      exact hd (l + i)
    · rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hq' hi.le hd', hQ'.fderiv]
      refine ⟨(TauCeti.differentiableAt_iterate fun l _ ↦ ?_).hasFDerivAt, hQd'⟩
      rw [← iterate_add_apply]
      exact hd' (l + i)
  rw [ContinuousMap.fixedPointIndex_eq_sum_sign_det f₁ hfin (φ := φ₁^[n]) (fun _ ↦ rfl)
    (fun z hz ↦ (hdiff z (hmemT z hz)).1) (fun z hz ↦ (hdiff z (hmemT z hz)).2),
    ← sum_sign_det_insert_union hH hP₁ hQ hQ' hd hd', ← hT]
  -- Sum over the fixed points, read in `E`.
  have hmap : hfin.toFinset.map (Embedding.subtype (· ∈ U)) = T := by
    refine Finset.coe_injective ?_
    rw [hT', Finset.coe_map]
    ext z
    simp [f₁, and_comm]
  rw [← hmap, Finset.sum_map]
  rfl

/-- **The index identity at a resonant bifurcation.** The signs of the fixed points of the `n`-th
iterates satisfy

`sign det (1 - P₀ ^ n) = sign det (1 - P₁ ^ n) + n (sign det (1 - Q) + sign det (1 - Q'))`,

where `P₀` and `P₁` are the derivatives of `φ₀` and `φ₁` at their fixed points `p₀` and `p₁`, and
`Q` and `Q'` the derivatives of `φ₁^[n]` at `q` and `q'`, all nondegenerate, for a map `φ₁`
differentiable along the two orbits. -/
theorem sign_det_one_sub_pow_eq_add_mul (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    (SignType.sign (1 - P₀ ^ n).det : ℤ) =
      SignType.sign (1 - P₁ ^ n).det +
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  have hG := ContinuousMap.fixedPointIndex_eq_of_homotopy (iterateHomotopy H n U) hH.isCompact
  -- At `τ = 0` the only fixed point is `p₀`.
  have h₀ : {z | (⟨φ₀^[n], φ₀.continuous.iterate n⟩ : C(E, E)).comp U.subtypeVal z = z} =
      {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_left z
  rwa [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₀,
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₀^[n])
      (by simpa using iterate_fixed hH.apply_left n) (.of_forall fun _ ↦ by simp)
      (hP₀.iterate hH.apply_left n) hP₀',
    fixedPointIndex_iterate_right hH hP₁ hQ hQ' hd hd' hP₁' hQd hQd'] at hG

/-- The sign arithmetic of a resonant bifurcation: if `a = b + n (c + d)` for nonzero signs and
`n ≥ 2`, then `d = -c` and `b = a`. -/
private theorem signType_aux {n : ℕ} (hn : 2 ≤ n) : ∀ a b c d : SignType, a ≠ 0 → b ≠ 0 →
    c ≠ 0 → d ≠ 0 → (a : ℤ) = b + n * (c + d) → d = -c ∧ b = a := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> omega

/-- **The two orbits born at a resonant bifurcation have opposite signs**: with the derivatives of
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`,
`sign det (1 - Q') = -sign det (1 - Q)`. -/
theorem sign_det_one_sub_eq_neg (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    SignType.sign (1 - Q').det = -SignType.sign (1 - Q).det :=
  (signType_aux hH.two_le _ _ _ _ (sign_ne_zero.2 hP₀') (sign_ne_zero.2 hP₁')
    (sign_ne_zero.2 hQd) (sign_ne_zero.2 hQd') (hH.sign_det_one_sub_pow_eq_add_mul hP₀ hP₁ hQ hQ'
      hd hd' hP₀' hP₁' hQd hQd')).1

/-- **The fixed point traversed `n` times keeps its sign** at a resonant bifurcation: with the
derivatives of `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq_add_mul`,
`sign det (1 - P₁ ^ n) = sign det (1 - P₀ ^ n)`. -/
theorem sign_det_one_sub_pow_eq (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    SignType.sign (1 - P₁ ^ n).det = SignType.sign (1 - P₀ ^ n).det :=
  (signType_aux hH.two_le _ _ _ _ (sign_ne_zero.2 hP₀') (sign_ne_zero.2 hP₁')
    (sign_ne_zero.2 hQd) (sign_ne_zero.2 hQd') (hH.sign_det_one_sub_pow_eq_add_mul hP₀ hP₁ hQ hQ'
      hd hd' hP₀' hP₁' hQd hQd')).2

/-- **The fixed point keeps the sign of `det (1 - P)`** at a resonant bifurcation: the derivatives
`P₀` and `P₁` of `φ₀` and `φ₁` at their fixed points `p₀` and `p₁`, with `1 - P₀` and `1 - P₁`
invertible, have `sign det (1 - P₁) = sign det (1 - P₀)`. -/
theorem sign_det_one_sub_eq (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {P₀ P₁ : E →L[ℝ] E}
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀).det ≠ 0)
    (hP₁' : (1 - P₁).det ≠ 0) :
    SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det := by
  let G := H.compContinuousMap U.subtypeVal
  -- A fixed point of `φ_τ` is a fixed point of `φ_τ^[n]`, so the fixed set of `G` is compact.
  have hG : IsCompact {p : unitInterval × U | G p = p.2} := by
    refine hH.isCompact.of_isClosed_subset
      (isClosed_eq G.continuous (continuous_subtypeVal.comp continuous_snd)) fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, G, compContinuousMap_apply, Opens.subtypeVal_apply] at hp ⊢
    exact iterate_fixed hp n
  have h := ContinuousMap.fixedPointIndex_eq_of_homotopy G hG
  -- The only fixed points are `p₀` at `τ = 0` and `p₁` at `τ = 1`.
  have h₀ : {z | φ₀.comp U.subtypeVal z = z} = {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_apply_left z
  have h₁ : {z | φ₁.comp U.subtypeVal z = z} = {⟨p₁, hH.mem_right⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_apply_right z
  rw [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₀,
    ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₁,
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₀) hH.apply_left
      (.of_forall fun _ ↦ by simp) hP₀ hP₀',
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) hH.apply_right
      (.of_forall fun _ ↦ by simp) hP₁ hP₁'] at h
  -- Signs are determined by their values in `ℤ`.
  exact (by decide : ∀ a b : SignType, (a : ℤ) = b → a = b) _ _ h.symm

end IsResonantBifurcation

end ContinuousMap.Homotopy
