/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.Dynamics.PeriodicPts.FDeriv
import TauCeti.Logic.Function.Iterate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import TauCeti.Topology.Homotopy.Homotopic.Iterate

/-!
# The signs of the periodic points at a resonant bifurcation

Let `E` be a finite-dimensional real normed space and `φ_τ`, `τ ∈ [0, 1]`, a homotopy of
continuous self-maps of `E`. A *resonant bifurcation of order `n`* on an open set `U ⊆ E`
(`ContinuousMap.Homotopy.IsResonantBifurcation`) is the situation in which a fixed point `p₀` of
`φ₀` is the only point of `U` fixed by `φ₀^[n]`, while the points of `U` fixed by `φ₁^[n]` are a
fixed point `p₁` of `φ₁` together with two distinct orbits, through `q` and `q'`, of least period
`n`, and no fixed point of `φ_τ^[n]` leaves a compact subset of `U` in between. For an
area-preserving map of a surface this models the one-sided birth of a pair of periodic orbits of
period `n` from an elliptic fixed point (or, read backwards, their death into it) when the rotation
of the fixed point passes through a rational multiple `2π k / n` of a full turn: the island chain
of an `n`-th root of unity. Along a generic family this is the bifurcation at every resonance with
`n ≥ 5`, and in one of the two generic cases with `n = 4`. It does not model the generic resonance
with `n = 3`, nor the transcritical case with `n = 4`, in which orbits of period `n` exist on both
sides and pass through the fixed point, so that `p₀` is not the only fixed point of `φ₀^[n]` near
it.

This file determines the signs `sign det (1 - D)` of the nondegenerate periodic points involved,
for derivatives `P₀` of `φ₀` at `p₀` and `P₁` of `φ₁` at `p₁`, and `Q`, `Q'` of `φ₁^[n]` at `q` and
`q'`. The fixed-point index (`ContinuousMap.fixedPointIndex`) of `φ_τ^[n]` on `U` does not depend
on `τ` (`ContinuousMap.fixedPointIndex_eq_of_homotopy`), and it is the signed count of the
nondegenerate fixed points (`ContinuousMap.fixedPointIndex_eq_sum_sign_det`). All points of an
orbit contribute the same sign, since at `φ^[i] q` the derivative of `φ^[n]` is `A B` and at `q` it
is `B A`, with `det (1 - A B) = det (1 - B A)`
(`TauCeti.det_one_sub_fderiv_iterate_iterate_apply`). Near a fixed point and two orbits of least
period `n`, the index of `φ^[N]`, for a multiple `N` of `n`, is therefore
`sign det (1 - Pᴺ) + n (sign det (1 - Q) + sign det (1 - Q'))`
(`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`). So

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
(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`), by the homotopy invariance
`ContinuousMap.Homotopy.sign_det_one_sub_eq_of_isCompact`, shared with period doubling. For a
periodic orbit of an area-preserving surface map these are the untwisted signs
`sign det (1 - P)` of the orbit tori involved.

The twisted signs `sign det (1 + P)`, which the four-twist labels also depend on, are not seen by
the index of `φ_τ^[n]`, but those of the double covers are. Suppose that the fixed points of
`φ_τ^[2 n]` in `U` form a compact set along the homotopy and that, at `τ = 0` and `τ = 1`, every
point of `U` fixed by `φ_τ^[2 n]` is fixed by `φ_τ^[n]`. The derivative of `φ₁^[2 n]` at `q` is
`Q Q`, so the same count for the `2 n`-th iterates gives

`sign det (1 - P₀ⁿ P₀ⁿ) = sign det (1 - P₁ⁿ P₁ⁿ) + n (sign det (1 - Q Q) + sign det (1 - Q' Q'))`

(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_comp_pow_eq_add_mul`). Since
`det (1 - Q Q) = det (1 - Q) det (1 + Q)` and the orbits have opposite signs of `det (1 - Q)`, this
forces `sign det (1 + Q') = sign det (1 + Q)`
(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_sign_det_one_add`). When
`n ≥ 3`, the points of the orbits are not fixed by `φ₁^[2]`, so `p₀` and `p₁` are also the only
points of `U` fixed by `φ₀^[2]` and `φ₁^[2]`, and the index of `φ_τ^[2]` gives
`sign det (1 + P₁) = sign det (1 + P₀)`
(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_of_three_le`). For `n = 2` this
argument does not apply, since the orbit points are then fixed by `φ₁^[2]`, but none is needed: as
`det (1 - P ^ 2) = det (1 - P) det (1 + P)`, the index of the `n`-th iterates already gives
`sign det (1 + P₁) = sign det (1 + P₀)`, through
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq` and
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`. The two cases together give
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq`, for every order `n`.

## Main definitions

* `ContinuousMap.Homotopy.IsResonantBifurcation`: a homotopy of self-maps undergoing a resonant
  bifurcation of order `n` on an open set.

## Main results

* `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`: the fixed-point index of an
  iterate near a fixed point and two nondegenerate periodic orbits.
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
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_comp_pow_eq_add_mul`: the
  index identity for the `2 n`-th iterates.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_sign_det_one_add`: the two new
  orbits have the same sign of `det (1 + Q)`.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_of_three_le`: for `n ≥ 3`, the
  fixed point keeps the sign of `det (1 + P)`, with no hypotheses along the two orbits.
* `ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq`: for every order `n`, the
  fixed point keeps the sign of `det (1 + P)`.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Function Set TopologicalSpace

namespace ContinuousMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The signs of the fixed points of `φ^[N]` near a fixed point `p` and two orbits of least period
`m ≥ 2` dividing `N`, summed: the fixed point and the `m` points of each orbit. -/
private theorem sum_sign_det_insert_union [DecidableEq E] {φ : E → E} {m N : ℕ} (hm : 1 < m)
    (hN : m ∣ N) {p q q' : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hq' : minimalPeriod φ q' = m) (hqq' : ∀ i, φ^[i] q ≠ q') {P Q Q' : E →L[ℝ] E}
    (hP : HasFDerivAt φ P p) (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q))
    (hφ' : ∀ i, DifferentiableAt ℝ φ (φ^[i] q')) (hQ : HasFDerivAt φ^[N] Q q)
    (hQ' : HasFDerivAt φ^[N] Q' q') :
    ∑ z ∈ insert p ((Finset.range m).image (φ^[·] q) ∪ (Finset.range m).image (φ^[·] q')),
        (SignType.sign (1 - fderiv ℝ φ^[N] z).det : ℤ) =
      SignType.sign (1 - P ^ N).det +
        m * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  -- The fixed point, of least period `1`, lies on neither orbit, and the two orbits are disjoint:
  -- `φ^[i] q = φ^[j] q'` with `j ≤ m` would give `q' = φ^[m - j + i] q`.
  have hpo {x : E} (hx : minimalPeriod φ x = m) (i : ℕ) : φ^[i] x ≠ p :=
    iterate_apply_ne_of_isFixedPt (by rw [hx]; exact hm) hp i
  have hoo {i j : ℕ} (hj : j ≤ m) : φ^[i] q ≠ φ^[j] q' := fun h ↦ by
    have hqm : φ^[m] q' = q' := hq' ▸ iterate_minimalPeriod
    refine hqq' (m - j + i) ?_
    rw [iterate_add_apply, h, ← iterate_add_apply, Nat.sub_add_cancel hj, hqm]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun i _ ↦ hpo hq i, fun i _ ↦ hpo hq' i⟩),
    Finset.sum_union (Finset.disjoint_left.2 fun z hz hz' ↦ by
      simp only [Finset.mem_image, Finset.mem_range] at hz hz'
      obtain ⟨i, -, rfl⟩ := hz
      obtain ⟨j, hj, h⟩ := hz'
      exact hoo hj.le h.symm),
    TauCeti.sum_sign_det_one_sub_fderiv_iterate_orbit hq hN hQ hφ,
    TauCeti.sum_sign_det_one_sub_fderiv_iterate_orbit hq' hN hQ' hφ',
    (hP.iterate hp N).fderiv]
  ring

/-- **The fixed-point index of an iterate near a fixed point and two periodic orbits.** Let `φ`
have a fixed point `p` and two points `q` and `q'` of least period `m ≥ 2` on distinct orbits, let
`m` divide `N`, and suppose that the points of `U` fixed by `φ^[N]` are `p` and the points
`φ^[i] q` and `φ^[i] q'`, `i < m`. If `φ` has derivative `P` at `p`, is differentiable along both
orbits, and `φ^[N]` has derivatives `Q` at `q` and `Q'` at `q'`, with `1 - Pᴺ`, `1 - Q` and
`1 - Q'` invertible, then the fixed-point index of `φ^[N]` on `U` is
`sign det (1 - Pᴺ) + m (sign det (1 - Q) + sign det (1 - Q'))`. -/
theorem fixedPointIndex_iterate_eq_sign_det_add_mul_add (φ : C(E, E)) {m N : ℕ} (hm : 1 < m)
    (hN : m ∣ N) {U : Opens E} {p q q' : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hq' : minimalPeriod φ q' = m) (hqq' : ∀ i, φ^[i] q ≠ q')
    (hU : {z | z ∈ U ∧ φ^[N] z = z} = insert p ((φ^[·] q) '' Iio m ∪ (φ^[·] q') '' Iio m))
    {P Q Q' : E →L[ℝ] E} (hP : HasFDerivAt φ P p) (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q))
    (hφ' : ∀ i, DifferentiableAt ℝ φ (φ^[i] q')) (hQ : HasFDerivAt φ^[N] Q q)
    (hQ' : HasFDerivAt φ^[N] Q' q') (hP' : (1 - P ^ N).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    ((⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - P ^ N).det +
        m * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  classical
  have hqN : φ^[N] q = q := (isPeriodicPt_iff_minimalPeriod_dvd.2 (hq ▸ hN)).eq
  have hqN' : φ^[N] q' = q' := (isPeriodicPt_iff_minimalPeriod_dvd.2 (hq' ▸ hN)).eq
  -- The fixed points are `p` and the points of the two orbits.
  set T : Finset E := insert p ((Finset.range m).image (φ^[·] q) ∪
    (Finset.range m).image (φ^[·] q')) with hT
  have hT' : (T : Set E) = {z | z ∈ U ∧ φ^[N] z = z} := by
    rw [hU]
    simp [hT, Set.image, Finset.coe_image]
  set f := (⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal
  have hmemT (z : U) (hz : f z = z) : (z : E) ∈ T := by
    rw [← Finset.mem_coe, hT']
    exact ⟨z.property, by simpa [f, Subtype.ext_iff] using hz⟩
  have hfin : {z | f z = z}.Finite :=
    (T.finite_toSet.preimage Subtype.val_injective.injOn).subset hmemT
  -- The derivatives of `φ^[N]` at the fixed points, and their nondegeneracy.
  have hdiff (z : E) (hz : z ∈ T) : HasFDerivAt φ^[N] (fderiv ℝ φ^[N] z) z ∧
      (1 - fderiv ℝ φ^[N] z).det ≠ 0 := by
    simp only [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · rw [(hP.iterate hp N).fderiv]
      exact ⟨hP.iterate hp N, hP'⟩
    · rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hqN hφ, hQ.fderiv]
      exact ⟨(TauCeti.differentiableAt_iterate_iterate_apply hφ N i).hasFDerivAt, hQd⟩
    · rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hqN' hφ', hQ'.fderiv]
      exact ⟨(TauCeti.differentiableAt_iterate_iterate_apply hφ' N i).hasFDerivAt, hQd'⟩
  rw [ContinuousMap.fixedPointIndex_eq_sum_sign_det f hfin (φ := φ^[N]) (fun _ ↦ rfl)
    (fun z hz ↦ (hdiff z (hmemT z hz)).1) (fun z hz ↦ (hdiff z (hmemT z hz)).2),
    ← sum_sign_det_insert_union hm hN hp hq hq' hqq' hP hφ hφ' hQ hQ', ← hT]
  -- Sum over the fixed points, read in `E`.
  have hmap : hfin.toFinset.map (Embedding.subtype (· ∈ U)) = T := by
    refine Finset.coe_injective ?_
    rw [hT', Finset.coe_map]
    ext z
    simp [f, and_comm]
  rw [← hmap, Finset.sum_map]
  simp only [Embedding.coe_subtype]

end ContinuousMap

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

/-- The fixed point `p₁` does not lie on the orbit of `q`. -/
theorem iterate_apply_ne (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    φ₁^[i] q ≠ p₁ :=
  iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq]; exact hH.two_le)
    hH.apply_right i

/-- The fixed point `p₁` does not lie on the orbit of `q'`. -/
theorem iterate_apply_ne' (hH : H.IsResonantBifurcation U n p₀ p₁ q q') (i : ℕ) :
    φ₁^[i] q' ≠ p₁ :=
  iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq']; exact hH.two_le)
    hH.apply_right i

/-- The orbits of `q` and `q'` are disjoint. -/
theorem iterate_apply_ne_iterate_apply (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {i j : ℕ}
    (hj : j ≤ n) : φ₁^[i] q ≠ φ₁^[j] q' := fun h ↦ by
  -- Otherwise `q' = φ₁^[n - j] (φ₁^[j] q') = φ₁^[n - j + i] q`.
  refine hH.iterate_ne (n - j + i) ?_
  have hq' : φ₁^[n] q' = q' := hH.minimalPeriod_eq' ▸ iterate_minimalPeriod
  rw [iterate_add_apply, h, ← iterate_add_apply, Nat.sub_add_cancel hj, hq']

/-- The only point of `U` fixed by `φ₀` is `p₀`. -/
theorem setOf_apply_left (hH : H.IsResonantBifurcation U n p₀ p₁ q q') :
    {z | z ∈ U ∧ φ₀ z = z} = {p₀} :=
  setOf_mem_and_apply_eq_of_iterate hH.setOf_left hH.apply_left

/-- The only point of `U` fixed by `φ₁` is `p₁`: the points of the two orbits have least period
`n ≥ 2`, so they are not fixed. -/
theorem setOf_apply_right (hH : H.IsResonantBifurcation U n p₀ p₁ q q') :
    {z | z ∈ U ∧ φ₁ z = z} = {p₁} := by
  ext z
  refine ⟨fun ⟨hzU, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · -- A fixed point of `φ₁` is a fixed point of `φ₁^[n]`, so it is `p₁` or on an orbit.
    have hz' : z ∈ {z | z ∈ U ∧ φ₁^[n] z = z} := ⟨hzU, iterate_fixed hz n⟩
    rw [hH.setOf_right] at hz'
    rcases hz' with h | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact h
    · exact (iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq]; exact hH.two_le)
        hz i rfl).elim
    · exact (iterate_apply_ne_of_isFixedPt (by rw [hH.minimalPeriod_eq']; exact hH.two_le)
        hz i rfl).elim
  · rw [Set.mem_singleton_iff] at hz
    exact hz ▸ ⟨hH.mem_right, hH.apply_right⟩

end IsResonantBifurcation

end Basic

namespace IsResonantBifurcation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {n : ℕ} {p₀ p₁ q q' : E}

/-- The index identity for the iterates `φ_τ^[N]`, for a multiple `N` of `n` whose fixed points in
`U` form a compact set along the homotopy and are, at `τ = 0` and `τ = 1`, those of
`φ_τ^[n]`. -/
private theorem sign_det_one_sub_pow_eq_add_mul_of_dvd
    (hH : H.IsResonantBifurcation U n p₀ p₁ q q') {N : ℕ} (hN : n ∣ N)
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[N] p.2 = p.2})
    (h₀ : {z | z ∈ U ∧ φ₀^[N] z = z} = {p₀})
    (h₁ : {z | z ∈ U ∧ φ₁^[N] z = z} = insert p₁ ((φ₁^[·] q) '' Iio n ∪ (φ₁^[·] q') '' Iio n))
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[N] Q q) (hQ' : HasFDerivAt φ₁^[N] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ N).det ≠ 0) (hP₁' : (1 - P₁ ^ N).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    (SignType.sign (1 - P₀ ^ N).det : ℤ) =
      SignType.sign (1 - P₁ ^ N).det +
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) := by
  have hG := ContinuousMap.fixedPointIndex_eq_of_homotopy
    ((H.iterate N).compContinuousMap U.subtypeVal) (by
      simpa only [compContinuousMap_apply, Opens.subtypeVal_apply, iterate_apply] using hK)
  -- At `τ = 0` the only fixed point is `p₀`.
  have h₀' : {z | (⟨φ₀^[N], φ₀.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal z = z} =
      {⟨p₀, hH.mem_left⟩} := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 h₀ z
  rwa [ContinuousMap.fixedPointIndex_eq_localFixedPointIndex _ h₀',
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₀^[N])
      (by simpa using iterate_fixed hH.apply_left N) (.of_forall fun _ ↦ by simp)
      (hP₀.iterate hH.apply_left N) hP₀',
    φ₁.fixedPointIndex_iterate_eq_sign_det_add_mul_add hH.two_le hN hH.apply_right
      hH.minimalPeriod_eq hH.minimalPeriod_eq' hH.iterate_ne h₁ hP₁ hd hd' hQ hQ' hP₁' hQd
      hQd'] at hG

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
        n * (SignType.sign (1 - Q).det + SignType.sign (1 - Q').det) :=
  hH.sign_det_one_sub_pow_eq_add_mul_of_dvd dvd_rfl hH.isCompact hH.setOf_left hH.setOf_right hP₀
    hP₁ hQ hQ' hd hd' hP₀' hP₁' hQd hQd'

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
    SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det :=
  -- A fixed point of `φ_τ` is a fixed point of `φ_τ^[n]`.
  H.sign_det_one_sub_eq_of_isCompact hH.isCompact (fun _ hp ↦ iterate_fixed hp n)
    hH.setOf_apply_left hH.setOf_apply_right hP₀ hP₁ hP₀' hP₁'

/-- **The index identity at a resonant bifurcation, for the iterates `φ_τ^[2 n]`.** Suppose
moreover that the points `(τ, z)` of `[0, 1] × U` with `φ_τ^[2 n] z = z` form a compact set and
that, at `τ = 0` and `τ = 1`, every point of `U` fixed by `φ_τ^[2 n]` is fixed by `φ_τ^[n]` (no
point of `U` has a least period dividing `2 n` but not `n`). Then, with the derivatives `P₀` and
`P₁` of `φ₀` and `φ₁` at the fixed points and `Q` and `Q'` of `φ₁^[n]` at `q` and `q'`,
nondegenerate as fixed points of the `2 n`-th iterates,

`sign det (1 - P₀ⁿ P₀ⁿ) = sign det (1 - P₁ⁿ P₁ⁿ) + n (sign det (1 - Q Q) + sign det (1 - Q' Q'))`.
-/
theorem sign_det_one_sub_pow_comp_pow_eq_add_mul (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det ≠ 0) (hP₁' : (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det ≠ 0)
    (hQd : (1 - Q ∘L Q).det ≠ 0) (hQd' : (1 - Q' ∘L Q').det ≠ 0) :
    (SignType.sign (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det : ℤ) =
      SignType.sign (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det +
        n * (SignType.sign (1 - Q ∘L Q).det + SignType.sign (1 - Q' ∘L Q').det) := by
  -- `φ^[2 n]` has derivative `Pⁿ Pⁿ = P²ⁿ` at a fixed point and `Q Q` at `q`.
  rw [← P₀.pow_two_mul_eq_comp] at hP₀'
  rw [← P₁.pow_two_mul_eq_comp] at hP₁'
  rw [← P₀.pow_two_mul_eq_comp, ← P₁.pow_two_mul_eq_comp]
  exact hH.sign_det_one_sub_pow_eq_add_mul_of_dvd (dvd_mul_left n 2) hK
    ((setOf_mem_and_iterate_mul_eq h₀).trans hH.setOf_left)
    ((setOf_mem_and_iterate_mul_eq h₁).trans hH.setOf_right) hP₀ hP₁
    (hQ.iterate_two_mul_of_iterate (hH.minimalPeriod_eq ▸ iterate_minimalPeriod))
    (hQ'.iterate_two_mul_of_iterate (hH.minimalPeriod_eq' ▸ iterate_minimalPeriod)) hd hd' hP₀'
    hP₁' hQd hQd'

/-- The sign arithmetic of the `2 n`-th iterates at a resonant bifurcation: if
`A = B + n (a b + (-a) b')` for nonzero signs and `n ≥ 2`, then `b' = b`. -/
private theorem signType_aux_two_mul {n : ℕ} (hn : 2 ≤ n) : ∀ A B a b b' : SignType, A ≠ 0 →
    B ≠ 0 → a ≠ 0 → b ≠ 0 → b' ≠ 0 →
    (A : ℤ) = B + n * (((a * b : SignType) : ℤ) + ((-a * b' : SignType) : ℤ)) → b' = b := by
  intro A B a b b'
  cases A <;> cases B <;> cases a <;> cases b <;> cases b' <;> simp <;> omega

/-- **The two orbits born at a resonant bifurcation have the same sign of `det (1 + Q)`**, under
the hypotheses of
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_comp_pow_eq_add_mul`:
`sign det (1 + Q') = sign det (1 + Q)`. Since `det (1 - Q Q) = det (1 - Q) det (1 + Q)` and the
orbits have opposite signs of `det (1 - Q)`, the index identity for the `2 n`-th iterates has last
term `n sign det (1 - Q) (sign det (1 + Q) - sign det (1 + Q'))`, of absolute value `2 n ≥ 4`
unless the two signs agree, while the difference of its first two terms is at most `2`. -/
theorem sign_det_one_add_eq_sign_det_one_add (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det ≠ 0) (hP₁' : (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det ≠ 0)
    (hQd : (1 - Q ∘L Q).det ≠ 0) (hQd' : (1 - Q' ∘L Q').det ≠ 0) :
    SignType.sign (1 + Q').det = SignType.sign (1 + Q).det := by
  have h₂ := hH.sign_det_one_sub_pow_comp_pow_eq_add_mul hK h₀ h₁ hP₀ hP₁ hQ hQ' hd hd' hP₀' hP₁'
    hQd hQd'
  -- The orbits have opposite signs of `det (1 - Q)`, by the index of the `n`-th iterates.
  have hneg := hH.sign_det_one_sub_eq_neg hP₀ hP₁ hQ hQ' hd hd'
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd')
  rw [ContinuousLinearMap.det_one_sub_comp_self Q, ContinuousLinearMap.det_one_sub_comp_self Q',
    sign_mul, sign_mul, hneg] at h₂
  exact signType_aux_two_mul hH.two_le _ _ _ _ _ (sign_ne_zero.2 hP₀') (sign_ne_zero.2 hP₁')
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd))
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hQd))
    (sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hQd')) h₂

/-- **The fixed point keeps the sign of `det (1 + P)`** at a resonant bifurcation of order
`n ≥ 3`, when the fixed points of `φ_τ^[2 n]` in `U` form a compact set along the homotopy and are,
at `τ = 0` and `τ = 1`, fixed by `φ_τ^[n]`: the derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at their
fixed points, with `1 - P₀ P₀` and `1 - P₁ P₁` invertible, have
`sign det (1 + P₁) = sign det (1 + P₀)`. Then `p₀` and `p₁` are also the only points of `U` fixed
by `φ₀^[2]` and `φ₁^[2]`, since the points of the two orbits have least period `n ≥ 3`, so the
index of `φ_τ^[2]` gives `sign det (1 - P₁ P₁) = sign det (1 - P₀ P₀)`, and
`det (1 - P P) = det (1 - P) det (1 + P)`. No derivatives along the two orbits are needed here;
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq` covers every order `n ≥ 2`. -/
theorem sign_det_one_add_eq_of_three_le (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hn : 3 ≤ n)
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0) (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det := by
  -- The only points of `U` fixed by `φ₀^[2]` and `φ₁^[2]` are `p₀` and `p₁`.
  have hset₀ : {z | z ∈ U ∧ φ₀^[2] z = z} = {p₀} := by
    refine Set.Subset.antisymm (fun z ⟨hz, h2⟩ ↦ ?_)
      (Set.singleton_subset_iff.2 ⟨hH.mem_left, iterate_fixed hH.apply_left 2⟩)
    rw [← hH.setOf_left]
    exact ⟨hz, h₀ z hz (IsPeriodicPt.mul_const h2 n).eq⟩
  have hset₁ : {z | z ∈ U ∧ φ₁^[2] z = z} = {p₁} := by
    refine Set.Subset.antisymm (fun z ⟨hz, h2⟩ ↦ ?_)
      (Set.singleton_subset_iff.2 ⟨hH.mem_right, iterate_fixed hH.apply_right 2⟩)
    have hzn : z ∈ {z | z ∈ U ∧ φ₁^[n] z = z} := ⟨hz, h₁ z hz (IsPeriodicPt.mul_const h2 n).eq⟩
    rw [hH.setOf_right] at hzn
    -- A point of either orbit has least period `n ≥ 3`, so it is not fixed by `φ₁^[2]`.
    have hper {x : E} (hx : minimalPeriod φ₁ x = n) (i : ℕ)
        (h : IsPeriodicPt φ₁ 2 (φ₁^[i] x)) : False := by
      have hdvd := h.minimalPeriod_dvd
      rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)), hx]
        at hdvd
      exact absurd (Nat.le_of_dvd two_pos hdvd) (by omega)
    rcases hzn with h | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · exact h
    · exact (hper hH.minimalPeriod_eq i h2).elim
    · exact (hper hH.minimalPeriod_eq' i h2).elim
  -- The index of `φ_τ^[2]` gives `sign det (1 - P₁ P₁) = sign det (1 - P₀ P₀)`.
  have h₂ := (H.iterate 2).sign_det_one_sub_eq_of_isCompact hK
    (fun p hp ↦ (IsPeriodicPt.mul_const (by rwa [iterate_apply] at hp :
      (fun z ↦ H (p.1, z))^[2] p.2 = p.2) n).eq) hset₀ hset₁
    (hP₀.comp_self_of_apply_eq hH.apply_left) (hP₁.comp_self_of_apply_eq hH.apply_right) hP₀' hP₁'
  -- The fixed point keeps the sign of `det (1 - P)`, by the index of `φ_τ`.
  have h₁' := hH.sign_det_one_sub_eq hP₀ hP₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
  exact ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hP₁' h₂ h₁'

/-- **The fixed point keeps the sign of `det (1 + P)`** at a resonant bifurcation of any order
`n`, when the fixed points of `φ_τ^[2 n]` in `U` form a compact set along the homotopy and are,
at `τ = 0` and `τ = 1`, fixed by `φ_τ^[n]`: the derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at their
fixed points, with `1 - P₀ P₀` and `1 - P₁ P₁` invertible, have
`sign det (1 + P₁) = sign det (1 + P₀)`, for a map `φ₁` differentiable along the two orbits, with
nondegenerate derivatives `Q` and `Q'` of `φ₁^[n]` at `q` and `q'`. For `n ≥ 3` this is
`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_add_eq_of_three_le`. For `n = 2` the
index of the `n`-th iterates gives `sign det (1 - P₁ P₁) = sign det (1 - P₀ P₀)`
(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_pow_eq`), and the index of `φ_τ`
gives `sign det (1 - P₁) = sign det (1 - P₀)`
(`ContinuousMap.Homotopy.IsResonantBifurcation.sign_det_one_sub_eq`), while
`det (1 - P P) = det (1 - P) det (1 + P)`. -/
theorem sign_det_one_add_eq (hH : H.IsResonantBifurcation U n p₀ p₁ q q')
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ H (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    {P₀ P₁ Q Q' : E →L[ℝ] E} (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hd : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hd' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0) (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det := by
  rcases Nat.lt_or_eq_of_le hH.two_le with hn | rfl
  · exact hH.sign_det_one_add_eq_of_three_le hn hK h₀ h₁ hP₀ hP₁ hP₀' hP₁'
  · -- For `n = 2` the `n`-th iterates are the second iterates.
    have hsq (P : E →L[ℝ] E) : P ^ 2 = P ∘L P := by
      rw [sq, ContinuousLinearMap.mul_def]
    have h₂ := hH.sign_det_one_sub_pow_eq hP₀ hP₁ hQ hQ' hd hd' (hsq P₀ ▸ hP₀') (hsq P₁ ▸ hP₁')
      hQd hQd'
    rw [hsq, hsq] at h₂
    exact ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hP₁' h₂
      (hH.sign_det_one_sub_eq hP₀ hP₁ (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
        (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁'))

end IsResonantBifurcation

end ContinuousMap.Homotopy
