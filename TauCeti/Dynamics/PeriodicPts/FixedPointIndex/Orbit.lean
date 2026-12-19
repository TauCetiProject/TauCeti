/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.Dynamics.PeriodicPts.FDeriv
import TauCeti.Logic.Function.Iterate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.ContinuousMap.Basic

/-!
# The fixed-point index of an iterate near periodic orbits

Let `E` be a finite-dimensional real normed space and `φ : E → E` a continuous map with a fixed
point `p` and periodic orbits `q, φ q, …, φ^[m - 1] q` of least period `m ≥ 2`. If these are the
only points of an open set `U` fixed by `φ^[N]`, for a multiple `N` of `m`, and they are
nondegenerate, then the fixed-point index (`ContinuousMap.fixedPointIndex`) of `φ^[N]` on `U` is
their signed count (`ContinuousMap.fixedPointIndex_eq_sum_sign_det`). All points of an orbit
contribute the same sign, since `det (1 - d(φ^[N]))` is constant along a periodic orbit
(`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`). So, with `P` the derivative of `φ` at
`p` and `Q` that of `φ^[N]` at `q`, the index is

`i(φ^[N], U) = sign det (1 - Pᴺ) + m sign det (1 - Q)`

for one orbit (`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul`) and

`i(φ^[N], U) = sign det (1 - Pᴺ) + m (sign det (1 - Q) + sign det (1 - Q'))`

for two distinct orbits, through `q` and `q'`
(`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`). These are the index
computations behind the bifurcations of periodic orbits at a fixed point: the transcritical
resonance (`ContinuousMap.Homotopy.IsTranscritical`), the resonant bifurcation
(`ContinuousMap.Homotopy.IsResonantBifurcation`) and the crossing of a pair of orbits
(`ContinuousMap.Homotopy.IsOrbitPairCrossing`).

## Main results

* `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul`: the fixed-point index of `φ^[N]`,
  for a multiple `N` of `m`, near a fixed point and one nondegenerate orbit of period `m`.
* `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`: the same near a fixed point and
  two nondegenerate orbits of period `m`.
* `ContinuousMap.fixedPointIndex_iterate_comp_iterate_eq_sign_det_add_mul` and
  `ContinuousMap.fixedPointIndex_iterate_comp_iterate_eq_sign_det_add_mul_add`: the same for
  `φ^[m] ∘ φ^[m]`, when its fixed points in `U` are those of `φ^[m]`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

open Function Set TopologicalSpace

namespace ContinuousMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The fixed-point index of an iterate near a fixed point and a periodic orbit.** Let `φ` have a
fixed point `p` and a point `q` of least period `m ≥ 2`, let `m` divide `N`, and suppose that the
points of `U` fixed by `φ^[N]` are `p` and the orbit `φ^[i] q`, `i < m`. If `φ` has derivative `P`
at `p`, is differentiable along the orbit, and `φ^[N]` has derivative `Q` at `q`, with `1 - Pᴺ` and
`1 - Q` invertible, then the fixed-point index of `φ^[N]` on `U` is
`sign det (1 - Pᴺ) + m sign det (1 - Q)`. -/
theorem fixedPointIndex_iterate_eq_sign_det_add_mul (φ : C(E, E)) {m N : ℕ} (hm : 1 < m)
    (hN : m ∣ N) {U : Opens E} {p q : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hU : {z | z ∈ U ∧ φ^[N] z = z} = insert p (range fun i : Fin m ↦ φ^[i] q))
    {P Q : E →L[ℝ] E} (hP : HasFDerivAt φ P p) (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q))
    (hQ : HasFDerivAt φ^[N] Q q) (hP' : (1 - P ^ N).det ≠ 0) (hQ' : (1 - Q).det ≠ 0) :
    ((⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - P ^ N).det + m * SignType.sign (1 - Q).det := by
  classical
  set f : C(U, E) := (⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal
  have hmem (z : E) (hz : z ∈ insert p (range fun i : Fin m ↦ φ^[i] q)) : z ∈ U ∧ φ^[N] z = z :=
    (Set.ext_iff.1 hU z).2 hz
  have hpU := (hmem p (mem_insert _ _)).1
  -- The points of the orbit, as points of `U`.
  let o : Fin m → U := fun i ↦ ⟨φ^[i] q, (hmem _ (mem_insert_of_mem _ ⟨i, rfl⟩)).1⟩
  have ho : Injective o := fun i j hij ↦ Fin.ext <|
    iterate_injOn_Iio_minimalPeriod (f := φ) (by simp [hq]) (by simp [hq])
      (congrArg Subtype.val hij)
  -- The fixed point `p`, of least period `1`, is not on the orbit, of least period `m > 1`.
  have hpo : (⟨p, hpU⟩ : U) ∉ Finset.univ.image o := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i hi ↦ iterate_apply_ne_of_isFixedPt (hq ▸ hm) hp i (congrArg Subtype.val hi)
  have hfix : {z | f z = z} = ↑(insert ⟨p, hpU⟩ (Finset.univ.image o)) := by
    ext z
    have h := Set.ext_iff.1 hU z
    simp only [mem_ofPred_eq, mem_insert_iff, mem_range, SetLike.coe_mem, true_and] at h
    simp only [mem_ofPred_eq, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, image_univ,
      mem_insert_iff, mem_range, Subtype.ext_iff, o]
    exact h
  -- `φ^[N]` is differentiable along the orbit, and `det (1 - d(φ^[N]))` is constant there.
  have hqN : φ^[N] q = q := (isPeriodicPt_iff_minimalPeriod_dvd.2 (hq ▸ hN)).eq
  have hdiff (i : ℕ) : DifferentiableAt ℝ φ^[N] (φ^[i] q) :=
    TauCeti.differentiableAt_iterate_iterate_apply hφ N i
  have hdet (i : ℕ) : (1 - fderiv ℝ φ^[N] (φ^[i] q)).det = (1 - Q).det := by
    rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hqN hφ, hQ.fderiv]
  -- Every fixed point of `φ^[N]` in `U`, `p` or a point of the orbit, is nondegenerate.
  have hfp (x : U) (hx : f x = x) :
      HasFDerivAt φ^[N] (fderiv ℝ φ^[N] x) x ∧ (1 - fderiv ℝ φ^[N] x).det ≠ 0 := by
    obtain hx | ⟨i, hi⟩ : (x : E) = p ∨ ∃ i : Fin m, φ^[i] q = x := by
      simpa [eq_comm] using (Set.ext_iff.1 hU x).1 ⟨x.property, hx⟩
    · exact hx ▸ ⟨(hP.iterate hp N).differentiableAt.hasFDerivAt, (hP.iterate hp N).fderiv ▸ hP'⟩
    · exact hi ▸ ⟨(hdiff i).hasFDerivAt, (hdet i).symm ▸ hQ'⟩
  rw [f.fixedPointIndex_eq_sum_sign_det (hfix ▸ Finset.finite_toSet _) (φ := φ^[N])
    (f' := fderiv ℝ φ^[N]) (fun _ ↦ rfl) (fun x hx ↦ (hfp x hx).1) fun x hx ↦ (hfp x hx).2]
  simp only [hfix, Finset.finite_toSet_toFinset]
  rw [Finset.sum_insert hpo, Finset.sum_image fun i _ j _ hij ↦ ho hij, (hP.iterate hp N).fderiv]
  simp [o, hdet]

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
  -- The fixed point, of least period `1`, lies on neither orbit, and the two orbits are disjoint.
  have hpo {x : E} (hx : minimalPeriod φ x = m) (i : ℕ) : φ^[i] x ≠ p :=
    iterate_apply_ne_of_isFixedPt (by rw [hx]; exact hm) hp i
  have hoo {i j : ℕ} (hj : j ≤ m) : φ^[i] q ≠ φ^[j] q' :=
    iterate_apply_ne_iterate_apply_of_isPeriodicPt (hq' ▸ isPeriodicPt_minimalPeriod φ q') hqq' hj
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


/-- **The fixed-point index of `φ^[m] ∘ φ^[m]` near a fixed point and a periodic orbit.** With the
hypotheses of `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul` for `N = m`, and when
every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`, the fixed point counts with the sign of
`det (1 - Pᵐ Pᵐ)` and each point of the orbit with that of `det (1 - Q Q)`, where `Q` is the
derivative of `φ^[m]` at `q`. -/
theorem fixedPointIndex_iterate_comp_iterate_eq_sign_det_add_mul (φ : C(E, E)) {m : ℕ}
    (hm : 1 < m) {U : Opens E} {p q : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hU : {z | z ∈ U ∧ φ^[m] z = z} = insert p (range fun i : Fin m ↦ φ^[i] q))
    (h : ∀ z ∈ U, φ^[2 * m] z = z → φ^[m] z = z) {P Q : E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) (hQ : HasFDerivAt φ^[m] Q q)
    (hP' : (1 - (P ^ m) ∘L (P ^ m)).det ≠ 0) (hQ' : (1 - Q ∘L Q).det ≠ 0) :
    (((⟨φ^[m], φ.continuous.iterate m⟩ : C(E, E)).comp
        ⟨φ^[m], φ.continuous.iterate m⟩).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P ^ m) ∘L (P ^ m)).det + m * SignType.sign (1 - Q ∘L Q).det := by
  -- `φ^[m] ∘ φ^[m]` is `φ^[2 m]`, with derivatives `Pᵐ Pᵐ = P²ᵐ` at `p` and `Q Q` at `q`.
  rw [← P.pow_two_mul_eq_comp] at hP' ⊢
  rw [φ.mk_iterate_comp_mk_iterate, ← two_mul]
  exact fixedPointIndex_iterate_eq_sign_det_add_mul φ hm (dvd_mul_left m 2) hp hq
    ((setOf_mem_and_iterate_mul_eq h).trans hU) hP hφ
    (hQ.iterate_two_mul_of_iterate (hq ▸ iterate_minimalPeriod)) hP' hQ'

/-- **The fixed-point index of `φ^[m] ∘ φ^[m]` near a fixed point and two periodic orbits.** With
the hypotheses of `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add` for `N = m`, and
when every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`, the fixed point counts with the
sign of `det (1 - Pᵐ Pᵐ)` and each point of the orbits of `q` and `q'` with that of
`det (1 - Q Q)` and `det (1 - Q' Q')`, where `Q` and `Q'` are the derivatives of `φ^[m]` at `q` and
`q'`. -/
theorem fixedPointIndex_iterate_comp_iterate_eq_sign_det_add_mul_add (φ : C(E, E)) {m : ℕ}
    (hm : 1 < m) {U : Opens E} {p q q' : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hq' : minimalPeriod φ q' = m) (hqq' : ∀ i, φ^[i] q ≠ q')
    (hU : {z | z ∈ U ∧ φ^[m] z = z} = insert p ((φ^[·] q) '' Iio m ∪ (φ^[·] q') '' Iio m))
    (h : ∀ z ∈ U, φ^[2 * m] z = z → φ^[m] z = z) {P Q Q' : E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) (hφ' : ∀ i, DifferentiableAt ℝ φ (φ^[i] q'))
    (hQ : HasFDerivAt φ^[m] Q q) (hQ' : HasFDerivAt φ^[m] Q' q')
    (hPd : (1 - (P ^ m) ∘L (P ^ m)).det ≠ 0) (hQd : (1 - Q ∘L Q).det ≠ 0)
    (hQd' : (1 - Q' ∘L Q').det ≠ 0) :
    (((⟨φ^[m], φ.continuous.iterate m⟩ : C(E, E)).comp
        ⟨φ^[m], φ.continuous.iterate m⟩).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P ^ m) ∘L (P ^ m)).det +
        m * (SignType.sign (1 - Q ∘L Q).det + SignType.sign (1 - Q' ∘L Q').det) := by
  -- `φ^[m] ∘ φ^[m]` is `φ^[2 m]`, with derivatives `Pᵐ Pᵐ = P²ᵐ` at `p` and `Q Q` at `q`.
  rw [← P.pow_two_mul_eq_comp] at hPd ⊢
  rw [φ.mk_iterate_comp_mk_iterate, ← two_mul]
  exact φ.fixedPointIndex_iterate_eq_sign_det_add_mul_add hm (dvd_mul_left m 2) hp hq hq' hqq'
    ((setOf_mem_and_iterate_mul_eq h).trans hU) hP hφ hφ'
    (hQ.iterate_two_mul_of_iterate (hq ▸ iterate_minimalPeriod))
    (hQ'.iterate_two_mul_of_iterate (hq' ▸ iterate_minimalPeriod)) hPd hQd hQd'

end ContinuousMap
