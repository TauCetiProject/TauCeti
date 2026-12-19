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
point `p` and finitely many periodic orbits `q, φ q, …, φ^[m - 1] q` of least period `m ≥ 2`. If
these are the only points of an open set `U` fixed by `φ^[N]`, for a multiple `N` of `m`, and they
are nondegenerate, then the fixed-point index (`ContinuousMap.fixedPointIndex`) of `φ^[N]` on `U` is
their signed count (`ContinuousMap.fixedPointIndex_eq_sum_sign_det`). All points of an orbit
contribute the same sign, since `det (1 - d(φ^[N]))` is constant along a periodic orbit
(`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`). So, with `P` the derivative of `φ` at
`p` and `Q k` that of `φ^[N]` at the point `q k` of the `k`-th orbit, the index is

`i(φ^[N], U) = sign det (1 - Pᴺ) + m ∑ₖ sign det (1 - Q k)`

(`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_sum`). In particular it is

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

* `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_sum`: the fixed-point index of
  `φ^[N]`, for a multiple `N` of `m`, near a fixed point and finitely many pairwise distinct
  nondegenerate orbits of period `m`.
* `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul` and
  `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`: the same near a fixed point and
  one, respectively two, nondegenerate orbits of period `m`.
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

/-- The signs of the fixed points of `φ^[N]` near a fixed point `p` and finitely many pairwise
distinct orbits of least period `m ≥ 2` dividing `N`, summed: the fixed point and the `m` points of
each orbit. -/
private theorem sum_sign_det_insert_biUnion [DecidableEq E] {φ : E → E} {ι : Type*} [Fintype ι]
    {m N : ℕ} (hm : 1 < m) (hN : m ∣ N) {p : E} {q : ι → E} (hp : φ p = p)
    (hq : ∀ k, minimalPeriod φ (q k) = m) (hqq : Pairwise fun k l ↦ ∀ i, φ^[i] (q k) ≠ q l)
    {P : E →L[ℝ] E} {Q : ι → E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ k i, DifferentiableAt ℝ φ (φ^[i] (q k))) (hQ : ∀ k, HasFDerivAt φ^[N] (Q k) (q k)) :
    ∑ z ∈ insert p (Finset.univ.biUnion fun k ↦ (Finset.range m).image (φ^[·] (q k))),
        (SignType.sign (1 - fderiv ℝ φ^[N] z).det : ℤ) =
      SignType.sign (1 - P ^ N).det + m * ∑ k, (SignType.sign (1 - Q k).det : ℤ) := by
  have hper (k : ι) : q k ∈ periodicPts φ :=
    minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [hq k]; omega)
  -- The fixed point, of least period `1`, lies on no orbit, and the orbits are pairwise disjoint.
  rw [Finset.sum_insert (by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, not_exists,
        not_and]
      exact fun k i _ ↦ iterate_apply_ne_of_isFixedPt (by rw [hq k]; exact hm) hp i),
    Finset.sum_biUnion fun k _ l _ hkl ↦ Finset.disjoint_left.2 fun z hz hz' ↦ by
      simp only [Finset.mem_image] at hz hz'
      obtain ⟨i, -, rfl⟩ := hz
      obtain ⟨j, -, h⟩ := hz'
      exact iterate_apply_ne_iterate_apply_of_mem_periodicPts (hper l) (hqq hkl) i j h.symm,
    (hP.iterate hp N).fderiv, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
    TauCeti.sum_sign_det_one_sub_fderiv_iterate_orbit (hq k) hN (hQ k) (hφ k))

/-- **The fixed-point index of an iterate near a fixed point and finitely many periodic orbits.**
Let `φ` have a fixed point `p` and points `q k`, `k : ι`, of least period `m ≥ 2` on pairwise
distinct orbits, let `m` divide `N`, and suppose that the points of `U` fixed by `φ^[N]` are `p`
and the points `φ^[i] (q k)`, `i < m`. If `φ` has derivative `P` at `p`, is differentiable along
the orbits, and `φ^[N]` has derivative `Q k` at `q k`, with `1 - Pᴺ` and every `1 - Q k`
invertible, then the fixed-point index of `φ^[N]` on `U` is
`sign det (1 - Pᴺ) + m ∑ₖ sign det (1 - Q k)`. -/
theorem fixedPointIndex_iterate_eq_sign_det_add_mul_sum (φ : C(E, E)) {ι : Type*} [Fintype ι]
    {m N : ℕ} (hm : 1 < m) (hN : m ∣ N) {U : Opens E} {p : E} {q : ι → E} (hp : φ p = p)
    (hq : ∀ k, minimalPeriod φ (q k) = m) (hqq : Pairwise fun k l ↦ ∀ i, φ^[i] (q k) ≠ q l)
    (hU : {z | z ∈ U ∧ φ^[N] z = z} = insert p (⋃ k, (φ^[·] (q k)) '' Iio m))
    {P : E →L[ℝ] E} {Q : ι → E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ k i, DifferentiableAt ℝ φ (φ^[i] (q k))) (hQ : ∀ k, HasFDerivAt φ^[N] (Q k) (q k))
    (hP' : (1 - P ^ N).det ≠ 0) (hQ' : ∀ k, (1 - Q k).det ≠ 0) :
    ((⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - P ^ N).det + m * ∑ k, (SignType.sign (1 - Q k).det : ℤ) := by
  classical
  -- The fixed points are `p` and the points of the orbits.
  set T : Finset E := insert p (Finset.univ.biUnion fun k ↦ (Finset.range m).image (φ^[·] (q k)))
    with hT
  have hT' : (T : Set E) = {z | z ∈ U ∧ φ^[N] z = z} := by
    rw [hU]
    ext z
    simp [hT]
  set f := (⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal
  have hmemT (z : U) (hz : f z = z) : (z : E) ∈ T := by
    rw [← Finset.mem_coe, hT']
    exact ⟨z.property, by simpa [f, Subtype.ext_iff] using hz⟩
  have hfin : {z | f z = z}.Finite :=
    (T.finite_toSet.preimage Subtype.val_injective.injOn).subset hmemT
  -- The derivatives of `φ^[N]` at the fixed points, and their nondegeneracy.
  have hdiff (z : E) (hz : z ∈ T) : HasFDerivAt φ^[N] (fderiv ℝ φ^[N] z) z ∧
      (1 - fderiv ℝ φ^[N] z).det ≠ 0 := by
    simp only [hT, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨k, i, -, rfl⟩
    · rw [(hP.iterate hp N).fderiv]
      exact ⟨hP.iterate hp N, hP'⟩
    · have hqN : φ^[N] (q k) = q k := (isPeriodicPt_iff_minimalPeriod_dvd.2 (hq k ▸ hN)).eq
      rw [TauCeti.det_one_sub_fderiv_iterate_iterate_apply hqN (hφ k), (hQ k).fderiv]
      exact ⟨(TauCeti.differentiableAt_iterate_iterate_apply (hφ k) N i).hasFDerivAt, hQ' k⟩
  rw [ContinuousMap.fixedPointIndex_eq_sum_sign_det f hfin (φ := φ^[N]) (fun _ ↦ rfl)
    (fun z hz ↦ (hdiff z (hmemT z hz)).1) (fun z hz ↦ (hdiff z (hmemT z hz)).2),
    ← sum_sign_det_insert_biUnion hm hN hp hq hqq hP hφ hQ, ← hT]
  -- Sum over the fixed points, read in `E`.
  have hmap : hfin.toFinset.map (Embedding.subtype (· ∈ U)) = T := by
    refine Finset.coe_injective ?_
    rw [hT', Finset.coe_map]
    ext z
    simp [f, and_comm]
  rw [← hmap, Finset.sum_map]
  simp only [Embedding.coe_subtype]

/-- **The fixed-point index of an iterate near a fixed point and a periodic orbit.** Let `φ` have a
fixed point `p` and a point `q` of least period `m ≥ 2`, let `m` divide `N`, and suppose that the
points of `U` fixed by `φ^[N]` are `p` and the orbit `φ^[i] q`, `i < m`. If `φ` has derivative `P`
at `p`, is differentiable along the orbit, and `φ^[N]` has derivative `Q` at `q`, with `1 - Pᴺ` and
`1 - Q` invertible, then the fixed-point index of `φ^[N]` on `U` is
`sign det (1 - Pᴺ) + m sign det (1 - Q)`. This is
`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_sum` for one orbit. -/
theorem fixedPointIndex_iterate_eq_sign_det_add_mul (φ : C(E, E)) {m N : ℕ} (hm : 1 < m)
    (hN : m ∣ N) {U : Opens E} {p q : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hU : {z | z ∈ U ∧ φ^[N] z = z} = insert p (range fun i : Fin m ↦ φ^[i] q))
    {P Q : E →L[ℝ] E} (hP : HasFDerivAt φ P p) (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q))
    (hQ : HasFDerivAt φ^[N] Q q) (hP' : (1 - P ^ N).det ≠ 0) (hQ' : (1 - Q).det ≠ 0) :
    ((⟨φ^[N], φ.continuous.iterate N⟩ : C(E, E)).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - P ^ N).det + m * SignType.sign (1 - Q).det := by
  rw [φ.fixedPointIndex_iterate_eq_sign_det_add_mul_sum (ι := Unit) (q := fun _ ↦ q)
    (Q := fun _ ↦ Q) hm hN hp (fun _ ↦ hq) Subsingleton.pairwise
    (hU.trans (by rw [iUnion_const]; congr 1; ext z; simp [Fin.exists_iff])) hP (fun _ ↦ hφ)
    (fun _ ↦ hQ) hP' fun _ ↦ hQ', Fintype.sum_unique]

/-- **The fixed-point index of an iterate near a fixed point and two periodic orbits.** Let `φ`
have a fixed point `p` and two points `q` and `q'` of least period `m ≥ 2` on distinct orbits, let
`m` divide `N`, and suppose that the points of `U` fixed by `φ^[N]` are `p` and the points
`φ^[i] q` and `φ^[i] q'`, `i < m`. If `φ` has derivative `P` at `p`, is differentiable along both
orbits, and `φ^[N]` has derivatives `Q` at `q` and `Q'` at `q'`, with `1 - Pᴺ`, `1 - Q` and
`1 - Q'` invertible, then the fixed-point index of `φ^[N]` on `U` is
`sign det (1 - Pᴺ) + m (sign det (1 - Q) + sign det (1 - Q'))`. This is
`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_sum` for two orbits. -/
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
  -- No iterate of `q'` is `q` either, since the orbit of `q` misses that of `q'`.
  have hq'q (i : ℕ) : φ^[i] q' ≠ q := fun h ↦
    iterate_apply_ne_iterate_apply_of_mem_periodicPts
      (minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [hq']; omega)) hqq' 0 i h.symm
  rw [φ.fixedPointIndex_iterate_eq_sign_det_add_mul_sum (q := ![q, q']) (Q := ![Q, Q']) hm hN hp
    (Fin.forall_fin_two.2 ⟨hq, hq'⟩) (fun k l hkl ↦ by
      fin_cases k <;> fin_cases l
      exacts [absurd rfl hkl, hqq', hq'q, absurd rfl hkl])
    (hU.trans (by congr 1; ext z; simp [Fin.exists_fin_two])) hP (Fin.forall_fin_two.2 ⟨hφ, hφ'⟩)
    (Fin.forall_fin_two.2 ⟨hQ, hQ'⟩) hP' (Fin.forall_fin_two.2 ⟨hQd, hQd'⟩), Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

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
