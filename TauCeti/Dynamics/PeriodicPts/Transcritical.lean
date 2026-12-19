/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant
public import TauCeti.Topology.Homotopy.Homotopic.Iterate

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Data.SignType.Basic
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Logic.Function.Iterate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

/-!
# The signs of a periodic orbit crossing a fixed point

Let `E` be a finite-dimensional real normed space and `φ : E → E` a continuous map with a fixed
point `p` and a periodic orbit `q, φ q, …, φ^[m - 1] q` of least period `m ≥ 2`. If these are the
only points of an open set `U` fixed by `φ^[m]`, `φ` is differentiable at `p` and along the orbit,
and `1 - Pᵐ` and `1 - Q` are invertible, then the fixed-point index of `φ^[m]` on `U` is the signed
count

`i(φ^[m], U) = sign det (1 - Pᵐ) + m sign det (1 - Q)`

(`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul`), where `P` is the derivative of `φ`
at `p`, so that `Pᵐ` is the derivative of `φ^[m]` there, and `Q` is the derivative of `φ^[m]` at
`q`. Every point of the orbit contributes the same sign, since `det (1 - d(φ^[m]))` is constant
along a periodic orbit (`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`). The same holds
for `φ^[N]` for every multiple `N` of `m` whose fixed points in `U` are these.

A *transcritical resonance* of period `m` on `U` (`ContinuousMap.Homotopy.IsTranscritical`) is a
homotopy from `φ₀^[m]` to `φ₁^[m]`, for instance the iterates of a homotopy `φ_τ` of maps,
whose fixed points stay in a compact subset of `[0, 1] × U`, such that at both ends the points of
`U` fixed by the `m`-th iterate are a fixed point and one orbit of least period `m`.
This is the generic bifurcation of an area-preserving map of the plane at a fixed point whose
return map passes through a primitive cube root of unity: an orbit of period `3` shrinks onto the
fixed point, crosses it and re-emerges on the other side (Meyer). The fixed-point index of the
`m`-th iterate does not change along the homotopy (`ContinuousMap.fixedPointIndex_eq_of_homotopy`),
so

`sign det (1 - P₀ᵐ) + m sign det (1 - Q₀) = sign det (1 - P₁ᵐ) + m sign det (1 - Q₁)`

(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`). Every sign here is
`±1` and `m ≥ 2`, so both sides split:

* `sign det (1 - Q₁) = sign det (1 - Q₀)`: the orbit keeps its sign as it passes through the
  fixed point (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`);
* `sign det (1 - P₁ᵐ) = sign det (1 - P₀ᵐ)`: so does the fixed point, as a fixed point of the
  `m`-th iterate (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`).

The index of the `m`-th iterates does not see the sign of `det (1 + Q)`, but that of the `2 m`-th
iterates, which counts the double covers, does. Suppose that the fixed points of the square
`z ↦ H (τ, H (τ, z))` of the homotopy in `[0, 1] × U` form a compact set and that, at both ends,
every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`. The derivative of `φ^[2 m]` at `q` is
`Q Q`, so

`sign det (1 - P₀ᵐ P₀ᵐ) + m sign det (1 - Q₀ Q₀) = sign det (1 - P₁ᵐ P₁ᵐ) + m sign det (1 - Q₁ Q₁)`

(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_comp_pow_add_mul_eq`), which splits
in the same way. With `det (1 - Q Q) = det (1 - Q) det (1 + Q)` and the first identity this gives
`sign det (1 + Q₁) = sign det (1 + Q₀)`
(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq`), for every `m ≥ 2`.

The indices of the `m`-th and `2 m`-th iterates do not see the signs of `det (1 ∓ P)` of the fixed
point itself. When the homotopy of `m`-th iterates is `τ ↦ φ_τ^[m]` for a homotopy `Ψ` of maps
(`ContinuousMap.Homotopy.iterate`), the fixed point is the only point of `U` fixed by `φ_τ` at
either end (`ContinuousMap.Homotopy.IsTranscritical.setOf_apply_left`), and, for `m ≥ 3` and under
the hypotheses on the `2 m`-th iterates, the only one fixed by `φ_τ^[2]`
(`ContinuousMap.Homotopy.IsTranscritical.setOf_iterate_two_left`), since the points of the orbit
have least period `m`. The indices of `φ_τ` and of `φ_τ^[2]` then give

`sign det (1 - P₁) = sign det (1 - P₀)` and `sign det (1 + P₁) = sign det (1 + P₀)`

(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq_of_iterate`,
`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq_of_iterate`); for `m = 2` the second
comes instead from the sign of `det (1 - P²)` that the index of the `m`-th iterates gives.

For a periodic orbit or a fixed point of an area-preserving surface map these signs are the
labels of its orbit torus in a transcritical resonance, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsTranscritical`: a homotopy of `m`-th iterates, with compact fixed set,
  whose fixed points at both ends are one fixed point and one orbit of least period `m`. The
  motivating example is a periodic orbit of period `m` crossing a fixed point, but the structure
  does not require a crossing.

## Main results

* `ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul`: the fixed-point index of `φ^[N]`,
  for a multiple `N` of `m`, near a fixed point and one nondegenerate orbit of period `m`.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`: the index identity.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`: the orbit keeps its sign.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`: the fixed point keeps the sign
  of its `m`-th iterate.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_comp_pow_add_mul_eq`: the index
  identity for the `2 m`-th iterates.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq`: the orbit keeps the sign of
  `det (1 + Q)`.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq_of_iterate`,
  `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq_of_iterate`: for the iterates of a
  homotopy of maps, the fixed point keeps the signs of `det (1 - P)` and `det (1 + P)`.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95--107.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold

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
  have hq_mem : q ∈ periodicPts φ := minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)
  have ho : Injective o := fun i j hij ↦ Fin.ext <|
    iterate_injOn_Iio_minimalPeriod (f := φ) (by simp [hq]) (by simp [hq])
      (congrArg Subtype.val hij)
  -- The fixed point `p`, of least period `1`, is not on the orbit, of least period `m > 1`.
  have hpo : (⟨p, hpU⟩ : U) ∉ Finset.univ.image o := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h₁ : minimalPeriod φ (φ^[i] q) = m := by rw [minimalPeriod_apply_iterate hq_mem, hq]
    have h₂ : minimalPeriod φ p = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 hp
    rw [show φ^[i] q = p from congrArg Subtype.val hi, h₂] at h₁
    omega
  have hfix : {z | f z = z} = ↑(insert ⟨p, hpU⟩ (Finset.univ.image o)) := by
    ext z
    have h := Set.ext_iff.1 hU z
    simp only [mem_ofPred_eq, mem_insert_iff, mem_range, SetLike.coe_mem, true_and] at h
    simp only [mem_ofPred_eq, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, image_univ,
      mem_insert_iff, mem_range, Subtype.ext_iff, o]
    exact h
  -- `φ^[N]` is differentiable along the orbit, and `det (1 - d(φ^[N]))` is constant there.
  have hdiff (i : ℕ) : DifferentiableAt ℝ φ^[N] (φ^[i] q) :=
    mdifferentiableAt_iff_differentiableAt.1 <| TauCeti.mdifferentiableAt_iterate fun j _ ↦ by
      rw [← iterate_add_apply]
      exact (hφ (j + i)).mdifferentiableAt
  have hdet (i : ℕ) : (1 - fderiv ℝ φ^[N] (φ^[i] q)).det = (1 - Q).det := by
    have h := TauCeti.det_id_sub_fixedPointDerivative_apply_iterate (I := 𝓘(ℝ, E))
      (isPeriodicPt_iff_minimalPeriod_dvd.2 (hq ▸ hN) : IsPeriodicPt φ N q)
      (fun j ↦ (hφ j).mdifferentiableAt) i
    rw [TauCeti.det_id_sub_fixedPointDerivative_modelSpace,
      TauCeti.det_id_sub_fixedPointDerivative_modelSpace, hQ.fderiv] at h
    simpa [ContinuousLinearMap.det, Module.End.one_eq_id] using h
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

end ContinuousMap

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)} {m : ℕ}

/-- A homotopy `H` from `φ₀^[m]` to `φ₁^[m]` is a **transcritical resonance** of period `m` on the
open set `U`, with fixed points `p₀` of `φ₀` and `p₁` of `φ₁` and orbits of `q₀` under `φ₀` and of
`q₁` under `φ₁`, when

* the points `(τ, z)` of `[0, 1] × U` with `H (τ, z) = z` form a compact set, so that no fixed
  point of the homotopy escapes through the boundary of `U`;
* the period `m` is at least two;
* `φ₀ p₀ = p₀`, and `q₀` has least period `m` under `φ₀`, and the points of `U` fixed by `φ₀^[m]`
  are exactly `p₀` and the orbit `φ₀^[i] q₀`, `i < m`;
* likewise at the other end, for `φ₁`, `p₁` and `q₁`.

The homotopy is typically `τ ↦ φ_τ^[m]` for a homotopy `φ_τ` of maps. -/
structure IsTranscritical
    (H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩)
    (U : Opens E) (p₀ p₁ q₀ q₁ : E) : Prop where
  isCompact : IsCompact {p : unitInterval × U | H (p.1, p.2) = p.2}
  one_lt : 1 < m
  apply_left : φ₀ p₀ = p₀
  apply_right : φ₁ p₁ = p₁
  minimalPeriod_left : minimalPeriod φ₀ q₀ = m
  minimalPeriod_right : minimalPeriod φ₁ q₁ = m
  setOf_left : {z | z ∈ U ∧ φ₀^[m] z = z} = insert p₀ (range fun i : Fin m ↦ φ₀^[i] q₀)
  setOf_right : {z | z ∈ U ∧ φ₁^[m] z = z} = insert p₁ (range fun i : Fin m ↦ φ₁^[i] q₁)

/-- If the points of `U` fixed by `φ^[m]` are a fixed point `p` and an orbit of least period `m`,
and every point of `U` fixed by `φ^[k]` is fixed by `φ^[m]`, for some `0 < k < m`, then `p` is the
only point of `U` fixed by `φ^[k]` (`Function.setOf_iterate_eq_singleton`): the points of the orbit
have least period `m`. -/
private theorem setOf_iterate_eq_singleton_of_orbit (φ : C(E, E)) {m k : ℕ} (hk : 0 < k)
    (hkm : k < m) {U : Opens E} {p q : E} (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hU : {z | z ∈ U ∧ φ^[m] z = z} = insert p (range fun i : Fin m ↦ φ^[i] q))
    (h : ∀ z ∈ U, φ^[k] z = z → φ^[m] z = z) :
    {z | z ∈ U ∧ φ^[k] z = z} = {p} := by
  refine Function.setOf_iterate_eq_singleton (U := U) hk hkm hp
    ((Set.ext_iff.1 hU p).2 (mem_insert _ _)).1 (fun z hz hzm ↦ ?_) h
  obtain rfl | ⟨i, rfl⟩ : z = p ∨ z ∈ range fun i : Fin m ↦ φ^[i] q :=
    (Set.ext_iff.1 hU z).1 ⟨hz, hzm⟩
  · exact .inl rfl
  · exact .inr ((minimalPeriod_apply_iterate
      (minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)) i).trans hq)

namespace IsTranscritical

variable {H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy
    ⟨φ₁^[m], φ₁.continuous.iterate m⟩} {U : Opens E} {p₀ p₁ q₀ q₁ : E}

/-- At the start of a transcritical resonance, `p₀` is the only point of `U` fixed by `φ₀`. -/
theorem setOf_apply_left (hH : H.IsTranscritical U p₀ p₁ q₀ q₁) :
    {z | z ∈ U ∧ φ₀ z = z} = {p₀} := by
  simpa using setOf_iterate_eq_singleton_of_orbit φ₀ one_pos hH.one_lt hH.apply_left
    hH.minimalPeriod_left hH.setOf_left fun z _ hz ↦ iterate_fixed (f := φ₀) (by simpa using hz) m

/-- At the end of a transcritical resonance, `p₁` is the only point of `U` fixed by `φ₁`. -/
theorem setOf_apply_right (hH : H.IsTranscritical U p₀ p₁ q₀ q₁) :
    {z | z ∈ U ∧ φ₁ z = z} = {p₁} := by
  simpa using setOf_iterate_eq_singleton_of_orbit φ₁ one_pos hH.one_lt hH.apply_right
    hH.minimalPeriod_right hH.setOf_right fun z _ hz ↦
      iterate_fixed (f := φ₁) (by simpa using hz) m

/-- At the start of a transcritical resonance of period `m ≥ 3`, if every point of `U` fixed by
`φ₀^[2 m]` is fixed by `φ₀^[m]`, then `p₀` is the only point of `U` fixed by `φ₀^[2]`. -/
theorem setOf_iterate_two_left (hH : H.IsTranscritical U p₀ p₁ q₀ q₁) (hm : 3 ≤ m)
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z) :
    {z | z ∈ U ∧ φ₀^[2] z = z} = {p₀} :=
  setOf_iterate_eq_singleton_of_orbit φ₀ two_pos hm hH.apply_left hH.minimalPeriod_left
    hH.setOf_left fun z hz h2 ↦ h₀ z hz (IsPeriodicPt.mul_const h2 m).eq

/-- At the end of a transcritical resonance of period `m ≥ 3`, if every point of `U` fixed by
`φ₁^[2 m]` is fixed by `φ₁^[m]`, then `p₁` is the only point of `U` fixed by `φ₁^[2]`. -/
theorem setOf_iterate_two_right (hH : H.IsTranscritical U p₀ p₁ q₀ q₁) (hm : 3 ≤ m)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z) :
    {z | z ∈ U ∧ φ₁^[2] z = z} = {p₁} :=
  setOf_iterate_eq_singleton_of_orbit φ₁ two_pos hm hH.apply_right hH.minimalPeriod_right
    hH.setOf_right fun z hz h2 ↦ h₁ z hz (IsPeriodicPt.mul_const h2 m).eq

end IsTranscritical

end Basic

namespace IsTranscritical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {m : ℕ}
  {H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
  {U : Opens E} {p₀ p₁ q₀ q₁ : E} {P₀ P₁ Q₀ Q₁ : E →L[ℝ] E}

/-- **The index identity at a transcritical resonance.** Let `P₀` and `P₁` be the derivatives of
`φ₀` and `φ₁` at their fixed points, and `Q₀` and `Q₁` those of `φ₀^[m]` at `q₀` and of
`φ₁^[m]` at `q₁`, all nondegenerate, with `φ₀` and `φ₁` differentiable along the orbits. Then
`sign det (1 - P₀ᵐ) + m sign det (1 - Q₀) = sign det (1 - P₁ᵐ) + m sign det (1 - Q₁)`. -/
theorem sign_det_one_sub_pow_add_mul_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ^ m).det ≠ 0) (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    (SignType.sign (1 - P₀ ^ m).det : ℤ) + m * SignType.sign (1 - Q₀).det =
      SignType.sign (1 - P₁ ^ m).det + m * SignType.sign (1 - Q₁).det := by
  rw [← fixedPointIndex_iterate_eq_sign_det_add_mul φ₀ hH.one_lt dvd_rfl hH.apply_left
      hH.minimalPeriod_left hH.setOf_left hP₀ hφ₀ hQ₀ hP₀' hQ₀',
    ← fixedPointIndex_iterate_eq_sign_det_add_mul φ₁ hH.one_lt dvd_rfl hH.apply_right
      hH.minimalPeriod_right hH.setOf_right hP₁ hφ₁ hQ₁ hP₁' hQ₁']
  exact fixedPointIndex_eq_of_homotopy (H.compContinuousMap U.subtypeVal) hH.isCompact

/-- **The orbit keeps its sign at a transcritical resonance**: with the derivatives of
`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`,
`sign det (1 - Q₁) = sign det (1 - Q₀)`. -/
theorem sign_det_one_sub_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ^ m).det ≠ 0) (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    SignType.sign (1 - Q₁).det = SignType.sign (1 - Q₀).det :=
  (SignType.eq_and_eq_of_coe_add_mul_eq hH.one_lt (sign_ne_zero.2 hQ₀') (sign_ne_zero.2 hQ₁')
    (hH.sign_det_one_sub_pow_add_mul_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')).1.symm

/-- **The fixed point keeps the sign of its `m`-th iterate at a transcritical resonance**: with
the derivatives of `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`,
`sign det (1 - P₁ᵐ) = sign det (1 - P₀ᵐ)`. -/
theorem sign_det_one_sub_pow_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ^ m).det ≠ 0) (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    SignType.sign (1 - P₁ ^ m).det = SignType.sign (1 - P₀ ^ m).det :=
  (SignType.eq_and_eq_of_coe_add_mul_eq hH.one_lt (sign_ne_zero.2 hQ₀') (sign_ne_zero.2 hQ₁')
    (hH.sign_det_one_sub_pow_add_mul_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')).2.symm

/-- The fixed-point index of `φ^[m] ∘ φ^[m]` on `U` at either end of a transcritical resonance,
when every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`: the fixed point counts with the
sign of `det (1 - Pᵐ Pᵐ)` and each point of the orbit with that of `det (1 - Q Q)`. -/
private theorem fixedPointIndex_iterate_comp_iterate (φ : C(E, E)) (hm : 1 < m) {p q : E}
    (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hU : {z | z ∈ U ∧ φ^[m] z = z} = insert p (range fun i : Fin m ↦ φ^[i] q))
    (h : ∀ z ∈ U, φ^[2 * m] z = z → φ^[m] z = z) {P Q : E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) (hQ : HasFDerivAt φ^[m] Q q)
    (hP' : (1 - (P ^ m) ∘L (P ^ m)).det ≠ 0) (hQ' : (1 - Q ∘L Q).det ≠ 0) :
    (((⟨φ^[m], φ.continuous.iterate m⟩ : C(E, E)).comp
        ⟨φ^[m], φ.continuous.iterate m⟩).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P ^ m) ∘L (P ^ m)).det + m * SignType.sign (1 - Q ∘L Q).det := by
  -- `φ^[m] ∘ φ^[m]` is `φ^[2 m]`, with derivatives `Pᵐ Pᵐ = P²ᵐ` at `p` and `Q Q` at `q`.
  have hcomp : (⟨φ^[m], φ.continuous.iterate m⟩ : C(E, E)).comp ⟨φ^[m], φ.continuous.iterate m⟩ =
      ⟨φ^[2 * m], φ.continuous.iterate _⟩ :=
    ContinuousMap.ext fun z ↦ by simp [two_mul, iterate_add_apply]
  rw [← P.pow_two_mul_eq_comp] at hP' ⊢
  rw [hcomp]
  exact fixedPointIndex_iterate_eq_sign_det_add_mul φ hm (dvd_mul_left m 2) hp hq
    ((setOf_mem_and_iterate_mul_eq h).trans hU) hP hφ
    (hQ.iterate_two_mul_of_iterate (hq ▸ iterate_minimalPeriod)) hP' hQ'

/-- **The index identity at a transcritical resonance, for the iterates `φ_τ^[2 m]`.** Suppose
moreover that the points `(τ, z)` of `[0, 1] × U` fixed by the square `z ↦ H (τ, H (τ, z))` of the
homotopy form a compact set and that, at `τ = 0` and `τ = 1`, every point of `U` fixed by
`φ^[2 m]` is fixed by `φ^[m]` (no point of `U` has a least period dividing `2 m` but not `m`). Then,
with the derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at the fixed points and `Q₀` and `Q₁` of
`φ₀^[m]` at `q₀` and of `φ₁^[m]` at `q₁`, nondegenerate as fixed points of the `2 m`-th iterates,
`sign det (1 - P₀ᵐ P₀ᵐ) + m sign det (1 - Q₀ Q₀) = sign det (1 - P₁ᵐ P₁ᵐ) + m sign det (1 - Q₁ Q₁)`.
-/
theorem sign_det_one_sub_pow_comp_pow_add_mul_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    (SignType.sign (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det : ℤ) + m * SignType.sign (1 - Q₀ ∘L Q₀).det =
      SignType.sign (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det + m * SignType.sign (1 - Q₁ ∘L Q₁).det := by
  rw [← fixedPointIndex_iterate_comp_iterate φ₀ hH.one_lt hH.apply_left hH.minimalPeriod_left
      hH.setOf_left h₀ hP₀ hφ₀ hQ₀ hP₀' hQ₀',
    ← fixedPointIndex_iterate_comp_iterate φ₁ hH.one_lt hH.apply_right hH.minimalPeriod_right
      hH.setOf_right h₁ hP₁ hφ₁ hQ₁ hP₁' hQ₁']
  exact fixedPointIndex_eq_of_homotopy ((H.comp H).compContinuousMap U.subtypeVal) (by
    simpa only [compContinuousMap_apply, comp_apply, Opens.subtypeVal_apply] using hK)

/-- **The orbit keeps the sign of `det (1 + Q)` at a transcritical resonance**, under the
hypotheses of `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_comp_pow_add_mul_eq`:
`sign det (1 + Q₁) = sign det (1 + Q₀)`. The index identity for the `2 m`-th iterates splits, as
that for the `m`-th iterates does, into `sign det (1 - Q₁ Q₁) = sign det (1 - Q₀ Q₀)`, and
`det (1 - Q Q) = det (1 - Q) det (1 + Q)`, where the orbit keeps the sign of `det (1 - Q)`. -/
theorem sign_det_one_add_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    SignType.sign (1 + Q₁).det = SignType.sign (1 + Q₀).det := by
  have h₂ := (SignType.eq_and_eq_of_coe_add_mul_eq hH.one_lt (sign_ne_zero.2 hQ₀')
    (sign_ne_zero.2 hQ₁') (hH.sign_det_one_sub_pow_comp_pow_add_mul_eq hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁
      hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')).1
  -- The orbit keeps the sign of `det (1 - Q)`, by the index of the `m`-th iterates.
  have h₁' := hH.sign_det_one_sub_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁')
  exact ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hQ₁' h₂.symm h₁'

/-! ### The fixed point of a transcritical resonance of the iterates of a homotopy

When the homotopy of `m`-th iterates is `τ ↦ φ_τ^[m]` for a homotopy `Ψ` of maps
(`ContinuousMap.Homotopy.iterate`), the fixed-point indices of `φ_τ` and of `φ_τ^[2]` on `U` see
the fixed point alone, and so give the signs of `det (1 - P)` and `det (1 + P)`. -/

variable {Ψ : φ₀.Homotopy φ₁}

/-- **The fixed point keeps the sign of `det (1 - P)`** at a transcritical resonance of the
iterates `τ ↦ φ_τ^[m]` of a homotopy `Ψ`: the derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at their
fixed points, with `1 - P₀` and `1 - P₁` invertible, have `sign det (1 - P₁) = sign det (1 - P₀)`.
The fixed points of `φ_τ` in `U` are fixed points of `φ_τ^[m]`, so they form a compact set, and at
both ends the fixed point is the only one. -/
theorem sign_det_one_sub_eq_of_iterate (hH : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀).det ≠ 0)
    (hP₁' : (1 - P₁).det ≠ 0) :
    SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det :=
  Ψ.sign_det_one_sub_eq_of_isCompact hH.isCompact
    (fun x hx ↦ by simpa only [Set.mem_ofPred_eq, iterate_apply] using iterate_fixed hx m)
    hH.setOf_apply_left hH.setOf_apply_right hP₀ hP₁ hP₀' hP₁'

/-- At a transcritical resonance of the iterates `τ ↦ φ_τ^[m]` of a homotopy `Ψ`, the sign of
`det (1 - P P)` at the fixed point gives that of `det (1 + P)`: the fixed point keeps the sign of
`det (1 - P)`, and `det (1 - P P) = det (1 - P) det (1 + P)`. -/
private theorem sign_det_one_add_eq_of_sign_det_one_sub_comp_self_eq
    (hH : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁) (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0)
    (h₂ : SignType.sign (1 - P₁ ∘L P₁).det = SignType.sign (1 - P₀ ∘L P₀).det) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det :=
  ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hP₁' h₂
    (hH.sign_det_one_sub_eq_of_iterate hP₀ hP₁
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁'))

/-- **The fixed point keeps the sign of `det (1 + P)`** at a transcritical resonance of period
`m ≥ 3` of the iterates `τ ↦ φ_τ^[m]` of a homotopy `Ψ`, when the fixed points of `φ_τ^[2 m]` in
`U` form a compact set along the homotopy and are, at `τ = 0` and `τ = 1`, fixed by `φ_τ^[m]`: the
derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at their fixed points, with `1 - P₀ P₀` and
`1 - P₁ P₁` invertible, have `sign det (1 + P₁) = sign det (1 + P₀)`. The points of the orbits have
least period `m ≥ 3`, so the fixed point is the only point of `U` fixed by `φ_τ^[2]` at either
end, and the index of `φ_τ^[2]` gives `sign det (1 - P₁ P₁) = sign det (1 - P₀ P₀)`, while
`det (1 - P P) = det (1 - P) det (1 + P)`. No derivatives along the orbits are needed here;
`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq_of_iterate` covers every period
`m ≥ 2`. -/
theorem sign_det_one_add_eq_of_iterate_of_three_le
    (hH : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁) (hm : 3 ≤ m)
    (hK : IsCompact {x : unitInterval × U |
      Ψ.iterate m (x.1, Ψ.iterate m (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det :=
  -- The index of `φ_τ^[2]` gives `sign det (1 - P₁ P₁) = sign det (1 - P₀ P₀)`; a point fixed by
  -- `φ_τ^[2]` is fixed by `φ_τ^[m] ∘ φ_τ^[m] = φ_τ^[2 m]`.
  hH.sign_det_one_add_eq_of_sign_det_one_sub_comp_self_eq hP₀ hP₁ hP₀' hP₁'
    (Ψ.sign_det_one_sub_comp_self_eq_of_isCompact hK
      (fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, iterate_apply, ← iterate_add_apply, ← two_mul]
        exact (IsPeriodicPt.mul_const (show IsPeriodicPt (fun z ↦ Ψ (x.1, z)) 2 x.2 from hx) m).eq)
      hH.apply_left hH.apply_right (hH.setOf_iterate_two_left hm h₀)
      (hH.setOf_iterate_two_right hm h₁) hP₀ hP₁ hP₀' hP₁')

/-- **The fixed point keeps the sign of `det (1 + P)`** at a transcritical resonance of any period
`m ≥ 2` of the iterates `τ ↦ φ_τ^[m]` of a homotopy `Ψ`, under the hypotheses of
`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq_of_iterate_of_three_le` without the
bound on `m`, for maps differentiable along the orbits with nondegenerate derivatives `Q₀` and
`Q₁` of `φ₀^[m]` at `q₀` and `φ₁^[m]` at `q₁`. For `m = 2` the fixed point keeps the sign of
`det (1 - P²)` (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`) and of
`det (1 - P)`, and `det (1 - P P) = det (1 - P) det (1 + P)`. -/
theorem sign_det_one_add_eq_of_iterate (hH : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U |
      Ψ.iterate m (x.1, Ψ.iterate m (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0) (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det := by
  rcases Nat.lt_or_eq_of_le (hH.one_lt : 2 ≤ m) with hm | rfl
  · exact hH.sign_det_one_add_eq_of_iterate_of_three_le hm hK h₀ h₁ hP₀ hP₁ hP₀' hP₁'
  · -- For `m = 2` the `m`-th powers are the squares.
    have hsq (P : E →L[ℝ] E) : P ^ 2 = P ∘L P := by
      rw [sq, ContinuousLinearMap.mul_def]
    have h₂ := hH.sign_det_one_sub_pow_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ (hsq P₀ ▸ hP₀') (hsq P₁ ▸ hP₁')
      hQ₀' hQ₁'
    rw [hsq, hsq] at h₂
    exact hH.sign_det_one_add_eq_of_sign_det_one_sub_comp_self_eq hP₀ hP₁ hP₀' hP₁' h₂

end IsTranscritical

end ContinuousMap.Homotopy
