/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.ConsumerTheoryDuality.Duality
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.ConsumerTheoryDuality.Shephard

/-!
# The Slutsky matrix and the Slutsky equation

A *demand function* is a map `x : (ι → ℝ) → ℝ → ι → ℝ` giving a bundle `x q m'` for prices `q`
and income `m'`. Its *Slutsky matrix* at `(p, m)` has entry `(i, j)` equal to
`∂xᵢ/∂pⱼ + xⱼ ∂xᵢ/∂m`, the partial derivatives being read off the Fréchet derivative of
`(q, m') ↦ x q m'` at `(p, m)`: the derivative in `pⱼ` is its value at `(Pi.single j 1, 0)` and the
derivative in `m` its value at `(0, 1)`. Where `(q, m') ↦ x q m'` is not differentiable, `fderiv`
is `0` and so is the Slutsky matrix.

The *Slutsky equation* says that the Slutsky matrix is the derivative in the prices of the
Hicksian demand. If the Marshallian demand of a utility `u` is given by `x` and some bundle reaches
the level `ū`, then the Hicksian demand at `(q, ū)` is the bundle `x q (e(q, ū))` demanded at the
income `e(q, ū) = expenditure u q ū`, and its derivative in `q` at `p` is the Slutsky matrix at
`(p, e(p, ū))`.

## Main results

* `slutskyMatrix`: the Slutsky matrix of a demand function.
* `slutskyMatrix_mulVec`: the Slutsky matrix applied to a price change `w` is the derivative of
  `(q, m') ↦ x q m'` in the compensated direction `(w, x p m ⬝ᵥ w)`, along which the income moves
  just enough to keep `x p m` affordable.
* `hicksianDemand_eq_singleton`: for `u` continuous on the orthant, if the Marshallian demand is
  given by `x`, then the Hicksian demand at `(q, ū)` is `{x q (e(q, ū))}` for every reachable `ū`.
* `hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton`: for `u` upper semicontinuous on the
  orthant, if the Hicksian demand at `(p, ū)` is `{x p (e(p, ū))}` and `x` is differentiable at
  `(p, e(p, ū))`, then `q ↦ x q (e(q, ū))` has at `p` the derivative given by the Slutsky matrix.
* `hasFDerivAt_hicksian_slutskyMatrix`: the Slutsky equation for a continuous utility whose
  Marshallian demand is given by `x`.

No differentiability, monotonicity or convexity of `u` is assumed. The proof combines Shephard's
lemma, by which `e(·, ū)` has gradient `x p (e(p, ū))` at `p`, with the chain rule for
`q ↦ (q, e(q, ū))` followed by `(q, m') ↦ x q m'`.

## References

* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020), pp. 2–3.
* Kim C. Border, *Traditional Derivation of Demand Properties*, Caltech lecture notes (2016),
  Slutsky decomposition, p. 8.
* Kim C. Border, *Crib Sheet on Demand Theory*, Caltech lecture notes (2016), pp. 2–3.
-/

public section

open Set Matrix

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [DecidableEq ι]

/-- The Slutsky matrix of a demand function `x` at `(p, m)`: its entry `(i, j)` is
`∂xᵢ/∂pⱼ + xⱼ ∂xᵢ/∂m`, with the partial derivatives taken from the Fréchet derivative of
`(q, m') ↦ x q m'` at `(p, m)`. -/
noncomputable def slutskyMatrix (x : (ι → ℝ) → ℝ → ι → ℝ) (p : ι → ℝ) (m : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (Function.uncurry x) (p, m) (Pi.single j 1, 0) i +
    x p m j * fderiv ℝ (Function.uncurry x) (p, m) (0, 1) i

@[simp]
theorem slutskyMatrix_apply (x : (ι → ℝ) → ℝ → ι → ℝ) (p : ι → ℝ) (m : ℝ) (i j : ι) :
    slutskyMatrix x p m i j = fderiv ℝ (Function.uncurry x) (p, m) (Pi.single j 1, 0) i +
      x p m j * fderiv ℝ (Function.uncurry x) (p, m) (0, 1) i :=
  (rfl)

/-- Where the demand function is not differentiable, its Slutsky matrix is `0`. -/
theorem slutskyMatrix_zero_of_not_differentiableAt {x : (ι → ℝ) → ℝ → ι → ℝ} {p : ι → ℝ} {m : ℝ}
    (hd : ¬DifferentiableAt ℝ (Function.uncurry x) (p, m)) : slutskyMatrix x p m = 0 := by
  ext i j
  simp [slutskyMatrix_apply, fderiv_zero_of_not_differentiableAt hd]

variable [Fintype ι] {x : (ι → ℝ) → ℝ → ι → ℝ} {p : ι → ℝ}

/-- The Slutsky matrix applied to a price change `w` is the derivative of `(q, m') ↦ x q m'` at
`(p, m)` in the compensated direction `(w, x p m ⬝ᵥ w)`. -/
theorem slutskyMatrix_mulVec (x : (ι → ℝ) → ℝ → ι → ℝ) (p : ι → ℝ) (m : ℝ) (w : ι → ℝ) :
    slutskyMatrix x p m *ᵥ w = fderiv ℝ (Function.uncurry x) (p, m) (w, x p m ⬝ᵥ w) := by
  -- Decompose the compensated direction along the coordinate price changes.
  have hw : ((w, x p m ⬝ᵥ w) : (ι → ℝ) × ℝ) =
      ∑ j, (w j • ((Pi.single j 1, 0) : (ι → ℝ) × ℝ) + (x p m j * w j) • (0, 1)) := by
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using pi_eq_sum_univ' w
    · simp [Prod.snd_sum, dotProduct]
  ext i
  rw [hw, map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, slutskyMatrix_apply]
  ring

variable {u : (ι → ℝ) → ℝ} {ū : ℝ}

omit [DecidableEq ι] in
/-- For `u` continuous on the orthant whose Marshallian demand is the single bundle `x q m'` at all
prices `q` with positive coordinates and all incomes `m' ≥ 0`, the Hicksian demand at `(q, ū)`, for
a level `ū` reached by some nonnegative bundle, is the single bundle `x q (e(q, ū))`. -/
theorem hicksianDemand_eq_singleton (hu : ContinuousOn u (Ici 0))
    (hx : ∀ q m', (∀ i, 0 < q i) → 0 ≤ m' → marshallianDemand u q m' = {x q m'})
    (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    hicksianDemand u q ū = {x q (expenditure u q ū)} := by
  rw [hicksianDemand_eq_marshallianDemand hu hq hū,
    hx q _ hq (expenditure_nonneg fun i => (hq i).le)]

/-- **The Slutsky equation**, for a single Hicksian bundle. Let `u` be upper semicontinuous on the
orthant and `p` have positive coordinates. If the Hicksian demand at `(p, ū)` is the single bundle
`x p (e(p, ū))` and `x` is differentiable at `(p, e(p, ū))`, then `q ↦ x q (e(q, ū))` has at `p`
the derivative given by the Slutsky matrix of `x` at `(p, e(p, ū))`. -/
theorem hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton
    (hu : UpperSemicontinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (hh : hicksianDemand u p ū = {x p (expenditure u p ū)})
    (hd : DifferentiableAt ℝ (Function.uncurry x) (p, expenditure u p ū)) :
    HasFDerivAt (fun q => x q (expenditure u q ū))
      (LinearMap.toContinuousLinearMap (slutskyMatrix x p (expenditure u p ū)).mulVecLin) p := by
  -- The Slutsky matrix is the derivative of `x` composed with `w ↦ (w, x p (e(p, ū)) ⬝ᵥ w)`.
  have hS : LinearMap.toContinuousLinearMap (slutskyMatrix x p (expenditure u p ū)).mulVecLin =
      (fderiv ℝ (Function.uncurry x) (p, expenditure u p ū)).comp
        ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod (∑ i, x p (expenditure u p ū) i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) := by
    ext1 w
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, slutskyMatrix_mulVec,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      sum_smul_proj_apply]
  -- Shephard's lemma gives the derivative of `q ↦ e(q, ū)`; then apply the chain rule.
  rw [hS]
  exact hd.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk (hasFDerivAt_expenditure hu hp hh))

/-- **The Slutsky equation.** Let `u` be continuous on the orthant, with Marshallian demand the
single bundle `x q m'` at all prices `q` with positive coordinates and all incomes `m' ≥ 0`, let `p`
have positive coordinates and let some nonnegative bundle reach the level `ū`. If `x` is
differentiable at `(p, e(p, ū))`, the Hicksian demand function `q ↦ x q (e(q, ū))` (see
`hicksianDemand_eq_singleton`) has at `p` the derivative given by the Slutsky matrix of `x` at
`(p, e(p, ū))`. -/
theorem hasFDerivAt_hicksian_slutskyMatrix (hu : ContinuousOn u (Ici 0))
    (hx : ∀ q m', (∀ i, 0 < q i) → 0 ≤ m' → marshallianDemand u q m' = {x q m'})
    (hp : ∀ i, 0 < p i) (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y)
    (hd : DifferentiableAt ℝ (Function.uncurry x) (p, expenditure u p ū)) :
    HasFDerivAt (fun q => x q (expenditure u q ū))
      (LinearMap.toContinuousLinearMap (slutskyMatrix x p (expenditure u p ū)).mulVecLin) p :=
  hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton hu.upperSemicontinuousOn hp
    (hicksianDemand_eq_singleton hu hx hū hp) hd

end TauCeti.ConsumerTheoryDuality
