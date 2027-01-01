/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.ConsumerTheoryDuality.Duality
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.ConsumerTheoryDuality.Shephard
import TauCeti.Topology.Order.Pi

/-!
# The Slutsky matrix, the Slutsky equation and the properties of the matrix

A *demand function* is a map `x : (ι → ℝ) → ℝ → ι → ℝ` giving a bundle `x q m'` for prices `q`
and income `m'`. Its *Slutsky matrix* at `(p, m)` has entry `(i, j)` equal to
`∂xᵢ/∂pⱼ + xⱼ ∂xᵢ/∂m`, the partial derivatives being read off the Fréchet derivative of
`(q, m') ↦ x q m'` at `(p, m)`: the derivative in `pⱼ` is its value at `(Pi.single j 1, 0)` and the
derivative in `m` its value at `(0, 1)`. Where `(q, m') ↦ x q m'` is not differentiable, `fderiv`
is `0` and so is the Slutsky matrix.

Say that the Marshallian demand of a utility `u` is *given by* `x` if it is the single bundle
`x q m'` at all prices `q` with positive coordinates and all incomes `m' ≥ 0`. Below, `p` is a price
with positive coordinates.

The *Slutsky equation* says that the Slutsky matrix is the derivative in the prices of the
Hicksian demand. If `u` is continuous on the orthant, its Marshallian demand is given by `x` and
some nonnegative bundle reaches the level `ū`, then the Hicksian demand at `(q, ū)`, for `q` with
positive coordinates, is the bundle `x q (e(q, ū))` demanded at the income
`e(q, ū) = expenditure u q ū`. If moreover `(q, m') ↦ x q m'` is differentiable at `(p, e(p, ū))`,
then `q ↦ x q (e(q, ū))` is differentiable at `p`, and its derivative there is the Slutsky matrix at
`(p, e(p, ū))`.

Let `u` be upper semicontinuous on the orthant. Where the Hicksian demand near `p` is given by `x`
in this way and `x` is differentiable at `(p, e(p, ū))`, the Slutsky matrix at `(p, e(p, ū))` is the
second derivative of `e(·, ū)` at `p`. It is therefore symmetric, it is negative semidefinite, and
it sends `p` to `0`. Where `x` is not differentiable, the Slutsky matrix is `0`, so for a utility
that is continuous on the orthant and whose Marshallian demand is given by `x` the three properties
hold with no differentiability hypothesis.

## Main results

* `slutskyMatrix`: the Slutsky matrix of a demand function.
* `slutskyMatrix_mulVec`: the Slutsky matrix applied to a price change `w` is the derivative of
  `(q, m') ↦ x q m'` in the compensated direction `(w, x p m ⬝ᵥ w)`, along which the income moves
  just enough to keep `x p m` affordable.
* `hicksianDemand_eq_singleton`: for `u` continuous on the orthant, if the Marshallian demand is
  given by `x`, then the Hicksian demand at `(q, ū)` is `{x q (e(q, ū))}` for every `q` with
  positive coordinates and every `ū` reached by some nonnegative bundle.
* `hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton`: for `u` upper semicontinuous on the
  orthant, if the Hicksian demand at `(p, ū)` is `{x p (e(p, ū))}` and `x` is differentiable at
  `(p, e(p, ū))`, then `q ↦ x q (e(q, ū))` has at `p` the derivative given by the Slutsky matrix.
* `hasFDerivAt_hicksian_slutskyMatrix`: the Slutsky equation for a utility that is continuous on the
  orthant and whose Marshallian demand is given by `x`, at a level `ū` reached by some nonnegative
  bundle, if `x` is differentiable at `(p, e(p, ū))`.
* `dotProduct_apply_nonpos_of_hasFDerivAt_of_mem_hicksianDemand`,
  `apply_self_eq_zero_of_hasFDerivAt_of_hicksianDemand_eq_singleton`: for every utility, the
  derivative `D` at `p` of a selection `h` from the Hicksian demand near `p` satisfies
  `w ⬝ᵥ D w ≤ 0`, and, when the Hicksian demand near `p` is the single bundle `h q`, `D p = 0`.
* `isSymm_slutskyMatrix`, `dotProduct_slutskyMatrix_mulVec_nonpos`,
  `slutskyMatrix_mulVec_self_eq_zero`: for `u` upper semicontinuous on the orthant, if near `p`
  the Hicksian demand at `(q, ū)` is `{x q (e(q, ū))}` and `x` is differentiable at
  `(p, e(p, ū))`, then the Slutsky matrix `S` at `(p, e(p, ū))` is symmetric, satisfies
  `w ⬝ᵥ S w ≤ 0`, and sends `p` to `0`.
* `slutskyMatrix_isSymm_negSemidef`: the same three properties for a utility that is continuous on
  the orthant and whose Marshallian demand is given by `x`, at every level `ū` and with no
  differentiability hypothesis.

No differentiability, monotonicity or convexity of `u` is assumed. The Slutsky equation combines
Shephard's lemma, by which `e(·, ū)` has gradient `x p (e(p, ū))` at `p`, with the chain rule for
`q ↦ (q, e(q, ū))` followed by `(q, m') ↦ x q m'`. Symmetry is then the symmetry of second
derivatives, in the form `TauCeti.fderiv_dotProduct_comm_of_eventually_hasFDerivAt`. Negative
semidefiniteness comes from the compensated law of demand
`sub_dotProduct_sub_nonpos_of_mem_hicksianDemand`, by which the Hicksian demand moves against the
prices: for a selection `h` from the Hicksian demand, the slope of `t ↦ w ⬝ᵥ h (p + t • w)` at
`0` is nonpositive, the argument of `ConvexOn.isPositive_of_hasFDerivAt_gradient`. The prices
are in the kernel by Euler's identity, since the Hicksian demand does not change when all prices
are scaled by the same positive factor.

## References

* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020), pp. 2–3.
* Kim C. Border, *Traditional Derivation of Demand Properties*, Caltech lecture notes (2016),
  Slutsky decomposition, p. 8.
* Kim C. Border, *Crib Sheet on Demand Theory*, Caltech lecture notes (2016), pp. 2–3.
* Kim C. Border, *Convex analysis and profit/cost/support functions*, Caltech lecture notes
  (2016), pp. 4–5, for the negative semidefiniteness of the derivative of a cost-minimizing
  selection.
-/

public section

open Set Matrix Filter Topology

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

/-- If the demand function vanishes at the income `m` for all prices near `p`, its Slutsky matrix
at `(p, m)` is `0`: the bundle `x p m` is `0` and so are the partial derivatives of `x` in the
prices. -/
theorem slutskyMatrix_eq_zero_of_eventually_eq_zero [Finite ι] {x : (ι → ℝ) → ℝ → ι → ℝ}
    {p : ι → ℝ} {m : ℝ} (h : ∀ᶠ q in 𝓝 p, x q m = 0) : slutskyMatrix x p m = 0 := by
  have := Fintype.ofFinite ι
  by_cases hd : DifferentiableAt ℝ (Function.uncurry x) (p, m)
  · -- The derivative of `q ↦ x q m` at `p` is both `fderiv (uncurry x) (p, m) ∘ inl` and `0`.
    have hL : HasFDerivAt (fun q => x q m)
        ((fderiv ℝ (Function.uncurry x) (p, m)).comp (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)) p :=
      hd.hasFDerivAt.comp (f := fun q => (q, m)) p (hasFDerivAt_prodMk_left p m)
    have h0 := hL.unique ((hasFDerivAt_const 0 p).congr_of_eventuallyEq h)
    ext i j
    have hj := congrArg (fun L : (ι → ℝ) →L[ℝ] ι → ℝ => L (Pi.single j 1) i) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      zero_apply, Pi.zero_apply] at hj
    simp [slutskyMatrix_apply, hj, h.self_of_nhds]
  · exact slutskyMatrix_zero_of_not_differentiableAt hd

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

/-! ### Symmetry, negative semidefiniteness and the kernel -/

/-- **Symmetry of the Slutsky matrix.** Let `u` be upper semicontinuous on the orthant and `p`
have positive coordinates. If for all prices `q` near `p` the Hicksian demand at `(q, ū)` is the
single bundle `x q (e(q, ū))`, and `x` is differentiable at `(p, e(p, ū))`, then the Slutsky
matrix of `x` at `(p, e(p, ū))` is symmetric. -/
theorem isSymm_slutskyMatrix (hu : UpperSemicontinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q ū = {x q (expenditure u q ū)})
    (hd : DifferentiableAt ℝ (Function.uncurry x) (p, expenditure u p ū)) :
    (slutskyMatrix x p (expenditure u p ū)).IsSymm := by
  -- By Shephard's lemma, near `p` the expenditure function has gradient `x q (e(q, ū))`, ...
  have hf : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q ū)
      (∑ i, x q (expenditure u q ū) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
      q := by
    filter_upwards [hh, eventually_forall_gt_nhds hp] with q hq hqpos
    exact hasFDerivAt_expenditure hu hqpos hq
  -- ... whose derivative at `p` is the Slutsky matrix, by the Slutsky equation.
  have hD := hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton hu hp hh.self_of_nhds hd
  refine Matrix.IsSymm.ext fun i j => ?_
  have := fderiv_dotProduct_comm_of_eventually_hasFDerivAt hD.differentiableAt hf
    (Pi.single i 1) (Pi.single j 1)
  simpa [hD.fderiv, mulVec_single_one] using this

omit [DecidableEq ι] in
/-- **The derivative of a Hicksian selection is negative semidefinite.** For every utility, if
`h q` is in the Hicksian demand at `(q, ū)` for all prices `q` near `p` and `h` has derivative `D`
at `p`, then `w ⬝ᵥ D w ≤ 0` for every `w`. -/
theorem dotProduct_apply_nonpos_of_hasFDerivAt_of_mem_hicksianDemand {h : (ι → ℝ) → ι → ℝ}
    {D : (ι → ℝ) →L[ℝ] ι → ℝ} (hh : ∀ᶠ q in 𝓝 p, h q ∈ hicksianDemand u q ū)
    (hD : HasFDerivAt h D p) (w : ι → ℝ) : w ⬝ᵥ D w ≤ 0 := by
  -- `φ t = w ⬝ᵥ h (p + t • w)` has derivative `w ⬝ᵥ D w` at `0` ...
  have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hφ : HasDerivAt (fun t : ℝ => w ⬝ᵥ h (p + t • w)) (w ⬝ᵥ D w) 0 := by
    have := (∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) <| HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD hline (by simp)
    simpa only [Function.comp_def, sum_smul_proj_apply] using this
  -- ... and `φ t ≤ φ 0` for small `t > 0`, by the compensated law of demand.
  have hcont : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp)).mono_left nhdsWithin_le_nhds
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (w ⬝ᵥ h (p + (0 + t) • w) - w ⬝ᵥ h (p + (0 : ℝ) • w)) ≤ 0 := by
    filter_upwards [hcont.eventually hh, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have hlaw := sub_dotProduct_sub_nonpos_of_mem_hicksianDemand hh.self_of_nhds ht
    rw [add_sub_cancel_left, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 htpos.le)
      (nonpos_of_mul_nonpos_right hlaw htpos)
  exact le_of_tendsto hφ.tendsto_slope_zero_right hslope

omit [DecidableEq ι] in
/-- **The prices are in the kernel of the derivative of a Hicksian selection.** For every utility,
if for all prices `q` near `p` the Hicksian demand at `(q, ū)` is the single bundle `h q` and `h`
has derivative `D` at `p`, then `D p = 0`: scaling all prices by the same positive factor leaves the
Hicksian demand unchanged. -/
theorem apply_self_eq_zero_of_hasFDerivAt_of_hicksianDemand_eq_singleton {h : (ι → ℝ) → ι → ℝ}
    {D : (ι → ℝ) →L[ℝ] ι → ℝ} (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q ū = {h q})
    (hD : HasFDerivAt h D p) : D p = 0 := by
  -- `h` is constant along the ray through `p`, so Euler's identity applies with degree `0`.
  have hT : Tendsto (fun t : ℝ => t • p) (𝓝 1) (𝓝 p) := by
    simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).smul_const p
  have hhom : (fun t : ℝ => h (t • p)) =ᶠ[𝓝 1] fun t => (fun _ : ℝ => (1 : ℝ)) t • h p := by
    filter_upwards [hT.eventually hh, eventually_gt_nhds one_pos] with t ht htpos
    rw [one_smul, ← singleton_eq_singleton_iff, ← ht, hicksianDemand_smul u p ū htpos,
      hh.self_of_nhds]
  simpa using hD.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const 1 1) hhom

/-- **Negative semidefiniteness of the Slutsky matrix.** Under the hypotheses of
`isSymm_slutskyMatrix`, the Slutsky matrix `S` of `x` at `(p, e(p, ū))` satisfies
`w ⬝ᵥ S w ≤ 0` for every `w`. -/
theorem dotProduct_slutskyMatrix_mulVec_nonpos (hu : UpperSemicontinuousOn u (Ici 0))
    (hp : ∀ i, 0 < p i) (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q ū = {x q (expenditure u q ū)})
    (hd : DifferentiableAt ℝ (Function.uncurry x) (p, expenditure u p ū)) (w : ι → ℝ) :
    w ⬝ᵥ (slutskyMatrix x p (expenditure u p ū) *ᵥ w) ≤ 0 := by
  simpa using dotProduct_apply_nonpos_of_hasFDerivAt_of_mem_hicksianDemand
    (hh.mono fun q hq => hq ▸ mem_singleton _)
    (hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton hu hp hh.self_of_nhds hd) w

/-- **The prices are in the kernel of the Slutsky matrix.** Under the hypotheses of
`isSymm_slutskyMatrix`, the Slutsky matrix of `x` at `(p, e(p, ū))` sends `p` to `0`: scaling all
prices by the same positive factor leaves the Hicksian demand unchanged. -/
theorem slutskyMatrix_mulVec_self_eq_zero (hu : UpperSemicontinuousOn u (Ici 0))
    (hp : ∀ i, 0 < p i)
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q ū = {x q (expenditure u q ū)})
    (hd : DifferentiableAt ℝ (Function.uncurry x) (p, expenditure u p ū)) :
    slutskyMatrix x p (expenditure u p ū) *ᵥ p = 0 := by
  simpa using apply_self_eq_zero_of_hasFDerivAt_of_hicksianDemand_eq_singleton hh
    (hasFDerivAt_slutskyMatrix_of_hicksianDemand_eq_singleton hu hp hh.self_of_nhds hd)

/-- **The Slutsky matrix is symmetric and negative semidefinite, with the prices in its kernel.**
Let `u` be continuous on the orthant, with Marshallian demand the single bundle `x q m'` at all
prices `q` with positive coordinates and all incomes `m' ≥ 0`, and let `p` have positive
coordinates. For every level `ū`, the Slutsky matrix `S` of `x` at `(p, e(p, ū))` is symmetric,
satisfies `w ⬝ᵥ S w ≤ 0` for every `w`, and sends `p` to `0`. No differentiability is assumed:
where `x` is not differentiable, `S` is `0`. -/
theorem slutskyMatrix_isSymm_negSemidef (hu : ContinuousOn u (Ici 0))
    (hx : ∀ q m', (∀ i, 0 < q i) → 0 ≤ m' → marshallianDemand u q m' = {x q m'})
    (hp : ∀ i, 0 < p i) (ū : ℝ) :
    (slutskyMatrix x p (expenditure u p ū)).IsSymm ∧
      (∀ w, w ⬝ᵥ (slutskyMatrix x p (expenditure u p ū) *ᵥ w) ≤ 0) ∧
      slutskyMatrix x p (expenditure u p ū) *ᵥ p = 0 := by
  have hpos := eventually_forall_gt_nhds hp
  -- The Slutsky matrix `0` has the three properties.
  have hzero : slutskyMatrix x p (expenditure u p ū) = 0 →
      (slutskyMatrix x p (expenditure u p ū)).IsSymm ∧
        (∀ w, w ⬝ᵥ (slutskyMatrix x p (expenditure u p ū) *ᵥ w) ≤ 0) ∧
        slutskyMatrix x p (expenditure u p ū) *ᵥ p = 0 := fun h0 => by
    simp [h0, Matrix.IsSymm]
  by_cases hū : ∃ y, 0 ≤ y ∧ ū ≤ u y
  · by_cases hd : DifferentiableAt ℝ (Function.uncurry x) (p, expenditure u p ū)
    · have hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q ū = {x q (expenditure u q ū)} :=
        hpos.mono fun q hq => hicksianDemand_eq_singleton hu hx hū hq
      exact ⟨isSymm_slutskyMatrix hu.upperSemicontinuousOn hp hh hd,
        dotProduct_slutskyMatrix_mulVec_nonpos hu.upperSemicontinuousOn hp hh hd,
        slutskyMatrix_mulVec_self_eq_zero hu.upperSemicontinuousOn hp hh hd⟩
    · exact hzero (slutskyMatrix_zero_of_not_differentiableAt hd)
  · -- If no bundle reaches `ū`, the expenditure is `0`, and so is the bundle demanded at income
    -- `0` at all prices with positive coordinates.
    push Not at hū
    refine hzero ?_
    rw [expenditure_of_forall_lt hū]
    refine slutskyMatrix_eq_zero_of_eventually_eq_zero (hpos.mono fun q hq => ?_)
    have hmem : x q 0 ∈ marshallianDemand u q 0 := (hx q 0 hq le_rfl) ▸ mem_singleton _
    simpa [budgetSet_zero_income hq] using (mem_marshallianDemand_iff.1 hmem).1

end TauCeti.ConsumerTheoryDuality
