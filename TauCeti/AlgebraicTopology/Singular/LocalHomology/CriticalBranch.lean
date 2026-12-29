/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.DSlope
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.GraphIntersection.TangencySplitting
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.DoublePoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.DoublePoint.Transverse
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
import TauCeti.Analysis.Analytic.PowBranch
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Symplectic.Complex.HolomorphicGraph

/-!
# Splitting a critical branch into an ordinary multiple point

After a normal form, a critical branch of a pseudoholomorphic curve in a four-manifold is the map
`z ↦ z ^ k • (1, p z)` of `ℂ` to `ℂ²`, for some `k ≥ 2` and some holomorphic `p`. Its derivative
vanishes at the origin, so it is not an immersion there. Replacing the factor `z ^ k` near the
origin by the polynomial `∏_{j < k} (z + j ε)`, whose roots `-j ε` are simple for `ε ≠ 0`, removes
the critical point. To keep the branch unchanged away from the origin the two are joined by the
cutoff of `TauCeti.tangencySplitting`: for a smooth bump function `β` on `ℂ`, equal to `1` on the
closed ball of radius `β.rIn` and supported in the open ball of radius `β.rOut`, the perturbed
branch is

`u_ε z = g z • (1, p z)`, with `g = TauCeti.tangencySplitting β k ε`

(`TauCeti.criticalBranchSplitting`). It is `z ^ k • (1, p z)` outside the ball of radius `β.rOut`
and `∏_{j < k} (z + j ε) • (1, p z)` on the ball of radius `β.rIn`; for `ε = 0` it is the critical
branch itself.

Suppose first only that `p` is holomorphic on `ℂ`, with `p' ≠ 0` at the points `z ≠ 0` near the
origin. The derivative `p' 0` may vanish, as for the branch `z ↦ (z ^ 3, z ^ 5)`, where
`p z = z ^ 2`. Then for every small enough `ε ≠ 0`:

* **The perturbed branch is a symplectic immersion.** The standard symplectic form `ω ⊕ ω` of
  `ℂ²` is positive on the image of the oriented frame `(1, I)` under its derivative at every point
  (`TauCeti.eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos`),
  so its derivative is injective everywhere
  (`TauCeti.eventually_forall_injective_fderiv_criticalBranchSplitting`). On the ball of radius
  `β.rIn` the branch is holomorphic, with derivative `g' • (1, p) + g • (0, p')`. Where `g' = 0`,
  the simple roots of `g` force `g ≠ 0`, and the origin is one of these roots; so near the origin
  the derivative does not vanish. Outside the ball of radius `β.rOut` the branch is the holomorphic
  critical branch, whose derivative vanishes only at the origin. On a compact annulus in between,
  positivity persists from `ε = 0` by continuity.

Suppose moreover that `k ≥ 2` and that the critical branch is injective on a compact neighbourhood
`K` of the origin. Then for every small enough `ε ≠ 0`:

* **The double points in `K` count positively, with a fixed total.** They lie close to the origin
  (`TauCeti.eventually_forall_mem_ball_of_criticalBranchSplitting_eq`), where the branch is
  holomorphic; so they are finitely many, and each has positive local intersection number. Their sum
  is the local index at `(0, 0)` of the divided difference `(z, w) ↦ (u w - u z) / (w - z)` of the
  critical branch `u` itself, a positive number which depends neither on `ε` nor on the cutoff
  (`eventually_finite_and_finsum_localIndex_criticalBranchSplitting`, in the namespace
  `TauCeti.HomologicalOrientation`). This is the general count of
  `TauCeti.AlgebraicTopology.Singular.LocalHomology.DoublePoint`.
* **The double points can be made transverse.** The double points of the perturbed branch may still
  be tangencies. A further small perturbation, whose derivative vanishes at the new double points so
  that the derivatives of the holomorphic sheets there stay complex linear, gives a symplectic
  immersion with transverse double points of local intersection number `1`, and there are exactly
  as many of them as the local index above
  (`TauCeti.HomologicalOrientation.exists_contDiff_ncard_doublePoints_eq_localIndex_dslope`).

The double points are explicit when `p` is injective on the ball of radius `β.rIn`. This holds, for
a small enough bump function, as soon as `p' 0 ≠ 0`, as for the cusp `z ↦ (z ^ 2, z ^ 3)`, where
`p z = z`:

* **Off its roots, the branch is injective wherever `p` is.** The perturbed branch vanishes
  exactly at the `k`
  roots `-j ε` (`TauCeti.criticalBranchSplitting_eq_zero_iff`), and two distinct points of a set on
  which `p` is injective have the same image exactly when both are roots
  (`TauCeti.criticalBranchSplitting_eq_criticalBranchSplitting_iff_of_ne`): where `g ≠ 0`, the
  point `z` is recovered from `p z`.
* **The `k` sheets through the origin meet transversally and positively.** At the root `-j ε` the
  branch has derivative `g'(-j ε) • (1, p (-j ε))`, and the complex lines `(1, p (-j ε))` are
  pairwise distinct, so two sheets meet with local intersection number `1`
  (`TauCeti.HomologicalOrientation.localIndex_eq_one_of_apply_eq_sub_criticalBranchSplitting`).
  Summed over the unordered pairs of sheets, that is over the pairs of roots, these local
  intersection numbers add up to `k.choose 2 = k (k - 1) / 2`
  (`TauCeti.HomologicalOrientation.sum_sum_localIndex_criticalBranchSplitting`), which is positive
  for a critical branch, `k ≥ 2`
  (`TauCeti.HomologicalOrientation.sum_sum_localIndex_criticalBranchSplitting_pos`).

So for `p' 0 ≠ 0` the perturbation trades the critical point for an ordinary `k`-fold point at the
origin, and the local index above is `k (k - 1)`, each pair of sheets being counted in both orders
(`TauCeti.HomologicalOrientation.localIndex_dslope_pow_smul_prodMk_eq`). For `k = 2` it is the
single double point of a perturbed cusp. The contribution of the model branch `z ^ k • (1, p z)` is
the local input for the algebraic count `δ` of double points in the adjunction inequality for
pseudoholomorphic curves in a four-manifold.

The local intersection numbers are computed as in
`TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic`, as the local index of
`(z, w) ↦ u_ε z - u_ε w` for a homological orientation of `ℂ²`.

## Main declarations

* `TauCeti.criticalBranchSplitting`: the perturbed branch `z ↦ g z • (1, p z)`.
* `TauCeti.criticalBranchSplitting_zero_right`, `TauCeti.criticalBranchSplitting_eq_of_rOut_le`,
  `TauCeti.criticalBranchSplitting_eq_prod_of_norm_le`: it is the critical branch for `ε = 0` and
  outside the ball of radius `β.rOut`, and `∏_{j < k} (z + j ε) • (1, p z)` on the closed ball of
  radius `β.rIn`.
* `TauCeti.contDiff_criticalBranchSplitting`, `TauCeti.contDiff_uncurry_criticalBranchSplitting`:
  it is smooth when `p` is, also jointly in `(ε, z)`.
* `TauCeti.criticalBranchSplitting_eq_zero_iff_tangencySplitting_eq_zero`,
  `TauCeti.criticalBranchSplitting_eq_zero_iff`,
  `TauCeti.criticalBranchSplitting_eq_criticalBranchSplitting_iff_of_ne`: its zeros and its double
  points on a set where `p` is injective.
* `TauCeti.hasDerivAt_criticalBranchSplitting_of_norm_lt`,
  `TauCeti.hasDerivAt_criticalBranchSplitting_of_rOut_lt`,
  `TauCeti.hasDerivAt_criticalBranchSplitting_of_tangencySplitting_eq_zero`: its complex
  derivative inside the ball of radius `β.rIn`, outside the ball of radius `β.rOut`, and at the
  roots.
* `TauCeti.eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos`,
  `TauCeti.eventually_forall_injective_fderiv_criticalBranchSplitting`: for small `ε ≠ 0` it is a
  symplectic immersion.
* `TauCeti.eventually_forall_mem_ball_of_criticalBranchSplitting_eq`: for small `ε` its double
  points in a compact set on which the critical branch is injective are close to the origin.
* `TauCeti.eventually_forall_norm_criticalBranchSplitting_sub_lt`: for small `ε` it is `C¹`-close to
  the critical branch, uniformly on `ℂ`.

In the namespace `TauCeti.HomologicalOrientation`:

* `localIndex_eq_one_of_apply_eq_sub_criticalBranchSplitting`: two sheets through the origin meet
  with local intersection number `1`.
* `sum_sum_localIndex_criticalBranchSplitting`,
  `sum_sum_localIndex_criticalBranchSplitting_pos`: summed over the pairs of sheets through the
  origin, the local intersection numbers add up to `k.choose 2`, which is positive for `k ≥ 2`.
* `localIndex_dslope_pow_smul_prodMk_pos`, `localIndex_dslope_pow_smul_prodMk_eq`: the local index
  at `(0, 0)` of the divided difference of a locally injective critical branch is positive, and it
  is `k (k - 1)` when `p' 0 ≠ 0`.
* `eventually_finite_and_finsum_localIndex_criticalBranchSplitting`,
  `eventually_finsum_localIndex_criticalBranchSplitting_pos`: the double points of a general
  perturbed branch are finitely many and count positively, with that local index as their total.
* `exists_contDiff_ncard_doublePoints_eq_localIndex_dslope`: a locally injective critical branch has
  `C¹`-small perturbations near the origin which are symplectic immersions with only transverse
  double points of local intersection number `1`, exactly as many as that local index.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix E.2 (the perturbation of critical branches into immersed ones
  with transverse positive self-intersections, and the adjunction inequality).
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. 141 (1995), 35–85.
-/

public section

noncomputable section

open Filter Finset Metric Module Topology
open scoped ContDiff

namespace TauCeti

variable (β : ContDiffBump (0 : ℂ)) (k : ℕ) (ε : ℂ) (p : ℂ → ℂ)

/-- **The cutoff perturbation of the critical branch `z ↦ z ^ k • (1, p z)`.** For a smooth bump
function `β` centred at `0`, the map `z ↦ g z • (1, p z)` with `g = tangencySplitting β k ε`: the
factor `z ^ k` of the branch is replaced by the polynomial `∏_{j < k} (z + j ε)` on the closed ball
of radius `β.rIn`, and kept outside the ball of radius `β.rOut`. -/
def criticalBranchSplitting (z : ℂ) : ℂ × ℂ :=
  tangencySplitting β k ε z • ((1 : ℂ), p z)

variable {β k ε p}

/-- The defining formula of the perturbed branch. -/
theorem criticalBranchSplitting_apply (z : ℂ) :
    criticalBranchSplitting β k ε p z = tangencySplitting β k ε z • ((1 : ℂ), p z) :=
  (rfl)

variable (β k p) in
/-- For `ε = 0` the perturbed branch is the critical branch `z ↦ z ^ k • (1, p z)`. -/
@[simp]
theorem criticalBranchSplitting_zero_right :
    criticalBranchSplitting β k 0 p = fun z ↦ z ^ k • ((1 : ℂ), p z) := by
  ext1 z
  rw [criticalBranchSplitting_apply, tangencySplitting_zero_right]

/-- Outside the ball of radius `β.rOut` the perturbed branch is the critical branch. -/
theorem criticalBranchSplitting_eq_of_rOut_le {z : ℂ} (hz : β.rOut ≤ ‖z‖) :
    criticalBranchSplitting β k ε p z = z ^ k • ((1 : ℂ), p z) := by
  rw [criticalBranchSplitting_apply, tangencySplitting_eq_pow_of_rOut_le hz]

/-- On the closed ball of radius `β.rIn` the perturbed branch is
`z ↦ ∏_{j < k} (z + j ε) • (1, p z)`. -/
theorem criticalBranchSplitting_eq_prod_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ β.rIn) :
    criticalBranchSplitting β k ε p z = (∏ j ∈ range k, (z + j * ε)) • ((1 : ℂ), p z) := by
  rw [criticalBranchSplitting_apply, tangencySplitting_eq_prod_of_norm_le hz]

/-- Near a point outside the closed ball of radius `β.rOut` the perturbed branch is the critical
branch. -/
theorem criticalBranchSplitting_eventuallyEq_pow {z : ℂ} (hz : β.rOut < ‖z‖) :
    criticalBranchSplitting β k ε p =ᶠ[𝓝 z] fun z ↦ z ^ k • ((1 : ℂ), p z) := by
  filter_upwards [tangencySplitting_eventuallyEq_pow (k := k) (ε := ε) hz] with w hw
  rw [criticalBranchSplitting_apply, hw]

/-- Near a point of the open ball of radius `β.rIn` the perturbed branch is
`z ↦ ∏_{j < k} (z + j ε) • (1, p z)`. -/
theorem criticalBranchSplitting_eventuallyEq_prod {z : ℂ} (hz : ‖z‖ < β.rIn) :
    criticalBranchSplitting β k ε p =ᶠ[𝓝 z]
      fun z ↦ (∏ j ∈ range k, (z + j * ε)) • ((1 : ℂ), p z) := by
  filter_upwards [tangencySplitting_eventuallyEq_prod (k := k) (ε := ε) hz] with w hw
  rw [criticalBranchSplitting_apply, hw]

variable (β k ε) in
/-- The perturbed branch is smooth, as a function of a real variable, when `p` is. -/
theorem contDiff_criticalBranchSplitting {n : ℕ∞} (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (criticalBranchSplitting β k ε p) :=
  (contDiff_tangencySplitting β k ε).smul (contDiff_const.prodMk hp)

variable (β k) in
/-- The perturbed branch is smooth jointly in the parameter `ε` and the point `z`, as a function of
real variables, when `p` is smooth. -/
theorem contDiff_uncurry_criticalBranchSplitting {n : ℕ∞} (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (Function.uncurry fun ε ↦ criticalBranchSplitting β k ε p) := by
  have h : (Function.uncurry fun ε ↦ criticalBranchSplitting β k ε p) = fun q : ℂ × ℂ ↦
      Function.uncurry (tangencySplitting β k) q • ((1 : ℂ), p q.2) :=
    funext fun q ↦ criticalBranchSplitting_apply q.2
  rw [h]
  exact (contDiff_uncurry_tangencySplitting β k).smul
    (contDiff_const.prodMk (hp.comp contDiff_snd))

variable (β k) in
/-- **The perturbed branch is `C¹`-close to the critical branch** for small `ε`, uniformly on
`ℂ`. -/
theorem eventually_forall_norm_criticalBranchSplitting_sub_lt (hp : ContDiff ℝ 1 p) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z,
      ‖criticalBranchSplitting β k ε p z - z ^ k • ((1 : ℂ), p z)‖ < δ ∧
      ‖fderiv ℝ (criticalBranchSplitting β k ε p) z -
        fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z‖ < δ := by
  have hu : ContDiff ℝ 1 (Function.uncurry fun ε ↦ criticalBranchSplitting β k ε p) :=
    contDiff_uncurry_criticalBranchSplitting β k hp
  have hu' := continuous_fderiv_slice_right (f := fun ε ↦ criticalBranchSplitting β k ε p) hu
  have h₀ := criticalBranchSplitting_zero_right β k p
  have hc : Continuous fun q : ℂ × ℂ ↦
      ‖criticalBranchSplitting β k q.1 p q.2 - q.2 ^ k • ((1 : ℂ), p q.2)‖ :=
    (hu.continuous.sub ((continuous_snd.pow k).smul
      (continuous_const.prodMk (hp.continuous.comp continuous_snd)))).norm
  have hc' : Continuous fun q : ℂ × ℂ ↦ ‖fderiv ℝ (criticalBranchSplitting β k q.1 p) q.2 -
      fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) q.2‖ := by
    refine (hu'.sub ?_).norm
    simpa only [h₀, Function.comp_def] using hu'.comp (Continuous.prodMk_right (0 : ℂ) |>.comp
      continuous_snd)
  -- On the ball where the cutoff is supported use compactness; the branch is unchanged outside it.
  filter_upwards [(isCompact_closedBall (0 : ℂ) β.rOut).eventually_forall_of_forall_eventually
    (P := fun ε z ↦ ‖criticalBranchSplitting β k ε p z - z ^ k • ((1 : ℂ), p z)‖ < δ ∧
      ‖fderiv ℝ (criticalBranchSplitting β k ε p) z -
        fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z‖ < δ)
    fun z _ ↦ (hc.continuousAt.eventually_lt continuousAt_const (by simpa [h₀] using hδ)).and
      (hc'.continuousAt.eventually_lt continuousAt_const (by simpa [h₀] using hδ))] with ε hε z
  by_cases hz : z ∈ closedBall (0 : ℂ) β.rOut
  · exact hε z hz
  · have hev := criticalBranchSplitting_eventuallyEq_pow (β := β) (k := k) (ε := ε) (p := p)
      (z := z) (by simpa using hz)
    rw [hev.fderiv_eq, hev.self_of_nhds]
    simpa using hδ

/-! ### Zeros and double points -/

/-- The perturbed branch vanishes exactly where the perturbation `tangencySplitting β k ε` does. -/
@[simp]
theorem criticalBranchSplitting_eq_zero_iff_tangencySplitting_eq_zero {z : ℂ} :
    criticalBranchSplitting β k ε p z = 0 ↔ tangencySplitting β k ε z = 0 := by
  simp only [criticalBranchSplitting_apply, smul_eq_zero, Prod.mk_eq_zero, one_ne_zero, false_and,
    or_false]

/-- **The zeros of the perturbed branch.** When `(β.rIn + k ‖ε‖) ^ k < 2 β.rIn ^ k`, the perturbed
branch vanishes exactly at the `k` points `-j ε` for `j < k`. -/
theorem criticalBranchSplitting_eq_zero_iff (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k)
    {z : ℂ} : criticalBranchSplitting β k ε p z = 0 ↔ ∃ j < k, z = -(j * ε) := by
  rw [criticalBranchSplitting_eq_zero_iff_tangencySplitting_eq_zero,
    tangencySplitting_eq_zero_iff hε]

/-- **The perturbed branch is injective away from its zeros.** On a set where `p` is injective,
two points have the same image exactly when they are equal or both zeros of the branch: where the
perturbation `g` does not vanish, `g z • (1, p z)` determines `p z`. -/
theorem criticalBranchSplitting_eq_criticalBranchSplitting_iff {S : Set ℂ} (hp : S.InjOn p)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    criticalBranchSplitting β k ε p z = criticalBranchSplitting β k ε p w ↔
      z = w ∨ criticalBranchSplitting β k ε p z = 0 ∧ criticalBranchSplitting β k ε p w = 0 := by
  rw [criticalBranchSplitting_eq_zero_iff_tangencySplitting_eq_zero,
    criticalBranchSplitting_eq_zero_iff_tangencySplitting_eq_zero]
  simp only [criticalBranchSplitting_apply, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    by_cases hg : tangencySplitting β k ε z = 0
    · exact Or.inr ⟨hg, h₁ ▸ hg⟩
    · rw [h₁] at h₂ hg
      exact Or.inl (hp hz hw (mul_left_cancel₀ hg h₂))
  · rintro (rfl | ⟨h₁, h₂⟩)
    · exact ⟨rfl, rfl⟩
    · simp [h₁, h₂]

/-- **The double points of the perturbed branch.** When `(β.rIn + k ‖ε‖) ^ k < 2 β.rIn ^ k`, two
distinct points of a set on which `p` is injective have the same image exactly when both are among
the roots `-j ε`, `j < k`: these all map to the origin. -/
theorem criticalBranchSplitting_eq_criticalBranchSplitting_iff_of_ne
    (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k) {S : Set ℂ} (hp : S.InjOn p) {z w : ℂ}
    (hz : z ∈ S) (hw : w ∈ S) (hzw : z ≠ w) :
    criticalBranchSplitting β k ε p z = criticalBranchSplitting β k ε p w ↔
      (∃ i < k, z = -(i * ε)) ∧ ∃ j < k, w = -(j * ε) := by
  rw [criticalBranchSplitting_eq_criticalBranchSplitting_iff hp hz hw, or_iff_right hzw,
    criticalBranchSplitting_eq_zero_iff hε, criticalBranchSplitting_eq_zero_iff hε]

/-! ### Derivatives -/

/-- **The derivative of the perturbed branch inside the cutoff.** At a point of the open ball of
radius `β.rIn`, where the perturbation `g = tangencySplitting β k ε` is a polynomial, the perturbed
branch has complex derivative `g z • (0, p' z) + g' z • (1, p z)`. -/
theorem hasDerivAt_criticalBranchSplitting_of_norm_lt {z : ℂ} (hz : ‖z‖ < β.rIn)
    (hp : DifferentiableAt ℂ p z) :
    HasDerivAt (criticalBranchSplitting β k ε p)
      (tangencySplitting β k ε z • ((0 : ℂ), deriv p z) +
        deriv (tangencySplitting β k ε) z • ((1 : ℂ), p z)) z := by
  have hP : DifferentiableAt ℂ (fun z ↦ ∏ j ∈ range k, (z + j * ε)) z := by fun_prop
  have hg : DifferentiableAt ℂ (tangencySplitting β k ε) z :=
    hP.congr_of_eventuallyEq (tangencySplitting_eventuallyEq_prod hz)
  exact hg.hasDerivAt.fun_smul ((hasDerivAt_const z (1 : ℂ)).prodMk hp.hasDerivAt)

/-- The critical branch `z ↦ z ^ k • (1, p z)` has complex derivative
`z ^ k • (0, p' z) + k z ^ (k - 1) • (1, p z)`. -/
private theorem hasDerivAt_pow_smul_prodMk {z : ℂ} (hp : DifferentiableAt ℂ p z) :
    HasDerivAt (fun z ↦ z ^ k • ((1 : ℂ), p z))
      (z ^ k • ((0 : ℂ), deriv p z) + (k * z ^ (k - 1)) • ((1 : ℂ), p z)) z :=
  (hasDerivAt_pow k z).fun_smul ((hasDerivAt_const z (1 : ℂ)).prodMk hp.hasDerivAt)

/-- Away from the origin, `ω ⊕ ω` is positive on the images of the frame `(1, I)` under the
derivative of the critical branch `z ↦ z ^ k • (1, p z)`, whose first component `z ^ k` has nonzero
derivative there. -/
private theorem prod_stdComplexSymplecticForm_fderiv_pow_smul_prodMk_pos (hk : k ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hp : DifferentiableAt ℂ p z) :
    0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z 1)
      (fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z Complex.I) := by
  refine (hasDerivAt_pow_smul_prodMk hp).prod_stdComplexSymplecticForm_fderiv_one_I_pos
    fun h ↦ ?_
  have h₁ := congrArg Prod.fst h
  simp [hk, hz] at h₁

/-- **The derivative of the perturbed branch outside the cutoff.** At a point outside the closed
ball of radius `β.rOut`, the perturbed branch is the critical branch, with complex derivative
`z ^ k • (0, p' z) + k z ^ (k - 1) • (1, p z)`. -/
theorem hasDerivAt_criticalBranchSplitting_of_rOut_lt {z : ℂ} (hz : β.rOut < ‖z‖)
    (hp : DifferentiableAt ℂ p z) :
    HasDerivAt (criticalBranchSplitting β k ε p)
      (z ^ k • ((0 : ℂ), deriv p z) + (k * z ^ (k - 1)) • ((1 : ℂ), p z)) z :=
  (hasDerivAt_pow_smul_prodMk hp).congr_of_eventuallyEq
    (criticalBranchSplitting_eventuallyEq_pow hz)

/-- **The derivative of the perturbed branch at a root.** When
`(β.rIn + k ‖ε‖) ^ k < 2 β.rIn ^ k`, at a zero `z` of the perturbation
`g = tangencySplitting β k ε` the perturbed branch has complex derivative `g' z • (1, p z)`: the
sheet through the origin at `z` is tangent to the complex line spanned by `(1, p z)`. -/
theorem hasDerivAt_criticalBranchSplitting_of_tangencySplitting_eq_zero
    (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k) {z : ℂ} (hz : tangencySplitting β k ε z = 0)
    (hp : DifferentiableAt ℂ p z) :
    HasDerivAt (criticalBranchSplitting β k ε p)
      (deriv (tangencySplitting β k ε) z • ((1 : ℂ), p z)) z := by
  have h := hasDerivAt_criticalBranchSplitting_of_norm_lt (k := k) (ε := ε)
    (norm_lt_rIn_of_tangencySplitting_eq_zero hε hz) hp
  rwa [hz, zero_smul, zero_add] at h

/-! ### The perturbed branch is a symplectic immersion -/

/-- Inside the ball of radius `β.rIn` the perturbed branch is holomorphic, and for `ε ≠ 0` its
derivative `g' • (1, p) + g • (0, p')` does not vanish at the origin, nor where `p' ≠ 0`: the roots
of `g` are simple, so `g' 0 ≠ 0`, and `g ≠ 0` where `g' = 0`. -/
private theorem prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos_of_norm_lt
    (hk : k ≠ 0) (hε₀ : ε ≠ 0) (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k) {z : ℂ}
    (hz : ‖z‖ < β.rIn) (hp : DifferentiableAt ℂ p z) (hp' : z ≠ 0 → deriv p z ≠ 0) :
    0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ (criticalBranchSplitting β k ε p) z 1)
      (fderiv ℝ (criticalBranchSplitting β k ε p) z Complex.I) := by
  refine (hasDerivAt_criticalBranchSplitting_of_norm_lt hz hp)
    |>.prod_stdComplexSymplecticForm_fderiv_one_I_pos fun h ↦ ?_
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    mul_one, zero_add, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  rw [h₁, zero_mul, add_zero] at h₂
  rcases mul_eq_zero.1 h₂ with hg | hp0
  · obtain ⟨j, hj, rfl⟩ := (tangencySplitting_eq_zero_iff hε).1 hg
    exact deriv_tangencySplitting_ne_zero hε₀ hε hj h₁
  · obtain rfl := not_imp_comm.1 hp' (not_not.2 hp0)
    exact deriv_tangencySplitting_ne_zero hε₀ hε (Nat.pos_of_ne_zero hk) (by simpa using h₁)

variable (β k) in
/-- On a closed annulus `r ≤ ‖z‖ ≤ β.rOut` with `r > 0`, positivity persists for small `ε` from
`ε = 0`, where the branch is holomorphic with nonzero derivative, by continuity in `(ε, z)` and
compactness. -/
private theorem eventually_forall_annulus_prod_stdComplexSymplecticForm_fderiv_pos (hk : k ≠ 0)
    (hp : Differentiable ℂ p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ closedBall (0 : ℂ) β.rOut ∩ {z | r ≤ ‖z‖},
      0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ (criticalBranchSplitting β k ε p) z 1)
        (fderiv ℝ (criticalBranchSplitting β k ε p) z Complex.I) := by
  have hpC : ContDiff ℝ 1 p := (hp.contDiff (n := 1)).restrict_scalars ℝ
  -- For `ε = 0` the branch is holomorphic, with nonzero derivative away from the origin.
  refine ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).eventually_forall_fderiv_mem
    (f := fun ε ↦ criticalBranchSplitting β k ε p)
    (contDiff_uncurry_criticalBranchSplitting β k hpC)
    isOpen_setOf_prod_stdComplexSymplecticForm_pos fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, criticalBranchSplitting_zero_right]
  exact prod_stdComplexSymplecticForm_fderiv_pow_smul_prodMk_pos hk
    (ne_zero_of_norm_ne_zero (hr.trans_le hz.2).ne') (hp z)

variable (β k) in
/-- **The perturbed branch is a symplectic curve.** Let `k ≠ 0`, and let `p` be holomorphic with
`p' ≠ 0` at the points `z ≠ 0` near the origin; `p' 0` may vanish. For every small enough `ε ≠ 0`,
the standard symplectic form `ω ⊕ ω` of `ℂ²` is positive on the images of the oriented frame
`(1, I)` under the derivative of the perturbed branch, at every point. -/
theorem eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos
    (hk : k ≠ 0) (hp : Differentiable ℂ p) (hp' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv p z ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z : ℂ, 0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ (criticalBranchSplitting β k ε p) z 1)
      (fderiv ℝ (criticalBranchSplitting β k ε p) z Complex.I) := by
  -- A radius `r ≤ β.rIn` below which `p'` vanishes at most at the origin.
  obtain ⟨r₀, hr₀, hr₀p⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hp')
  have hr : 0 < min r₀ β.rIn := lt_min hr₀ β.rIn_pos
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_rIn_add_mul_norm_pow_lt β k),
    nhdsWithin_le_nhds (eventually_forall_annulus_prod_stdComplexSymplecticForm_fderiv_pos β k hk
      hp hr)] with ε (hε₀ : ε ≠ 0) hε hεK z
  rcases lt_or_ge ‖z‖ (min r₀ β.rIn) with hz | hz
  · exact prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos_of_norm_lt hk hε₀ hε
      (hz.trans_le (min_le_right _ _)) (hp z)
      (hr₀p z (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))))
  rcases le_or_gt ‖z‖ β.rOut with hz' | hz'
  · exact hεK z ⟨mem_closedBall_zero_iff.2 hz', hz⟩
  · rw [(criticalBranchSplitting_eventuallyEq_pow hz').fderiv_eq]
    exact prod_stdComplexSymplecticForm_fderiv_pow_smul_prodMk_pos hk
      (ne_zero_of_norm_ne_zero (β.rOut_pos.trans hz').ne') (hp z)

variable (β k) in
/-- **The perturbed branch is an immersion.** Let `k ≠ 0`, and let `p` be holomorphic with
`p' ≠ 0` at the points `z ≠ 0` near the origin; `p' 0` may vanish. For every small enough `ε ≠ 0`,
the real derivative of the perturbed branch is injective at every point. -/
theorem eventually_forall_injective_fderiv_criticalBranchSplitting
    (hk : k ≠ 0) (hp : Differentiable ℂ p) (hp' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv p z ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z : ℂ,
      Function.Injective (fderiv ℝ (criticalBranchSplitting β k ε p) z) := by
  filter_upwards [eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos
    β k hk hp hp'] with ε hε z
  exact (stdComplexSymplecticForm.prod stdComplexSymplecticForm).isAlt
    |>.injective_of_apply_one_I_ne_zero
      (L := (fderiv ℝ (criticalBranchSplitting β k ε p) z : ℂ →ₗ[ℝ] ℂ × ℂ)) (hε z).ne'

/-! ### The double points of a general perturbed branch -/

/-- The critical branch `z ↦ z ^ k • (1, p z)` is critical exactly at the origin, for `k ≥ 2`. -/
private theorem deriv_pow_smul_prodMk_eq_zero_iff (hk : 2 ≤ k) (hp : Differentiable ℂ p) {z : ℂ} :
    deriv (fun z ↦ z ^ k • ((1 : ℂ), p z)) z = 0 ↔ z = 0 := by
  rw [(hasDerivAt_pow_smul_prodMk (hp z)).deriv]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    simpa [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega] using h₁
  · rintro rfl
    simp [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega]

private theorem differentiable_pow_smul_prodMk (hp : Differentiable ℂ p) :
    Differentiable ℂ fun z ↦ z ^ k • ((1 : ℂ), p z) := fun z ↦
  (hasDerivAt_pow_smul_prodMk (hp z)).differentiableAt

private theorem continuous_dslope_pow_smul_prodMk (hp : Differentiable ℂ p) :
    Continuous fun q : ℂ × ℂ ↦ dslope (fun z ↦ z ^ k • ((1 : ℂ), p z)) q.1 q.2 :=
  continuous_iff_continuousAt.2 fun q ↦
    (((differentiable_pow_smul_prodMk hp).analyticAt q.1).dslope_uncurry
      ((differentiable_pow_smul_prodMk hp).analyticAt q.2)).continuousAt

/-- If the critical branch `z ↦ z ^ k • (1, p z)`, `k ≥ 2`, is injective near the origin, then `p`
is not constant, so its critical points are isolated. -/
private theorem eventually_deriv_ne_zero_of_injOn (hk : 2 ≤ k) (hp : Differentiable ℂ p)
    {K : Set ℂ} (hK : K ∈ 𝓝 0) (hinj : K.InjOn fun z ↦ z ^ k • ((1 : ℂ), p z)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv p z ≠ 0 := by
  refine AnalyticOnNhd.eventually_deriv_ne_zero_of_not_eqOn_const
    (hp.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ ?_ (Set.mem_univ 0)
  rintro ⟨c, hc⟩
  -- If `p = c`, a primitive `k`th root of unity `ζ` gives the points `z ≠ ζ z` with equal images.
  have hζ := Complex.isPrimitiveRoot_exp k (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  obtain ⟨z, ⟨w, hw, hwz, h⟩, hz⟩ := ((eventually_nhdsNE_exists_ne_pow_prodMk_eq (f := p)
    hζ.pow_eq_one (hζ.ne_one (by omega))
    (.of_forall fun z ↦ (hc (Set.mem_univ _)).trans (hc (Set.mem_univ z)).symm) hK).and
      (nhdsWithin_le_nhds hK)).exists
  rw [Prod.mk.injEq] at h
  exact hwz (hinj hw hz (by simp only [h.1, h.2]))

variable (β) in
/-- **The double points of the perturbed branch shrink to the origin.** Let `k ≠ 0`, let `p` be
holomorphic, and let the critical branch `z ↦ z ^ k • (1, p z)` be injective on a compact set `K`.
For every `r > 0` and every small enough `ε`, two distinct points of `K` with the same image under
the perturbed branch lie in the open ball of radius `r`. -/
theorem eventually_forall_mem_ball_of_criticalBranchSplitting_eq (hk : k ≠ 0)
    (hp : Differentiable ℂ p) {K : Set ℂ} (hK : IsCompact K)
    (hinj : K.InjOn fun z ↦ z ^ k • ((1 : ℂ), p z)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ K, ∀ w ∈ K, z ≠ w →
      criticalBranchSplitting β k ε p z = criticalBranchSplitting β k ε p w →
        z ∈ ball 0 r ∧ w ∈ ball 0 r := by
  have hpC : ContDiff ℝ 1 p := (hp.contDiff (n := 1)).restrict_scalars ℝ
  have hu : ContDiff ℝ 1 (Function.uncurry fun ε ↦ criticalBranchSplitting β k ε p) :=
    contDiff_uncurry_criticalBranchSplitting β k hpC
  have hQ : IsCompact ((K ×ˢ K) \ (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r)) :=
    (hK.prod hK).diff (isOpen_ball.prod isOpen_ball)
  refine (hQ.eventually_forall_eq_of_apply_eq (x₀ := 0)
    (fun _ _ ↦ ⟨hu.contDiffAt, hu.contDiffAt⟩) one_ne_zero ?_).mono
    fun ε hε z hz w hw hzw h ↦ by_contra fun hzw' ↦ hzw (hε (z, w) ⟨⟨hz, hw⟩, hzw'⟩ h)
  -- For `ε = 0` the branch is injective on `K` and immersed away from the origin.
  rintro ⟨z, w⟩ ⟨⟨hz, hw⟩, hzw⟩ h
  simp only [criticalBranchSplitting_zero_right] at h ⊢
  obtain rfl : z = w := hinj hz hw h
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact hzw ⟨mem_ball_self hr, mem_ball_self hr⟩
  exact ⟨rfl, (stdComplexSymplecticForm.prod stdComplexSymplecticForm).isAlt
    |>.injective_of_apply_one_I_ne_zero
      (L := (fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z : ℂ →ₗ[ℝ] ℂ × ℂ))
      (prod_stdComplexSymplecticForm_fderiv_pow_smul_prodMk_pos hk hz₀ (hp z)).ne'⟩

/-- The holomorphic family `z ↦ ∏_{j < k} (z + j ε) • (1, p z)`, which is the perturbed branch on
the ball of radius `β.rIn`, is entire with jointly continuous derivative. -/
private theorem differentiable_and_continuous_deriv_prod_smul (hp : Differentiable ℂ p) :
    (∀ ε : ℂ, Differentiable ℂ fun z ↦ (∏ j ∈ range k, (z + j * ε)) • ((1 : ℂ), p z)) ∧
      Continuous fun q : ℂ × ℂ ↦
        deriv (fun z ↦ (∏ j ∈ range k, (z + j * q.1)) • ((1 : ℂ), p z)) q.2 := by
  have hC : ContDiff ℂ 1 fun q : ℂ × ℂ ↦ (∏ j ∈ range k, (q.2 + j * q.1)) • ((1 : ℂ), p q.2) :=
    (contDiff_prod fun j _ ↦ contDiff_snd.add (contDiff_const.mul contDiff_fst)).smul
      (contDiff_const.prodMk (hp.contDiff.comp contDiff_snd))
  refine ⟨fun ε ↦ (hC.comp (contDiff_prodMk_right ε)).differentiable one_ne_zero, ?_⟩
  exact (continuous_fderiv_slice_right
    (f := fun ε z : ℂ ↦ (∏ j ∈ range k, (z + j * ε)) • ((1 : ℂ), p z)) hC).clm_apply
      continuous_const

/-- Inside the ball of radius `β.rIn`, the holomorphic expression of the perturbed branch has
nonzero derivative where the real derivative of the perturbed branch is injective. -/
private theorem deriv_prod_smul_ne_zero {z : ℂ} (hz : ‖z‖ < β.rIn) (hp : Differentiable ℂ p)
    (h : Function.Injective (fderiv ℝ (criticalBranchSplitting β k ε p) z)) :
    deriv (fun z ↦ (∏ j ∈ range k, (z + j * ε)) • ((1 : ℂ), p z)) z ≠ 0 := by
  intro h₀
  have hd := ((differentiable_and_continuous_deriv_prod_smul (k := k) hp).1 ε z).hasDerivAt
  rw [h₀] at hd
  refine one_ne_zero (α := ℂ) (h ?_)
  rw [(criticalBranchSplitting_eventuallyEq_prod hz).fderiv_eq, hd.complexToReal_fderiv'.fderiv]
  simp

/-! ### Local intersection numbers of the sheets through the origin -/

namespace HomologicalOrientation

variable {n : ℕ} (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) (hn : finrank ℝ (ℂ × ℂ) = n)

include hn

/-- **Two sheets through the origin meet transversally.** When `ε ≠ 0` and
`(β.rIn + k ‖ε‖) ^ k < 2 β.rIn ^ k`, the sheets of the perturbed branch at the roots `-i ε` and
`-j ε`, with `p (-i ε) ≠ p (-j ε)`, meet at the origin with local intersection number `1`: the
local index at `(-i ε, -j ε)` of `F (z, w) = u_ε z - u_ε w` is `1`. -/
theorem localIndex_eq_one_of_apply_eq_sub_criticalBranchSplitting {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ q, F q = criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2)
    (hε₀ : ε ≠ 0) (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k) {i j : ℕ} (hi : i < k)
    (hj : j < k) (hpi : DifferentiableAt ℂ p (-(i * ε))) (hpj : DifferentiableAt ℂ p (-(j * ε)))
    (hpij : p (-(i * ε)) ≠ p (-(j * ε))) :
    o.localIndex o F (-(i * ε), -(j * ε)) = 1 := by
  have hroot : ∀ {l : ℕ}, l < k → tangencySplitting β k ε (-(l * ε)) = 0 := fun hl ↦
    (tangencySplitting_eq_zero_iff hε).2 ⟨_, hl, rfl⟩
  refine o.localIndex_eq_one_of_apply_eq_sub hn hF
    (hasDerivAt_criticalBranchSplitting_of_tangencySplitting_eq_zero hε (hroot hi) hpi)
    (hasDerivAt_criticalBranchSplitting_of_tangencySplitting_eq_zero hε (hroot hj) hpj)
    (LinearIndependent.pair_iff.2 fun s t hst ↦ ?_)
  -- The tangent lines `(1, p (-i ε))` and `(1, p (-j ε))` are distinct, and the derivatives of
  -- the perturbation at the roots are nonzero.
  have ha := deriv_tangencySplitting_ne_zero hε₀ hε hi
  have hb := deriv_tangencySplitting_ne_zero hε₀ hε hj
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.mk_eq_zero] at hst
  obtain ⟨h₁, h₂⟩ := hst
  have hs : s * deriv (tangencySplitting β k ε) (-(i * ε)) = 0 := by
    have h : s * deriv (tangencySplitting β k ε) (-(i * ε)) * (p (-(i * ε)) - p (-(j * ε))) = 0 :=
      by linear_combination h₂ - p (-(j * ε)) * h₁
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hpij)
  have hs' : s = 0 := (mul_eq_zero.1 hs).resolve_right ha
  rw [hs, zero_add] at h₁
  exact ⟨hs', (mul_eq_zero.1 h₁).resolve_right hb⟩

/-- **The pairs of sheets through the origin count `k.choose 2`.** When `ε ≠ 0` and
`(β.rIn + k ‖ε‖) ^ k < 2 β.rIn ^ k`, and `p` is holomorphic and injective on the open ball of
radius `β.rIn`, the local intersection numbers of the pairs of sheets of the perturbed branch at
the roots `-i ε` and `-j ε`, summed over the pairs `i < j < k`, add up to `k.choose 2`: each of the
`k (k - 1) / 2` unordered pairs counts `1`. -/
theorem sum_sum_localIndex_criticalBranchSplitting {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ q, F q = criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2)
    (hε₀ : ε ≠ 0) (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k)
    (hp : DifferentiableOn ℂ p (ball (0 : ℂ) β.rIn)) (hinj : (ball (0 : ℂ) β.rIn).InjOn p) :
    ∑ j ∈ range k, ∑ i ∈ range j, o.localIndex o F (-(i * ε), -(j * ε)) = k.choose 2 := by
  have hroot : ∀ {l : ℕ}, l < k → -((l : ℂ) * ε) ∈ ball (0 : ℂ) β.rIn := fun hl ↦
    mem_ball_zero_iff.2 (norm_lt_rIn_of_tangencySplitting_eq_zero hε
      ((tangencySplitting_eq_zero_iff hε).2 ⟨_, hl, rfl⟩))
  have hpd : ∀ {l : ℕ}, l < k → DifferentiableAt ℂ p (-(l * ε)) := fun hl ↦
    hp.differentiableAt (isOpen_ball.mem_nhds (hroot hl))
  have hrow : ∀ j ∈ range k, ∑ i ∈ range j, o.localIndex o F (-(i * ε), -(j * ε)) = j := by
    intro j hj
    have hj' := mem_range.1 hj
    calc ∑ i ∈ range j, o.localIndex o F (-(i * ε), -(j * ε)) = ∑ _i ∈ range j, (1 : ℤ) :=
          sum_congr rfl fun i hi ↦ by
            have hi' := mem_range.1 hi
            refine o.localIndex_eq_one_of_apply_eq_sub_criticalBranchSplitting hn hF hε₀ hε
              (hi'.trans hj') hj' (hpd (hi'.trans hj')) (hpd hj') fun h ↦ ?_
            have hij := hinj (hroot (hi'.trans hj')) (hroot hj') h
            simp only [neg_inj, mul_eq_mul_right_iff, hε₀, or_false, Nat.cast_inj] at hij
            omega
      _ = j := by simp
  rw [sum_congr rfl hrow, ← Nat.cast_sum, sum_range_id, Nat.choose_two_right]

/-- **A critical branch contributes positively.** Under the hypotheses of
`TauCeti.HomologicalOrientation.sum_sum_localIndex_criticalBranchSplitting`, for a critical branch,
`k ≥ 2`, the pairs of sheets of the perturbed branch through the origin count positively. -/
theorem sum_sum_localIndex_criticalBranchSplitting_pos {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ q, F q = criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2)
    (hε₀ : ε ≠ 0) (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k)
    (hp : DifferentiableOn ℂ p (ball (0 : ℂ) β.rIn)) (hinj : (ball (0 : ℂ) β.rIn).InjOn p)
    (hk : 2 ≤ k) :
    0 < ∑ j ∈ range k, ∑ i ∈ range j, o.localIndex o F (-(i * ε), -(j * ε)) := by
  rw [o.sum_sum_localIndex_criticalBranchSplitting hn hF hε₀ hε hp hinj]
  exact_mod_cast Nat.choose_pos hk

/-! ### The count of the double points of a general perturbed branch -/

variable {D : C(ℂ × ℂ, ℂ × ℂ)}

/-- **The local index of a critical branch is positive.** Let `k ≥ 2`, let `p` be holomorphic, and
let the critical branch `u z = z ^ k • (1, p z)` be injective near the origin. Then the divided
difference `D (z, w) = (u w - u z) / (w - z)` has positive local index at `(0, 0)`. -/
theorem localIndex_dslope_pow_smul_prodMk_pos (hk : 2 ≤ k) (hp : Differentiable ℂ p)
    (hinj : ∃ U ∈ 𝓝 (0 : ℂ), U.InjOn fun z ↦ z ^ k • ((1 : ℂ), p z))
    (hD : ∀ q, D q = dslope (fun z ↦ z ^ k • ((1 : ℂ), p z)) q.1 q.2) :
    0 < o.localIndex o D (0, 0) :=
  o.localIndex_dslope_pos hn ((differentiable_pow_smul_prodMk hp).analyticAt 0) hinj
    ((deriv_pow_smul_prodMk_eq_zero_iff hk hp).2 rfl) (.of_forall hD)

variable (β) in
/-- **The count of the double points of a perturbed critical branch.** Let `k ≥ 2`, let `p` be
holomorphic, and let the critical branch `u z = z ^ k • (1, p z)` be injective on a compact
neighbourhood `K` of the origin. Then for every small enough `ε ≠ 0` the perturbed branch `u_ε` has
only finitely many double points in `K`, that is pairs `(z, w)` with `z ≠ w` and `u_ε z = u_ε w`. At
each of them the local intersection number, the local index of `F (z, w) = u_ε z - u_ε w`, is
positive, and these numbers add up to the local index at `(0, 0)` of the divided difference
`D (z, w) = (u w - u z) / (w - z)` of the critical branch itself. In particular the sum depends
neither on `ε` nor on the cutoff `β`. -/
theorem eventually_finite_and_finsum_localIndex_criticalBranchSplitting (hk : 2 ≤ k)
    (hp : Differentiable ℂ p) {K : Set ℂ} (hK : IsCompact K) (hK₀ : K ∈ 𝓝 0)
    (hinj : K.InjOn fun z ↦ z ^ k • ((1 : ℂ), p z))
    (hD : ∀ q, D q = dslope (fun z ↦ z ^ k • ((1 : ℂ), p z)) q.1 q.2) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      {q ∈ K.offDiag |
        criticalBranchSplitting β k ε p q.1 = criticalBranchSplitting β k ε p q.2}.Finite ∧
      ∀ F : C(ℂ × ℂ, ℂ × ℂ),
        (∀ q, F q = criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2) →
        (∀ q ∈ K.offDiag, criticalBranchSplitting β k ε p q.1 =
          criticalBranchSplitting β k ε p q.2 → 0 < o.localIndex o F q) ∧
        ∑ᶠ q ∈ {q ∈ K.offDiag |
          criticalBranchSplitting β k ε p q.1 = criticalBranchSplitting β k ε p q.2},
            o.localIndex o F q = o.localIndex o D (0, 0) := by
  have hk₀ : k ≠ 0 := by omega
  -- A closed ball inside `K` on which the perturbed branch is the holomorphic family `v ε`.
  obtain ⟨r₀, hr₀, hr₀K⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hK₀
  obtain ⟨r, hr, hrr⟩ := exists_between (lt_min hr₀ β.rIn_pos)
  have hrK : closedBall (0 : ℂ) r ⊆ K :=
    (closedBall_subset_closedBall (hrr.le.trans (min_le_left _ _))).trans hr₀K
  have hrIn : ∀ z ∈ ball (0 : ℂ) r, ‖z‖ < β.rIn := fun z hz ↦
    (mem_ball_zero_iff.1 hz).trans (hrr.trans_le (min_le_right _ _))
  let v (ε z : ℂ) : ℂ × ℂ := (∏ j ∈ range k, (z + j * ε)) • ((1 : ℂ), p z)
  have hv₀ : v 0 = fun z ↦ z ^ k • ((1 : ℂ), p z) := by ext1 z; simp [v]
  obtain ⟨hvd, hvc⟩ := differentiable_and_continuous_deriv_prod_smul (k := k) hp
  have hcount := o.eventually_finite_and_finsum_localIndex_eq hn (u := v) (x₀ := 0) isOpen_univ
    (fun ε ↦ (hvd ε).differentiableOn) hvc.continuousOn hr (Set.subset_univ _)
    (by rw [hv₀]; exact hinj.mono hrK)
    (fun z _ ↦ by rw [hv₀]; exact deriv_pow_smul_prodMk_eq_zero_iff hk hp)
    (fun q _ ↦ by rw [hv₀]; exact hD q)
  filter_upwards [nhdsWithin_le_nhds hcount,
    nhdsWithin_le_nhds (eventually_forall_mem_ball_of_criticalBranchSplitting_eq β hk₀ hp hK hinj
      hr), eventually_forall_injective_fderiv_criticalBranchSplitting β k hk₀ hp
      (eventually_deriv_ne_zero_of_injOn hk hp hK₀ hinj)] with ε hε hball himm
  obtain ⟨hfin, hsum⟩ := hε fun z hz ↦ deriv_prod_smul_ne_zero (hrIn z hz) hp (himm z)
  have huv : ∀ z ∈ ball (0 : ℂ) r, criticalBranchSplitting β k ε p z = v ε z := fun z hz ↦
    criticalBranchSplitting_eq_prod_of_norm_le (hrIn z hz).le
  have hS : {q ∈ K.offDiag | criticalBranchSplitting β k ε p q.1 =
      criticalBranchSplitting β k ε p q.2} = {q ∈ (ball 0 r).offDiag | v ε q.1 = v ε q.2} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨hz, hw, hzw⟩, h⟩
      obtain ⟨hz', hw'⟩ := hball z hz w hw hzw h
      exact ⟨⟨hz', hw', hzw⟩, by rwa [← huv z hz', ← huv w hw']⟩
    · rintro ⟨⟨hz, hw, hzw⟩, h⟩
      exact ⟨⟨hrK (ball_subset_closedBall hz), hrK (ball_subset_closedBall hw), hzw⟩,
        by rwa [huv z hz, huv w hw]⟩
  have hF' {F : C(ℂ × ℂ, ℂ × ℂ)} (hF : ∀ q, F q =
      criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2) :
      ∀ q ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, F q = v ε q.1 - v ε q.2 := fun q hq ↦ by
    rw [hF, huv _ hq.1, huv _ hq.2]
  refine ⟨hS ▸ hfin, fun F hF ↦ ⟨fun q hqK hq ↦ ?_,
    (finsum_mem_congr hS fun _ _ ↦ rfl).trans (hsum F (hF' hF))⟩⟩
  obtain ⟨hqr, hq'⟩ : q ∈ {q ∈ (ball 0 r).offDiag | v ε q.1 = v ε q.2} := hS ▸ ⟨hqK, hq⟩
  exact o.localIndex_pos_of_finite_doublePoints hn isOpen_ball
    (fun z _ ↦ (hvd ε).analyticAt z) hfin hqr hq'
    (eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hqr.1, hqr.2.1⟩) (hF' hF))

variable (β) in
/-- **A general critical branch contributes positively.** Let `k ≥ 2`, let `p` be holomorphic, and
let the critical branch `z ↦ z ^ k • (1, p z)` be injective on a compact neighbourhood `K` of the
origin. Then for every small enough `ε ≠ 0` the local intersection numbers at the double points of
the perturbed branch in `K` have a positive sum; in particular there is a double point. -/
theorem eventually_finsum_localIndex_criticalBranchSplitting_pos (hk : 2 ≤ k)
    (hp : Differentiable ℂ p) {K : Set ℂ} (hK : IsCompact K) (hK₀ : K ∈ 𝓝 0)
    (hinj : K.InjOn fun z ↦ z ^ k • ((1 : ℂ), p z)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ F : C(ℂ × ℂ, ℂ × ℂ),
      (∀ q, F q = criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2) →
      0 < ∑ᶠ q ∈ {q ∈ K.offDiag |
        criticalBranchSplitting β k ε p q.1 = criticalBranchSplitting β k ε p q.2},
          o.localIndex o F q := by
  let D : C(ℂ × ℂ, ℂ × ℂ) := ⟨_, continuous_dslope_pow_smul_prodMk (k := k) hp⟩
  filter_upwards [o.eventually_finite_and_finsum_localIndex_criticalBranchSplitting β hn hk hp hK
    hK₀ hinj (D := D) fun _ ↦ rfl] with ε hε F hF
  rw [(hε.2 F hF).2]
  exact o.localIndex_dslope_pow_smul_prodMk_pos hn hk hp ⟨K, hK₀, hinj⟩ fun _ ↦ rfl

/-- When `p` is injective on a set `K` containing the ball of radius `β.rIn`, the local intersection
numbers of the perturbed branch over the ordered pairs of distinct points of `K` with the same image
add up to `k (k - 1)`: these pairs are the pairs of distinct roots, and each counts `1`. -/
private theorem finsum_localIndex_criticalBranchSplitting_eq {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ q, F q = criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2)
    (hε₀ : ε ≠ 0) (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k) (hp : Differentiable ℂ p)
    {K : Set ℂ} (hβK : ball 0 β.rIn ⊆ K) (hinj : K.InjOn p) :
    ∑ᶠ q ∈ {q ∈ K.offDiag |
      criticalBranchSplitting β k ε p q.1 = criticalBranchSplitting β k ε p q.2},
        o.localIndex o F q = k * (k - 1) := by
  have hroot : ∀ {l : ℕ}, l < k → -((l : ℂ) * ε) ∈ K := fun hl ↦ hβK
    (mem_ball_zero_iff.2 (norm_lt_rIn_of_tangencySplitting_eq_zero hε
      ((tangencySplitting_eq_zero_iff hε).2 ⟨_, hl, rfl⟩)))
  let φ : ℕ × ℕ → ℂ × ℂ := fun i ↦ (-(i.1 * ε), -(i.2 * ε))
  have hφ : Function.Injective φ := fun i j h ↦ by
    simpa [φ, hε₀, Prod.ext_iff] using h
  have hS : {q ∈ K.offDiag | criticalBranchSplitting β k ε p q.1 =
      criticalBranchSplitting β k ε p q.2} = ((range k).offDiag.image φ : Finset (ℂ × ℂ)) := by
    ext ⟨z, w⟩
    simp only [Set.mem_ofPred_eq, Set.mem_offDiag, coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_offDiag, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨hz, hw, hzw⟩, h⟩
      obtain ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩ :=
        (criticalBranchSplitting_eq_criticalBranchSplitting_iff_of_ne hε hinj hz hw hzw).1 h
      exact ⟨i, j, ⟨hi, hj, fun hij ↦ hzw (by rw [hij])⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj, hij⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hne : -((i : ℂ) * ε) ≠ -(j * ε) := by simpa [hε₀] using hij
      exact ⟨⟨hroot hi, hroot hj, hne⟩,
        (criticalBranchSplitting_eq_criticalBranchSplitting_iff_of_ne hε hinj (hroot hi) (hroot hj)
          hne).2 ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩⟩
  -- Each pair of distinct roots is a transverse double point, so it counts `1`.
  have hone : ∀ i ∈ (range k).offDiag, o.localIndex o F (φ i) = 1 := by
    intro i hi
    obtain ⟨hi₁, hi₂, hij⟩ := mem_offDiag.1 hi
    rw [mem_range] at hi₁ hi₂
    exact o.localIndex_eq_one_of_apply_eq_sub_criticalBranchSplitting hn hF hε₀ hε hi₁ hi₂ (hp _)
      (hp _) fun h ↦ hij (by simpa [hε₀] using hinj (hroot hi₁) (hroot hi₂) h)
  rw [finsum_mem_congr hS fun _ _ ↦ rfl, finsum_mem_coe_finset, sum_image hφ.injOn,
    sum_congr rfl hone]
  simp [offDiag_card, Nat.cast_sub (Nat.le_mul_self k)]
  ring

/-- **The local index of a critical branch with `p' 0 ≠ 0` is `k (k - 1)`.** Let `k ≥ 2` and let `p`
be holomorphic with `p' 0 ≠ 0`. Then the divided difference `D (z, w) = (u w - u z) / (w - z)` of
the critical branch `u z = z ^ k • (1, p z)` has local index `k (k - 1)` at `(0, 0)`. For the cusp
`z ↦ (z ^ 2, z ^ 3)` this is `2`: the perturbed cusp has one double point, counted once for each
order of its two preimages. -/
theorem localIndex_dslope_pow_smul_prodMk_eq (hk : 2 ≤ k) (hp : Differentiable ℂ p)
    (hp' : deriv p 0 ≠ 0) (hD : ∀ q, D q = dslope (fun z ↦ z ^ k • ((1 : ℂ), p z)) q.1 q.2) :
    o.localIndex o D (0, 0) = k * (k - 1) := by
  -- Compute with a cutoff supported in a closed ball `K` on which `p` is injective.
  obtain ⟨U, hU, hpU⟩ := (hp.analyticAt 0).hasStrictDerivAt.hasStrictFDerivAt_equiv hp'
    |>.exists_mem_nhds_injOn
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let β : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hpK := hpU.mono hrU
  have hinj : (closedBall (0 : ℂ) r).InjOn fun z ↦ z ^ k • ((1 : ℂ), p z) := fun z hz w hw h ↦ by
    have h' : criticalBranchSplitting β k 0 p z = criticalBranchSplitting β k 0 p w := by
      simpa only [criticalBranchSplitting_zero_right] using h
    rcases (criticalBranchSplitting_eq_criticalBranchSplitting_iff hpK hz hw).1 h' with h | ⟨h₁, h₂⟩
    · exact h
    · have hk₀ : k ≠ 0 := by omega
      simp only [criticalBranchSplitting_eq_zero_iff_tangencySplitting_eq_zero,
        tangencySplitting_zero_right, pow_eq_zero_iff hk₀] at h₁ h₂
      rw [h₁, h₂]
  obtain ⟨ε, ⟨hcount, hε⟩, hε₀⟩ :=
    ((o.eventually_finite_and_finsum_localIndex_criticalBranchSplitting β hn hk hp
      (isCompact_closedBall 0 r) (closedBall_mem_nhds 0 hr) hinj hD).and
        (nhdsWithin_le_nhds (eventually_rIn_add_mul_norm_pow_lt β k)) |>.and
          self_mem_nhdsWithin).exists
  have hc : Continuous (criticalBranchSplitting β k ε p) :=
    (contDiff_criticalBranchSplitting β k ε (n := 0)
      ((hp.contDiff (n := 0)).restrict_scalars ℝ)).continuous
  let F : C(ℂ × ℂ, ℂ × ℂ) :=
    ⟨fun q ↦ criticalBranchSplitting β k ε p q.1 - criticalBranchSplitting β k ε p q.2,
      (hc.comp continuous_fst).sub (hc.comp continuous_snd)⟩
  rw [← (hcount.2 F fun _ ↦ rfl).2]
  exact o.finsum_localIndex_criticalBranchSplitting_eq hn (fun _ ↦ rfl) hε₀ hε hp
    ((ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall) hpK

/-- **A critical branch perturbs to an immersed symplectic curve with transverse positive double
points.** Let `k ≥ 2`, let `p` be holomorphic, and let the critical branch
`u z = z ^ k • (1, p z)` be injective on a compact neighbourhood `K` of the origin. For every
neighbourhood `N` of the origin there are smooth maps `v`, arbitrarily `C¹`-close to `u` and equal
to it outside `N`, such that the standard symplectic form `ω ⊕ ω` is positive on the images of the
oriented frame `(1, I)` under the derivative of `v`, at every point. In particular `v` is an
immersion. It has finitely many double points in `K`, all transverse and with local intersection
number `1`, and the number of ordered pairs `(z, w)` of distinct points of `K` with `v z = v w` is
the local index at `(0, 0)` of the divided difference `D (z, w) = (u w - u z) / (w - z)` of the
critical branch, which is positive by
`TauCeti.HomologicalOrientation.localIndex_dslope_pow_smul_prodMk_pos`. -/
theorem exists_contDiff_ncard_doublePoints_eq_localIndex_dslope (hk : 2 ≤ k)
    (hp : Differentiable ℂ p) {K : Set ℂ} (hK : IsCompact K) (hK₀ : K ∈ 𝓝 0)
    (hinj : K.InjOn fun z ↦ z ^ k • ((1 : ℂ), p z)) {N : Set ℂ} (hN : N ∈ 𝓝 0) {δ : ℝ}
    (hδ : 0 < δ) (hD : ∀ q, D q = dslope (fun z ↦ z ^ k • ((1 : ℂ), p z)) q.1 q.2) :
    ∃ v : ℂ → ℂ × ℂ, ContDiff ℝ ∞ v ∧ (∀ z ∉ N, v z = z ^ k • ((1 : ℂ), p z)) ∧
      (∀ z, ‖v z - z ^ k • ((1 : ℂ), p z)‖ < δ ∧
        ‖fderiv ℝ v z - fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z‖ < δ) ∧
      (∀ z, 0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I)) ∧
      {q ∈ K.offDiag | v q.1 = v q.2}.Finite ∧
      (∀ q ∈ K.offDiag, v q.1 = v q.2 →
        Function.Bijective ((fderiv ℝ v q.1).coprod (fderiv ℝ v q.2))) ∧
      (∀ G : C(ℂ × ℂ, ℂ × ℂ), (∀ q ∈ K ×ˢ K, G q = v q.1 - v q.2) →
        ∀ q ∈ K.offDiag, v q.1 = v q.2 → o.localIndex o G q = 1) ∧
      ({q ∈ K.offDiag | v q.1 = v q.2}.ncard : ℤ) = o.localIndex o D (0, 0) := by
  have hk₀ : k ≠ 0 := by omega
  have hpC (n : ℕ∞) : ContDiff ℝ n p := (hp.contDiff (n := n)).restrict_scalars ℝ
  obtain ⟨R, hR, hRN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  let β : ContDiffBump (0 : ℂ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨r₀, hr₀, hr₀K⟩ := Metric.mem_nhds_iff.1 hK₀
  have hr : 0 < min r₀ β.rIn := lt_min hr₀ β.rIn_pos
  -- First split the critical point, by a small `ε`.
  obtain ⟨ε, ⟨⟨hcount, hball⟩, hclose⟩, hpos⟩ :=
    ((((o.eventually_finite_and_finsum_localIndex_criticalBranchSplitting β hn hk hp hK hK₀ hinj
      hD).and (nhdsWithin_le_nhds
        (eventually_forall_mem_ball_of_criticalBranchSplitting_eq β hk₀ hp hK hinj hr))).and
      (nhdsWithin_le_nhds (eventually_forall_norm_criticalBranchSplitting_sub_lt β k (hpC 1)
        (half_pos hδ)))).and
      (eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos β k hk₀
        hp (eventually_deriv_ne_zero_of_injOn hk hp hK₀ hinj))).exists
  set w := criticalBranchSplitting β k ε p
  have hw : ContDiff ℝ ∞ w := contDiff_criticalBranchSplitting β k ε (hpC ⊤)
  -- Then make its double points transverse, by a perturbation too small to destroy positivity.
  have hnhds {q : ℂ × ℂ} (hq : q ∈ K.offDiag) (h : w q.1 = w q.2) :
      ball 0 (min r₀ β.rIn) ∈ 𝓝 q.1 :=
    isOpen_ball.mem_nhds (hball _ hq.1 _ hq.2.1 hq.2.2 h).1
  obtain ⟨h, hh, -, hsupp, hsmall, hsymp, hfin, htrans, hidx⟩ :=
    o.exists_contDiff_prod_stdComplexSymplecticForm_pos_ncard_doublePoints_eq hn
      (hw.of_le (by simp)) hpos hK
      (fun q hq h ↦ mem_of_superset (hnhds hq h) ((ball_subset_ball (min_le_left _ _)).trans hr₀K))
      (fun q hq h ↦ mem_of_superset (hnhds hq h) fun z hz ↦
        (hasDerivAt_criticalBranchSplitting_of_norm_lt
          ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)) (hp z)).differentiableAt)
      hcount.1 (N := closedBall 0 R) (fun q hq h ↦ mem_of_superset (hnhds hq h)
        ((ball_subset_ball ((min_le_right _ _).trans β.rIn_lt_rOut.le)).trans
          ball_subset_closedBall)) (half_pos hδ)
  refine ⟨fun z ↦ w z + h z, hw.add hh, fun z hz ↦ ?_, fun z ↦ ⟨?_, ?_⟩, hsymp, hfin, htrans,
    fun G hG ↦ (hidx ⟨fun q ↦ w q.1 - w q.2, by fun_prop⟩ G (fun _ _ ↦ rfl) hG).1, ?_⟩
  · have hz' : z ∉ closedBall (0 : ℂ) R := fun hz' ↦ hz (hRN hz')
    beta_reduce
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz' (hsupp h'), add_zero]
    exact criticalBranchSplitting_eq_of_rOut_le (not_le.1 fun h' ↦ hz' (by simpa using h')).le
  · rw [add_sub_right_comm]
    linarith [norm_add_le (w z - z ^ k • ((1 : ℂ), p z)) (h z), (hclose z).1, (hsmall z).1]
  · rw [fderiv_fun_add (hw.differentiable (by simp) z) (hh.differentiable (by simp) z),
      add_sub_right_comm]
    linarith [norm_add_le (fderiv ℝ w z - fderiv ℝ (fun z ↦ z ^ k • ((1 : ℂ), p z)) z)
      (fderiv ℝ h z), (hclose z).2, (hsmall z).2]
  · let F : C(ℂ × ℂ, ℂ × ℂ) := ⟨fun q ↦ w q.1 - w q.2, by fun_prop⟩
    let G : C(ℂ × ℂ, ℂ × ℂ) := ⟨fun q ↦ w q.1 + h q.1 - (w q.2 + h q.2), by fun_prop⟩
    exact (hidx F G (fun _ _ ↦ rfl) fun _ _ ↦ rfl).2.trans (hcount.2 F fun _ ↦ rfl).2

end HomologicalOrientation

end TauCeti
