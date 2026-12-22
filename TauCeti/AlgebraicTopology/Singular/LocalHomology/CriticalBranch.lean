/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.GraphIntersection.TangencySplitting
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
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

Suppose that `p` is holomorphic on `ℂ`, injective with nonvanishing derivative on the ball of
radius `β.rIn`. This holds, for a small enough bump function, as soon as `p' 0 ≠ 0`, as for the
cusp `z ↦ (z ^ 2, z ^ 3)`, where `p z = z`. Then for every small enough `ε ≠ 0`:

* **The perturbed branch is a symplectic immersion.** The standard symplectic form `ω ⊕ ω` of
  `ℂ²` is positive on the image of the oriented frame `(1, I)` under its derivative at every point
  (`TauCeti.eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos`),
  so its derivative is injective everywhere
  (`TauCeti.eventually_forall_injective_fderiv_criticalBranchSplitting`). On the ball of radius
  `β.rIn` the branch is holomorphic, and its derivative `g' • (1, p) + g • (0, p')` does not vanish:
  where `g' = 0`, the simple roots of `g` force `g ≠ 0`. Outside the ball of radius `β.rOut` the
  branch is the holomorphic critical branch, whose derivative vanishes only at the origin. On the
  compact annulus in between, positivity persists from `ε = 0` by continuity.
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

So the perturbation trades the critical point for an ordinary `k`-fold point at the origin: its
`k` sheets meet pairwise transversally, and each of the `k (k - 1) / 2` pairs of sheets contributes
`1`. For `k = 2` it is the single double point of a perturbed cusp. This computes the contribution
of the model branch `z ^ k • (1, p z)` with `p' 0 ≠ 0`, the local input for the algebraic count `δ`
of double points in the adjunction inequality for pseudoholomorphic curves in a four-manifold.
The local intersection numbers are computed as in
`TauCeti.AlgebraicTopology.Singular.LocalHomology.Holomorphic`, as the local index of
`(z, w) ↦ u_ε z - u_ε w` for a homological orientation of `ℂ²`.

## Main declarations

* `TauCeti.criticalBranchSplitting`: the perturbed branch `z ↦ g z • (1, p z)`.
* `TauCeti.criticalBranchSplitting_zero_right`, `TauCeti.criticalBranchSplitting_eq_of_rOut_le`,
  `TauCeti.criticalBranchSplitting_eq_prod_of_norm_le`: it is the critical branch for `ε = 0` and
  outside the ball of radius `β.rOut`, and `∏_{j < k} (z + j ε) • (1, p z)` on the closed ball of
  radius `β.rIn`.
* `TauCeti.contDiff_criticalBranchSplitting`: it is smooth when `p` is.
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

In the namespace `TauCeti.HomologicalOrientation`:

* `localIndex_eq_one_of_apply_eq_sub_criticalBranchSplitting`: two sheets through the origin meet
  with local intersection number `1`.
* `sum_sum_localIndex_criticalBranchSplitting`,
  `sum_sum_localIndex_criticalBranchSplitting_pos`: summed over the pairs of sheets through the
  origin, the local intersection numbers add up to `k.choose 2`, which is positive for `k ≥ 2`.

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
derivative `g' • (1, p) + g • (0, p')` does not vanish where `p' ≠ 0`: where `g' = 0`, `g ≠ 0`
since the roots of `g` are simple. -/
private theorem prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos_of_norm_lt
    (hε₀ : ε ≠ 0) (hε : (β.rIn + k * ‖ε‖) ^ k < 2 * β.rIn ^ k) {z : ℂ} (hz : ‖z‖ < β.rIn)
    (hp : DifferentiableAt ℂ p z) (hp' : deriv p z ≠ 0) :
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
  · exact hp' hp0

variable (β k) in
/-- On the closed annulus `β.rIn ≤ ‖z‖ ≤ β.rOut`, where the cutoff varies, positivity persists for
small `ε` from `ε = 0`, where the branch is holomorphic with nonzero derivative, by continuity in
`(ε, z)` and compactness. -/
private theorem eventually_forall_annulus_prod_stdComplexSymplecticForm_fderiv_pos (hk : k ≠ 0)
    (hp : Differentiable ℂ p) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ closedBall (0 : ℂ) β.rOut ∩ {z | β.rIn ≤ ‖z‖},
      0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ (criticalBranchSplitting β k ε p) z 1)
        (fderiv ℝ (criticalBranchSplitting β k ε p) z Complex.I) := by
  have hpC : ContDiff ℝ 1 p := (hp.contDiff (n := 1)).restrict_scalars ℝ
  have hs : IsOpen {L : ℂ →L[ℝ] ℂ × ℂ |
      0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm (L 1) (L Complex.I)} :=
    isOpen_lt continuous_const (by
      simp only [SymplecticForm.prod_apply, stdComplexSymplecticForm_eq_im_conj_mul]
      fun_prop)
  -- For `ε = 0` the branch is holomorphic, with nonzero derivative away from the origin.
  refine ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).eventually_forall_fderiv_mem
    (f := fun ε ↦ criticalBranchSplitting β k ε p)
    ((contDiff_uncurry_tangencySplitting β k).smul (contDiff_const.prodMk (hpC.comp contDiff_snd)))
    hs fun z hz ↦ ?_
  rw [Set.mem_ofPred_eq, criticalBranchSplitting_zero_right]
  exact prod_stdComplexSymplecticForm_fderiv_pow_smul_prodMk_pos hk
    (ne_zero_of_norm_ne_zero (β.rIn_pos.trans_le hz.2).ne') (hp z)

variable (β k) in
/-- **The perturbed branch is a symplectic curve.** Let `k ≠ 0`, and let `p` be holomorphic with
nonvanishing derivative on the open ball of radius `β.rIn`. For every small enough `ε ≠ 0`, the
standard symplectic form `ω ⊕ ω` of `ℂ²` is positive on the images of the oriented frame `(1, I)`
under the derivative of the perturbed branch, at every point. -/
theorem eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos
    (hk : k ≠ 0) (hp : Differentiable ℂ p) (hp' : ∀ z ∈ ball (0 : ℂ) β.rIn, deriv p z ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z : ℂ, 0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ (criticalBranchSplitting β k ε p) z 1)
      (fderiv ℝ (criticalBranchSplitting β k ε p) z Complex.I) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_rIn_add_mul_norm_pow_lt β k),
    nhdsWithin_le_nhds (eventually_forall_annulus_prod_stdComplexSymplecticForm_fderiv_pos β k hk
      hp)] with ε (hε₀ : ε ≠ 0) hε hεK z
  rcases lt_or_ge ‖z‖ β.rIn with hz | hz
  · exact prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos_of_norm_lt hε₀ hε hz
      (hp z) (hp' z (mem_ball_zero_iff.2 hz))
  rcases le_or_gt ‖z‖ β.rOut with hz' | hz'
  · exact hεK z ⟨mem_closedBall_zero_iff.2 hz', hz⟩
  · rw [(criticalBranchSplitting_eventuallyEq_pow hz').fderiv_eq]
    exact prod_stdComplexSymplecticForm_fderiv_pow_smul_prodMk_pos hk
      (ne_zero_of_norm_ne_zero (β.rOut_pos.trans hz').ne') (hp z)

variable (β k) in
/-- **The perturbed branch is an immersion.** Let `k ≠ 0`, and let `p` be holomorphic with
nonvanishing derivative on the open ball of radius `β.rIn`. For every small enough `ε ≠ 0`, the
real derivative of the perturbed branch is injective at every point. -/
theorem eventually_forall_injective_fderiv_criticalBranchSplitting
    (hk : k ≠ 0) (hp : Differentiable ℂ p) (hp' : ∀ z ∈ ball (0 : ℂ) β.rIn, deriv p z ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z : ℂ,
      Function.Injective (fderiv ℝ (criticalBranchSplitting β k ε p) z) := by
  filter_upwards [eventually_forall_prod_stdComplexSymplecticForm_fderiv_criticalBranchSplitting_pos
    β k hk hp hp'] with ε hε z
  exact (stdComplexSymplecticForm.prod stdComplexSymplecticForm).isAlt
    |>.injective_of_apply_one_I_ne_zero
      (L := (fderiv ℝ (criticalBranchSplitting β k ε p) z : ℂ →ₗ[ℝ] ℂ × ℂ)) (hε z).ne'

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

end HomologicalOrientation

end TauCeti
