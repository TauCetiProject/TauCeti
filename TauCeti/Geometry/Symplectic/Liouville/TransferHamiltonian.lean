/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Step
public import TauCeti.Geometry.Symplectic.Liouville.Flow.Radial
public import TauCeti.Geometry.Symplectic.Liouville.SlopeHamiltonian
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Manifold.Flow.ClosedOrbit

/-!
# The transfer Hamiltonian of a Liouville subdomain

Let `M` be a completion of the Liouville domain `W`, for the symplectic form `ω` with primitive `α`
and Liouville field `Z`, and let `V ⊆ W` be a Liouville domain for the same `ω` and `α`. The Viterbo
transfer map from the symplectic homology of `W` to that of `V` is defined through Hamiltonians on
`M` which are linear at infinity, as symplectic homology of `W` requires, and which near `V` look
like a Hamiltonian of large slope on the completion of `V`. The orbits in `V` and those outside `V`
must be separated by their actions: the Floer differential decreases the action, so the orbits
outside `V`, of low action, span a subcomplex, and the transfer map is the projection to the
quotient, spanned by the orbits in `V`. This file constructs such Hamiltonians and proves the
separation.

Let `ρ` be the radial function of the flow-out of `∂V` (`TauCeti.liouvilleFlowOutRadius`), and `r`
the radial coordinate of the cylindrical end of `M` (`TauCeti.liouvilleRadialCoordinate`). For
`0 < a ≤ 1/2`, `1 < R₀ < R` and slopes `s`, `μ`, the **transfer Hamiltonian**
(`TauCeti.liouvilleTransferHamiltonian`) is the sum of two terms.

* The first is the step Hamiltonian (`TauCeti.stepHamiltonian`) of the profile `φ(ρ)`
  (`TauCeti.liouvilleTransferProfile`), where `φ` vanishes on `(-∞, a]`, bends upwards on
  `[a, 2 a]` to the slope `s`, is affine of slope `s` on `[2 a, 1]`, and levels off on `[1, R₀]`
  to a constant. So on `V` it is a convex slope profile of slope `s`, and it is concave outside `V`.
* The second is the slope Hamiltonian (`TauCeti.liouvilleSlopeHamiltonian`) of slope `μ` of `W`,
  which vanishes on `{r ≤ R₀}`. The first term is constant on `{r > R₀}`, since `r ≤ ρ` outside `V`.

**The actions.** An orbit on a level `c` of a radial Hamiltonian with profile `φ` has action
`c φ'(c) - φ(c)`.

* In `V` the profile is convex with `φ(0) = 0`, so every orbit has action at least `0`.
* On the upper bend `φ` is concave, so `c φ'(c) - φ(c) ≤ φ'(c) - φ(1) ≤ φ'(c) - s (1 - 2 a)`. The
  slope `T = φ'(c) ∈ [0, s]` is `0` or a Reeb period of `∂V`. If no Reeb period lies in
  `(s - δ, s]`, then `T ≤ s - δ` and the action is at most `2 a s - δ`.
* On the cylindrical end the action is at most `μ R - s (1 - 2 a)`, which satisfies the same bound
  as soon as `μ R ≤ s - δ`.

The periods of the Reeb flow of the compact manifold `∂V` form a closed set
(`TauCeti.isClosed_setOf_exists_isMIntegralCurve_periodic`), so if `s` is not a Reeb period such a
`δ > 0` exists, and `2 a s - δ < 0` once `a` is small. This is why the profile has to start rising
deep inside `V`: the starting level `a` has to be small compared to `δ / s`. The outcome is
`exists_pos_forall_liouvilleTransferHamiltonian`: for `μ R < s` and `s` not a Reeb period of `∂V`,
the `1`-periodic orbits in `V` have action at least `0` and all others have action at most `-ε`, for
some `ε > 0`. For each slope `μ` this applies to all large enough `s` that are not Reeb periods.

An exact codimension-zero embedding of Liouville domains whose pullback of primitives is not strict
becomes the inclusion of a subdomain `V` with the same primitive after a change of the primitive of
`W` (`TauCeti.IsExactLiouvilleEmbedding.exists_isLiouvilleDomain_image`).

## Main definitions

* `TauCeti.liouvilleTransferProfile a R₀ s`: the profile `φ`.
* `TauCeti.liouvilleTransferHamiltonian Z V W a R₀ R s μ`: the transfer Hamiltonian.

## Main results

* `TauCeti.liouvilleTransferProfile_le_mul_deriv`,
  `TauCeti.mul_deriv_sub_liouvilleTransferProfile_le`: the bounds on `c φ'(c) - φ(c)` for `c ≤ 1`
  and for `c ≥ 1`.

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `liouvilleTransferHamiltonian_of_mem`, `liouvilleTransferHamiltonian_of_lt`: the transfer
  Hamiltonian on `V` and on the cylindrical end.
* `contMDiff_liouvilleTransferHamiltonian`: the transfer Hamiltonian is smooth.
* `isLinearAtInfinity_liouvilleTransferHamiltonian`: it is linear at infinity with slope `μ`.
* `nonneg_neg_pathIntegral_sub_integral_liouvilleTransferHamiltonian`,
  `neg_pathIntegral_sub_integral_liouvilleTransferHamiltonian_le`: the bounds on the actions of the
  orbits in `V` and of those outside `V`.
* `exists_pos_forall_liouvilleTransferHamiltonian`: the separation of the `1`-periodic orbits by
  their actions.

## References

* C. Viterbo, *Functors and computations in Floer homology with applications. I*, Geom. Funct.
  Anal. 9 (1999), 985–1033, Section 1.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 7(7a).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.46.
-/

public section

open Filter Function Module Set
open scoped Manifold Topology

namespace TauCeti

/-! ### The profile -/

section Profile

variable {a R₀ s t : ℝ}

/-- The **transfer profile** of slope `s`, for `0 < a ≤ 1/2` and `R₀ > 1`: the difference of the
slope profiles (`TauCeti.liouvilleSlopeProfile`) of slope `s` with bends `[a, 2 a]` and `[1, R₀]`.
It vanishes on `(-∞, a]`, is affine of slope `s` on `[2 a, 1]` and is constant on `[R₀, ∞)`. -/
noncomputable def liouvilleTransferProfile (a R₀ s t : ℝ) : ℝ :=
  liouvilleSlopeProfile a (2 * a) s t - liouvilleSlopeProfile 1 R₀ s t

/-- The transfer profile is a difference of two slope profiles. -/
theorem liouvilleTransferProfile_def (t : ℝ) :
    liouvilleTransferProfile a R₀ s t =
      liouvilleSlopeProfile a (2 * a) s t - liouvilleSlopeProfile 1 R₀ s t :=
  (rfl)

theorem contDiff_liouvilleTransferProfile {n : ℕ∞} :
    ContDiff ℝ n (liouvilleTransferProfile a R₀ s) :=
  contDiff_liouvilleSlopeProfile.sub contDiff_liouvilleSlopeProfile

theorem differentiable_liouvilleTransferProfile :
    Differentiable ℝ (liouvilleTransferProfile a R₀ s) :=
  differentiable_liouvilleSlopeProfile.sub differentiable_liouvilleSlopeProfile

theorem deriv_liouvilleTransferProfile (t : ℝ) :
    deriv (liouvilleTransferProfile a R₀ s) t =
      s * Real.smoothTransition ((t - a) / (2 * a - a)) -
        s * Real.smoothTransition ((t - 1) / (R₀ - 1)) :=
  ((hasDerivAt_liouvilleSlopeProfile t).sub (hasDerivAt_liouvilleSlopeProfile t)).deriv

/-- On `(-∞, 1]` the transfer profile is the slope profile with bend `[a, 2 a]`. -/
theorem liouvilleTransferProfile_of_le_one (hR₀ : 1 ≤ R₀) (ht : t ≤ 1) :
    liouvilleTransferProfile a R₀ s t = liouvilleSlopeProfile a (2 * a) s t := by
  rw [liouvilleTransferProfile_def, liouvilleSlopeProfile_of_le hR₀ ht, sub_zero]

/-- The transfer profile is affine of slope `s` on `[2 a, 1]`. -/
theorem liouvilleTransferProfile_of_mem_Icc (ha : 0 < a) (hR₀ : 1 ≤ R₀) (ht : t ∈ Icc (2 * a) 1) :
    liouvilleTransferProfile a R₀ s t = s * (t - 2 * a + a * smoothTransitionIntegral 1) := by
  rw [liouvilleTransferProfile_of_le_one hR₀ ht.2, liouvilleSlopeProfile_of_ge (by linarith) ht.1]
  ring

/-- The transfer profile vanishes on `(-∞, a]`. -/
theorem liouvilleTransferProfile_of_le (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hR₀ : 1 ≤ R₀) (ht : t ≤ a) :
    liouvilleTransferProfile a R₀ s t = 0 := by
  rw [liouvilleTransferProfile_of_le_one hR₀ (ht.trans ha₁),
    liouvilleSlopeProfile_of_le (by linarith) ht]

/-- The transfer profile is constant on `(-∞, a]`, in the form the step Hamiltonian uses. -/
private theorem liouvilleTransferProfile_eq_of_le (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀)
    (ht : t ≤ a) : liouvilleTransferProfile a R₀ s t = liouvilleTransferProfile a R₀ s a := by
  rw [liouvilleTransferProfile_of_le ha.le (by linarith) hR₀.le ht,
    liouvilleTransferProfile_of_le ha.le (by linarith) hR₀.le le_rfl]

/-- The transfer profile is constant on `[R₀, ∞)`. -/
theorem liouvilleTransferProfile_of_ge (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀)
    (ht : R₀ ≤ t) : liouvilleTransferProfile a R₀ s t = liouvilleTransferProfile a R₀ s R₀ := by
  rw [liouvilleTransferProfile_def, liouvilleTransferProfile_def,
    liouvilleSlopeProfile_of_ge (by linarith) (by linarith : 2 * a ≤ t),
    liouvilleSlopeProfile_of_ge (by linarith) (by linarith : 2 * a ≤ R₀),
    liouvilleSlopeProfile_of_ge hR₀ ht, liouvilleSlopeProfile_of_ge hR₀ le_rfl]
  ring

/-- For `s ≥ 0` the transfer profile is concave on `[2 a, ∞)`. -/
theorem concaveOn_liouvilleTransferProfile (ha : 0 < a) (hR₀ : 1 ≤ R₀) (hs : 0 ≤ s) :
    ConcaveOn ℝ (Ici (2 * a)) (liouvilleTransferProfile a R₀ s) := by
  have haff : ConcaveOn ℝ (Ici (2 * a))
      fun t ↦ s * (t - 2 * a + (2 * a - a) * smoothTransitionIntegral 1) :=
    ⟨convex_Ici _, fun x _ y _ u v _ _ huv ↦ le_of_eq (by
      simp only [smul_eq_mul]
      linear_combination (s * (-2 * a + (2 * a - a) * smoothTransitionIntegral 1)) * huv)⟩
  refine (haff.sub ((convexOn_liouvilleSlopeProfile hR₀ hs).subset (subset_univ _)
    (convex_Ici _))).congr fun t ht ↦ ?_
  rw [Pi.sub_apply, liouvilleTransferProfile_def, liouvilleSlopeProfile_of_ge (by linarith) ht]

/-- **The transfer profile satisfies `φ(t) ≤ t φ'(t)` on `(0, 1]`**, for `s ≥ 0`: it is convex there
and vanishes at `0`. So the orbits on these levels have nonnegative action `t φ'(t) - φ(t)`. -/
theorem liouvilleTransferProfile_le_mul_deriv (ha : 0 ≤ a) (hR₀ : 1 ≤ R₀) (hs : 0 ≤ s)
    (ht₀ : 0 < t) (ht : t ≤ 1) :
    liouvilleTransferProfile a R₀ s t ≤ t * deriv (liouvilleTransferProfile a R₀ s) t := by
  have h := ((convexOn_liouvilleSlopeProfile (a := s) (by linarith : a ≤ 2 * a) hs).slope_le_deriv
    (mem_univ 0) (mem_univ t) ht₀ differentiable_liouvilleSlopeProfile.differentiableAt)
  rw [slope_def_field, sub_zero, liouvilleSlopeProfile_of_le (by linarith) ha, sub_zero,
    div_le_iff₀ ht₀, deriv_liouvilleSlopeProfile] at h
  rw [liouvilleTransferProfile_of_le_one hR₀ ht, deriv_liouvilleTransferProfile,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht)
      (sub_nonneg.2 hR₀)), mul_zero, sub_zero]
  linarith

/-- **The derivative of the transfer profile on `[1, ∞)`** lies in `[0, s]`. -/
theorem deriv_liouvilleTransferProfile_mem_Icc (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hs : 0 ≤ s)
    (ht : 1 ≤ t) : deriv (liouvilleTransferProfile a R₀ s) t ∈ Icc 0 s := by
  have hψ₀ := Real.smoothTransition.nonneg ((t - 1) / (R₀ - 1))
  have hψ₁ := Real.smoothTransition.le_one ((t - 1) / (R₀ - 1))
  rw [deriv_liouvilleTransferProfile, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))]
  constructor <;> nlinarith

/-- **The transfer profile satisfies `t φ'(t) - φ(t) ≤ φ'(t) - s (1 - 2 a)` on `[1, ∞)`**, for
`s ≥ 0`: it is concave there, and `φ(1) ≥ s (1 - 2 a)`. The left side is the action of the orbits on
the level `t`. -/
theorem mul_deriv_sub_liouvilleTransferProfile_le (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 ≤ R₀)
    (hs : 0 ≤ s) (ht : 1 ≤ t) :
    t * deriv (liouvilleTransferProfile a R₀ s) t - liouvilleTransferProfile a R₀ s t ≤
      deriv (liouvilleTransferProfile a R₀ s) t - s * (1 - 2 * a) := by
  -- The value at `1` is at least `s (1 - 2 a)`.
  have h₁ : s * (1 - 2 * a) ≤ liouvilleTransferProfile a R₀ s 1 := by
    rw [liouvilleTransferProfile_of_le_one hR₀ le_rfl,
      liouvilleSlopeProfile_of_ge (by linarith) ha₁]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by linarith) (smoothTransitionIntegral_nonneg _))) hs
  rcases ht.eq_or_lt with rfl | ht
  · linarith
  -- The tangent line at `t` lies above the profile at `1`.
  have h := (concaveOn_liouvilleTransferProfile ha hR₀ hs).deriv_le_slope ha₁ (ha₁.trans ht.le) ht
    differentiable_liouvilleTransferProfile.differentiableAt
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 ht)] at h
  linarith

/-- The transfer profile at `R₀` is at least `s (1 - 2 a)`. -/
theorem mul_le_liouvilleTransferProfile (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀)
    (hs : 0 ≤ s) : s * (1 - 2 * a) ≤ liouvilleTransferProfile a R₀ s R₀ := by
  have h := mul_deriv_sub_liouvilleTransferProfile_le ha ha₁ hR₀.le hs hR₀.le
  have hd := (deriv_liouvilleTransferProfile_mem_Icc (R₀ := R₀) ha ha₁ hs hR₀.le).1
  nlinarith

end Profile

/-! ### The transfer Hamiltonian -/

section Hamiltonian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **transfer Hamiltonian** of a Liouville subdomain `V` of `W`, on a completion of `W` with
Liouville field `Z`: the sum of the step Hamiltonian of the transfer profile
`TauCeti.liouvilleTransferProfile a R₀ s` along the radial function of the flow-out of `∂V`, and of
the slope Hamiltonian of slope `μ` of `W` with bend `[R₀, R]`. For `0 < a ≤ 1/2`, `1 < R₀ < R` and
`s, μ ≥ 0` it vanishes deep inside `V`, rises with slope `s` towards `∂V`, levels off outside `V`
before the level `R₀` of the cylindrical end of `W`, and then rises again to the slope `μ`. -/
noncomputable def liouvilleTransferHamiltonian (Z : (x : M) → TangentSpace I x) (V W : Set M)
    (a R₀ R s μ : ℝ) : M → ℝ :=
  stepHamiltonian (liouvilleTransferProfile a R₀ s) a R₀ V (liouvilleFlowOut Z V)
      (liouvilleFlowOutRadius Z V) +
    liouvilleSlopeHamiltonian Z W R₀ R μ

variable {Z : (x : M) → TangentSpace I x} {V W : Set M} {a R₀ R s μ : ℝ} {x : M}

/-- The transfer Hamiltonian is the sum of a step Hamiltonian and a slope Hamiltonian. -/
theorem liouvilleTransferHamiltonian_def :
    liouvilleTransferHamiltonian Z V W a R₀ R s μ =
      stepHamiltonian (liouvilleTransferProfile a R₀ s) a R₀ V (liouvilleFlowOut Z V)
          (liouvilleFlowOutRadius Z V) +
        liouvilleSlopeHamiltonian Z W R₀ R μ :=
  (rfl)

/-- On `{r ≤ R₀}` the transfer Hamiltonian is the step Hamiltonian. -/
theorem liouvilleTransferHamiltonian_of_le (hR : R₀ ≤ R)
    (hx : liouvilleRadialCoordinate Z W x ≤ R₀) :
    liouvilleTransferHamiltonian Z V W a R₀ R s μ x =
      stepHamiltonian (liouvilleTransferProfile a R₀ s) a R₀ V (liouvilleFlowOut Z V)
        (liouvilleFlowOutRadius Z V) x := by
  rw [liouvilleTransferHamiltonian_def, Pi.add_apply, liouvilleSlopeHamiltonian_eq_zero hR hx,
    add_zero]

namespace IsLiouvilleCompletion

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  (hW : IsLiouvilleCompletion ω α W) (hV : IsLiouvilleDomain ω α V) (hVW : V ⊆ W)
  (hZ : RoughForm.interior Z ω.val = α.val)
include hW hV hVW hZ

/-- **The transfer Hamiltonian on the subdomain** is the slope Hamiltonian of slope `s` of `V`: on
the flow-out of `∂V` it is the slope profile with bend `[a, 2 a]` of the radial function `ρ`. -/
theorem liouvilleTransferHamiltonian_of_mem (hR₀ : 1 ≤ R₀) (hR : R₀ ≤ R) (hxV : x ∈ V)
    (hx : x ∈ liouvilleFlowOut Z V) :
    liouvilleTransferHamiltonian Z V W a R₀ R s μ x =
      liouvilleSlopeProfile a (2 * a) s (liouvilleFlowOutRadius Z V x) := by
  rw [liouvilleTransferHamiltonian_of_le hR
      (((hW.liouvilleRadialCoordinate_eq_one_iff hZ).2 (hVW hxV)).trans_le hR₀),
    stepHamiltonian_of_mem hx, liouvilleTransferProfile_of_le_one hR₀
      ((hV.mem_iff_liouvilleFlowOutRadius_le_one hZ (hW.isCompleteVectorField hZ) hx).1 hxV)]

omit hV in
/-- The transfer Hamiltonian vanishes on the part of the subdomain off the flow-out of its
boundary. -/
theorem liouvilleTransferHamiltonian_of_mem_of_notMem (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hR₀ : 1 ≤ R₀)
    (hR : R₀ ≤ R) (hxV : x ∈ V) (hx : x ∉ liouvilleFlowOut Z V) :
    liouvilleTransferHamiltonian Z V W a R₀ R s μ x = 0 := by
  rw [liouvilleTransferHamiltonian_of_le hR
      (((hW.liouvilleRadialCoordinate_eq_one_iff hZ).2 (hVW hxV)).trans_le hR₀),
    stepHamiltonian_of_notMem_of_mem hx hxV, liouvilleTransferProfile_of_le ha ha₁ hR₀ le_rfl]

/-- **The radial coordinate of the completion is at most the radial function of the subdomain**,
outside the subdomain. -/
theorem liouvilleRadialCoordinate_le_liouvilleFlowOutRadius (hx : x ∈ liouvilleFlowOut Z V)
    (hxV : x ∉ V) : liouvilleRadialCoordinate Z W x ≤ liouvilleFlowOutRadius Z V x := by
  have hc := hW.isCompleteVectorField hZ
  obtain ⟨t, y, hy, rfl⟩ := (hV.mem_liouvilleFlowOut_iff hZ hc).1 hx
  have ht : 0 < t := not_le.1 fun ht ↦ hxV ((hV.flowOf_mem_iff_of_mem_frontier hZ hc hy).2 ht)
  rw [hV.liouvilleFlowOutRadius_flowOf hZ hc hy, hW.liouvilleRadialCoordinate_le_exp_iff hZ ht.le,
    hW.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero Z]
  exact hVW (hV.isClosed.frontier_subset hy)

/-- **The transfer Hamiltonian on the cylindrical end**: on `{r > R₀}` it is the slope profile of
slope `μ` of `r` plus the constant `φ(R₀)`, the final value of the transfer profile `φ`. -/
theorem liouvilleTransferHamiltonian_of_lt (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀)
    (hx : R₀ < liouvilleRadialCoordinate Z W x) :
    liouvilleTransferHamiltonian Z V W a R₀ R s μ x =
      liouvilleTransferProfile a R₀ s R₀ +
        liouvilleSlopeProfile R₀ R μ (liouvilleRadialCoordinate Z W x) := by
  have hxV : x ∉ V := fun h ↦
    hW.notMem_of_lt_liouvilleRadialCoordinate hZ hR₀.le hx (hVW h)
  rw [liouvilleTransferHamiltonian_def, Pi.add_apply, liouvilleSlopeHamiltonian_eq_comp,
    comp_apply]
  congr 1
  by_cases hxU : x ∈ liouvilleFlowOut Z V
  · rw [stepHamiltonian_of_mem hxU, liouvilleTransferProfile_of_ge ha ha₁ hR₀
      (hx.le.trans (hW.liouvilleRadialCoordinate_le_liouvilleFlowOutRadius hV hVW hZ hxU hxV))]
  · rw [stepHamiltonian_of_notMem_of_notMem hxU hxV]

/-- **The transfer Hamiltonian is linear at infinity with slope `μ`.** -/
theorem isLinearAtInfinity_liouvilleTransferHamiltonian (ha : 0 < a) (ha₁ : 2 * a ≤ 1)
    (hR₀ : 1 < R₀) (hR : R₀ < R) :
    IsLinearAtInfinity Z W (liouvilleTransferHamiltonian Z V W a R₀ R s μ) μ := by
  refine (hW.isLinearAtInfinity_iff hZ).2 ⟨R, liouvilleTransferProfile a R₀ s R₀ +
    μ * ((R - R₀) * smoothTransitionIntegral 1 - R), fun x hx ↦ ?_⟩
  rw [hW.liouvilleTransferHamiltonian_of_lt hV hVW hZ ha ha₁ hR₀ (hR.trans_le hx),
    liouvilleSlopeProfile_of_ge hR hx]
  ring

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S] {ι : S → M}
  (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιs : ∀ s, Injective (mfderiv J I ι s))
  (hιV : range ι = frontier V) (hdim : finrank ℝ E' + 1 = finrank ℝ E)

omit hVW in
include hι hιs hιV hdim in
/-- The step part of the transfer Hamiltonian is smooth. -/
private theorem contMDiff_step (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (stepHamiltonian (liouvilleTransferProfile a R₀ s) a R₀ V
      (liouvilleFlowOut Z V) (liouvilleFlowOutRadius Z V)) := by
  have hc := hW.isCompleteVectorField hZ
  exact contMDiff_stepHamiltonian (hV.isOpen_liouvilleFlowOut hZ hc hι hιs hιV hdim)
    (fun _ hx ↦ (hV.contMDiffAt_liouvilleFlowOutRadius hZ hc hι hιs hιV hdim hx).contMDiffWithinAt)
    contDiff_liouvilleTransferProfile
    (fun _ ↦ liouvilleTransferProfile_eq_of_le ha ha₁ hR₀)
    (fun r ↦ liouvilleTransferProfile_of_ge ha ha₁ hR₀) (by linarith) hR₀.le hV.isClosed
    frontier_subset_liouvilleFlowOut (fun _ ↦ hV.mem_iff_liouvilleFlowOutRadius_le_one hZ hc)
    (hV.isCompact_liouvilleFlowOutRadius_band hZ hc ha R₀).isClosed

omit hVW in
include hι hιs hιV hdim in
/-- **The transfer Hamiltonian is smooth.** -/
theorem contMDiff_liouvilleTransferHamiltonian (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀)
    (hR : R₀ ≤ R) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (liouvilleTransferHamiltonian Z V W a R₀ R s μ) :=
  (hW.contMDiff_step hV hZ hι hιs hιV hdim ha ha₁ hR₀).add
    (hW.contMDiff_liouvilleSlopeHamiltonian hZ hR₀ hR)

/-! ### The periodic orbits and their actions -/

variable {γ : ℝ → M} {t₀ : ℝ}

/-- An orbit of the transfer Hamiltonian meeting `{r > R₀}` stays on its level of `r`, and its
action is given by the action of the slope profile. -/
private theorem liouvilleRadialCoordinate_eq_and_action_eq_of_lt (ha : 0 < a) (ha₁ : 2 * a ≤ 1)
    (hR₀ : 1 < R₀)
    (hγ : IsMIntegralCurve γ
      (ω.hamiltonianVectorField (liouvilleTransferHamiltonian Z V W a R₀ R s μ)))
    (ht₀ : R₀ < liouvilleRadialCoordinate Z W (γ t₀)) :
    (∀ t, liouvilleRadialCoordinate Z W (γ t) = liouvilleRadialCoordinate Z W (γ t₀)) ∧
      -pathIntegral α.val γ 0 1 -
          ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t) =
        liouvilleRadialCoordinate Z W (γ t₀) *
            deriv (liouvilleSlopeProfile R₀ R μ) (liouvilleRadialCoordinate Z W (γ t₀)) -
          liouvilleSlopeProfile R₀ R μ (liouvilleRadialCoordinate Z W (γ t₀)) -
          liouvilleTransferProfile a R₀ s R₀ := by
  have hF (y : M) (hy : R₀ < liouvilleRadialCoordinate Z W y) :=
    hW.liouvilleTransferHamiltonian_of_lt (R := R) (s := s) (μ := μ) hV hVW hZ ha ha₁ hR₀ hy
  have hφ : Differentiable ℝ fun c ↦
      liouvilleTransferProfile a R₀ s R₀ + liouvilleSlopeProfile R₀ R μ c :=
    differentiable_liouvilleSlopeProfile.const_add _
  refine ⟨hW.liouvilleRadialCoordinate_eq_of_isMIntegralCurve hZ hR₀.le hF hφ.differentiableOn hγ
    ht₀, ?_⟩
  rw [hW.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hR₀.le hF hφ.differentiableOn hγ ht₀,
    deriv_const_add]
  ring

include hι hιs hιV hdim in
/-- An orbit of the transfer Hamiltonian meeting `{r ≤ R₀}` stays there, and is an orbit of the step
Hamiltonian. -/
private theorem isMIntegralCurve_step_of_le (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀)
    (hR : R₀ < R)
    (hγ : IsMIntegralCurve γ
      (ω.hamiltonianVectorField (liouvilleTransferHamiltonian Z V W a R₀ R s μ)))
    (ht₀ : liouvilleRadialCoordinate Z W (γ t₀) ≤ R₀) :
    (∀ t, liouvilleRadialCoordinate Z W (γ t) ≤ R₀) ∧
      IsMIntegralCurve γ (ω.hamiltonianVectorField
        (stepHamiltonian (liouvilleTransferProfile a R₀ s) a R₀ V (liouvilleFlowOut Z V)
          (liouvilleFlowOutRadius Z V))) := by
  have hle (t : ℝ) : liouvilleRadialCoordinate Z W (γ t) ≤ R₀ := by
    by_contra! ht
    have := (hW.liouvilleRadialCoordinate_eq_and_action_eq_of_lt hV hVW hZ ha ha₁ hR₀ hγ ht).1 t₀
    linarith
  refine ⟨hle, (isMIntegralCurve_congr_vectorField fun t ↦ ?_).1 hγ⟩
  rw [liouvilleTransferHamiltonian_def, SmoothTwoForm.hamiltonianVectorField_add
    ((hW.contMDiff_step hV hZ hι hιs hιV hdim ha ha₁ hR₀ _).mdifferentiableAt (by simp))
    ((hW.contMDiff_liouvilleSlopeHamiltonian hZ hR₀ hR.le _).mdifferentiableAt (by simp)),
    hW.hamiltonianVectorField_liouvilleSlopeHamiltonian_eq_zero hZ hR₀ hR.le (hle t), add_zero]

include hι hιs hιV hdim in
/-- The orbits of the transfer Hamiltonian meeting `{r ≤ R₀}`. -/
private theorem action_eq_of_le (ha : 0 < a) (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀) (hR : R₀ < R)
    (hγ : IsMIntegralCurve γ
      (ω.hamiltonianVectorField (liouvilleTransferHamiltonian Z V W a R₀ R s μ)))
    (ht₀ : liouvilleRadialCoordinate Z W (γ t₀) ≤ R₀) :
    (γ t₀ ∉ liouvilleFlowOut Z V ∧
      -pathIntegral α.val γ 0 1 -
          ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t) =
        -stepHamiltonian (liouvilleTransferProfile a R₀ s) a R₀ V (liouvilleFlowOut Z V)
          (liouvilleFlowOutRadius Z V) (γ t₀)) ∨
    (∀ t, γ t ∈ liouvilleFlowOut Z V ∧
        liouvilleFlowOutRadius Z V (γ t) = liouvilleFlowOutRadius Z V (γ t₀)) ∧
      -pathIntegral α.val γ 0 1 -
          ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t) =
        liouvilleFlowOutRadius Z V (γ t₀) *
            deriv (liouvilleTransferProfile a R₀ s) (liouvilleFlowOutRadius Z V (γ t₀)) -
          liouvilleTransferProfile a R₀ s (liouvilleFlowOutRadius Z V (γ t₀)) := by
  have hc := hW.isCompleteVectorField hZ
  obtain ⟨hle, hγ'⟩ := hW.isMIntegralCurve_step_of_le hV hVW hZ hι hιs hιV hdim ha ha₁ hR₀ hR hγ ht₀
  have hU := hV.isOpen_liouvilleFlowOut hZ hc hι hιs hιV hdim
  have hρ := fun y (hy : y ∈ liouvilleFlowOut Z V) ↦
    (hV.contMDiffAt_liouvilleFlowOutRadius hZ hc hι hιs hιV hdim hy).mdifferentiableAt
      (n := (⊤ : ℕ∞)) (by simp)
  have hφ := fun y (_ : y ∈ liouvilleFlowOut Z V) ↦
    (differentiable_liouvilleTransferProfile (a := a) (R₀ := R₀) (s := s)).differentiableAt
      (x := liouvilleFlowOutRadius Z V y)
  have hlev := fun c ↦ (hV.isCompact_liouvilleFlowOutRadius_level hZ hc c).isClosed
  simp only [fun t ↦ liouvilleTransferHamiltonian_of_le (Z := Z) (V := V) (a := a) (s := s)
    (μ := μ) hR.le (hle t)]
  by_cases h₀ : γ t₀ ∈ liouvilleFlowOut Z V
  · exact Or.inr ⟨hV.isNondegenerate.mem_and_apply_eq_of_isMIntegralCurve hU hρ
      eqOn_stepHamiltonian hφ hγ' h₀ (hlev _),
      hV.isNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ
        (fun _ ↦ hV.mvfderiv_liouvilleFlowOutRadius_apply hZ hc hι hιs hιV hdim)
        eqOn_stepHamiltonian hφ hγ' h₀ (hlev _)⟩
  · refine Or.inl ⟨h₀, ?_⟩
    have hconst : γ = fun _ ↦ γ t₀ := funext fun t ↦
      hV.isNondegenerate.apply_eq_of_isMIntegralCurve_stepHamiltonian hU hρ hφ hlev
        (fun _ ↦ liouvilleTransferProfile_eq_of_le ha ha₁ hR₀)
        (fun r ↦ liouvilleTransferProfile_of_ge ha ha₁ hR₀) (by linarith) hR₀.le hV.isClosed
        frontier_subset_liouvilleFlowOut (fun _ ↦ hV.mem_iff_liouvilleFlowOutRadius_le_one hZ hc)
        (hV.isCompact_liouvilleFlowOutRadius_band hZ hc ha R₀).isClosed hγ' h₀ t
    rw [hconst]
    simp

include hι hιs hιV hdim in
/-- **The orbits in the subdomain have nonnegative action.** Every integral curve of the Hamiltonian
vector field of the transfer Hamiltonian that meets `V` has action
`-∫_γ α - ∫₀¹ H(γ(t)) dt ≥ 0`. The curve need not be periodic, and there is no condition on the
slopes other than `s ≥ 0`. -/
theorem nonneg_neg_pathIntegral_sub_integral_liouvilleTransferHamiltonian (ha : 0 < a)
    (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀) (hR : R₀ < R) (hs : 0 ≤ s)
    (hγ : IsMIntegralCurve γ
      (ω.hamiltonianVectorField (liouvilleTransferHamiltonian Z V W a R₀ R s μ)))
    (ht₀ : γ t₀ ∈ V) :
    0 ≤ -pathIntegral α.val γ 0 1 -
      ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t) := by
  have hr : liouvilleRadialCoordinate Z W (γ t₀) ≤ R₀ := by
    rw [(hW.liouvilleRadialCoordinate_eq_one_iff hZ).2 (hVW ht₀)]
    exact hR₀.le
  rcases hW.action_eq_of_le hV hVW hZ hι hιs hιV hdim ha ha₁ hR₀ hR hγ hr with
    ⟨h₀, h⟩ | ⟨h₀, h⟩
  · rw [h, stepHamiltonian_of_notMem_of_mem h₀ ht₀,
      liouvilleTransferProfile_of_le ha.le (by linarith) hR₀.le le_rfl, neg_zero]
  · rw [h, sub_nonneg]
    exact liouvilleTransferProfile_le_mul_deriv ha.le hR₀.le hs (liouvilleFlowOutRadius_pos _)
      ((hV.mem_iff_liouvilleFlowOutRadius_le_one hZ (hW.isCompleteVectorField hZ) (h₀ t₀).1).1 ht₀)

variable [FiniteDimensional ℝ E'] (hιi : Injective ι)

include hι hιs hιV hdim hιi in
/-- **The orbits outside the subdomain have action at most `2 a s - δ`.** Let `δ ≥ 0` be such that
the Reeb flow of the boundary of `V` has no period in `(s - δ, s]`, and let `0 ≤ μ` with `μ R ≤ s -
δ`. Then every `1`-periodic orbit of the transfer Hamiltonian that meets the complement of `V` has
action at most `2 a s - δ`, which is negative for `2 a s < δ`. -/
theorem neg_pathIntegral_sub_integral_liouvilleTransferHamiltonian_le (ha : 0 < a)
    (ha₁ : 2 * a ≤ 1) (hR₀ : 1 < R₀) (hR : R₀ < R) (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμδ : μ * R ≤ s - δ)
    (hper : ∀ T ∈ Ioc (s - δ) s, ¬∃ c : ℝ → S,
      IsMIntegralCurve c (SmoothForm.mpullback ι hι α).reebVectorField ∧ Periodic c T)
    (hγ : IsMIntegralCurve γ
      (ω.hamiltonianVectorField (liouvilleTransferHamiltonian Z V W a R₀ R s μ)))
    (hγ₁ : Periodic γ 1) (ht₀ : γ t₀ ∉ V) :
    -pathIntegral α.val γ 0 1 -
      ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t) ≤ 2 * a * s - δ := by
  have hsδ : 0 ≤ s - δ := (mul_nonneg hμ (by linarith)).trans hμδ
  have hs : 0 ≤ s := by linarith
  have hφR₀ := mul_le_liouvilleTransferProfile ha ha₁ hR₀ hs
  rcases lt_or_ge R₀ (liouvilleRadialCoordinate Z W (γ t₀)) with hr | hr
  · rw [(hW.liouvilleRadialCoordinate_eq_and_action_eq_of_lt hV hVW hZ ha ha₁ hR₀ hγ hr).2]
    linarith [mul_deriv_sub_liouvilleSlopeProfile_le hR hμ
      (liouvilleRadialCoordinate_pos Z W (γ t₀)).le]
  have hc := hW.isCompleteVectorField hZ
  rcases hW.action_eq_of_le hV hVW hZ hι hιs hιV hdim ha ha₁ hR₀ hR hγ hr with
    ⟨h₀, h⟩ | ⟨h₀, h⟩
  · rw [h, stepHamiltonian_of_notMem_of_notMem h₀ ht₀]
    linarith
  set ρ := liouvilleFlowOutRadius Z V (γ t₀)
  have hρ₁ : 1 < ρ := not_le.1 fun h' ↦
    ht₀ ((hV.mem_iff_liouvilleFlowOutRadius_le_one hZ hc (h₀ t₀).1).2 h')
  obtain ⟨hT₀, hTs⟩ := deriv_liouvilleTransferProfile_mem_Icc (R₀ := R₀) ha ha₁ hs hρ₁.le
  -- The slope at the level of `γ` is `0` or a Reeb period at most `s`, so at most `s - δ`.
  have hT : deriv (liouvilleTransferProfile a R₀ s) ρ ≤ s - δ := by
    rcases hT₀.eq_or_lt with hT₀ | hT₀
    · rwa [← hT₀]
    by_contra! hT
    refine hper _ ⟨hT, hTs⟩ ((hV.exists_periodic_hamiltonianVectorField_iff_reebVectorField hZ hc
      hι hιs hιV hdim hιi (zero_lt_one.trans hρ₁)).1
      ((SmoothTwoForm.exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp
        (hV.isOpen_liouvilleFlowOut hZ hc hι hιs hιV hdim)
        (fun y hy ↦ (hV.contMDiffAt_liouvilleFlowOutRadius hZ hc hι hιs hιV hdim
          hy).mdifferentiableAt (by simp)) eqOn_stepHamiltonian
        differentiable_liouvilleTransferProfile.differentiableAt hT₀.ne').1
        ⟨γ, (hW.isMIntegralCurve_step_of_le hV hVW hZ hι hιs hιV hdim ha ha₁ hR₀ hR hγ hr).2, hγ₁,
          h₀⟩))
  rw [h]
  linarith [mul_deriv_sub_liouvilleTransferProfile_le (R₀ := R₀) ha ha₁ hR₀.le hs hρ₁.le]

include hι hιs hιV hdim hιi in
/-- **The action separates the orbits in a Liouville subdomain from all others.** Let `M` be a
completion of the Liouville domain `W`, let `V ⊆ W` be a Liouville domain for the same form and
primitive, and let `ι : S → M` be a smooth injective immersion onto the boundary of `V` of a
boundaryless manifold of one dimension less. Let `s` be a slope which is not the period of a closed
Reeb orbit of the contact form `ι^* α`, and let `1 < R₀ < R` and `0 ≤ μ` with `μ R < s`. Then there
are `ε > 0` and `a₀ > 0` such that for all `0 < a ≤ a₀` every `1`-periodic orbit of the transfer
Hamiltonian, of slope `s` at `∂V` and `μ` at infinity, either lies in `V` and has action at least
`0`, or lies outside `V` and has action at most `-ε`.

So the generators of the Floer complex of a Hamiltonian linear at infinity of slope `μ` on `M` split
by the action into those outside `V`, which span a subcomplex since the differential decreases the
action, and those in `V`, which span the quotient that the Viterbo transfer map projects to. -/
theorem exists_pos_forall_liouvilleTransferHamiltonian (hR₀ : 1 < R₀) (hR : R₀ < R) (hμ : 0 ≤ μ)
    (hμs : μ * R < s)
    (hper : ¬∃ c : ℝ → S,
      IsMIntegralCurve c (SmoothForm.mpullback ι hι α).reebVectorField ∧ Periodic c s) :
    ∃ ε > 0, ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ γ : ℝ → M,
      IsMIntegralCurve γ
        (ω.hamiltonianVectorField (liouvilleTransferHamiltonian Z V W a R₀ R s μ)) →
      Periodic γ 1 →
      ((∀ t, γ t ∈ V) ∧ 0 ≤ -pathIntegral α.val γ 0 1 -
          ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t)) ∨
        ((∀ t, γ t ∉ V) ∧ -pathIntegral α.val γ 0 1 -
          ∫ t in 0..1, liouvilleTransferHamiltonian Z V W a R₀ R s μ (γ t) ≤ -ε) := by
  have hc := hW.isCompleteVectorField hZ
  have hs : 0 < s := (mul_nonneg hμ (by linarith)).trans_lt hμs
  have : T2Space S := T2Space.of_injective_continuous hιi hι.continuous
  have : CompactSpace S := hV.compactSpace_of_range_eq_frontier hZ hc hι hιs hιi hιV hdim
  have hR' : ContMDiff J J.tangent 1 (T% (SmoothForm.mpullback ι hι α).reebVectorField) :=
    (hV.isContactForm_mpullback hι (fun s ↦ hιV ▸ mem_range_self s) hιs
      hdim).contMDiff_reebVectorField.of_le (by simp)
  -- The Reeb periods of the compact boundary form a closed set, so there is a gap below `s`.
  obtain ⟨δ₀, hδ₀, hgap⟩ := Metric.isOpen_iff.1
    (isClosed_setOf_exists_isMIntegralCurve_periodic hR').isOpen_compl s hper
  set δ := min δ₀ (s - μ * R)
  have hδ : 0 < δ := lt_min hδ₀ (sub_pos.2 hμs)
  refine ⟨δ / 2, half_pos hδ, min (1 / 2) (δ / (4 * s)), by positivity, fun a ha ha₀ γ hγ hγ₁ ↦ ?_⟩
  have ha₁ : 2 * a ≤ 1 := by linarith [ha₀.trans (min_le_left _ _)]
  have has : 2 * a * s ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (ha₀.trans (min_le_right _ _))
    linarith
  have hout {t : ℝ} (ht : γ t ∉ V) :=
    hW.neg_pathIntegral_sub_integral_liouvilleTransferHamiltonian_le hV hVW hZ hι hιs hιV hdim hιi
      ha ha₁ hR₀ hR hμ hδ.le (by linarith [min_le_right δ₀ (s - μ * R)])
      (fun T hT ↦ hgap (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hT.2])]
        linarith [hT.1, min_le_left δ₀ (s - μ * R)])) hγ hγ₁ ht
  have hin {t : ℝ} (ht : γ t ∈ V) :=
    hW.nonneg_neg_pathIntegral_sub_integral_liouvilleTransferHamiltonian hV hVW hZ hι hιs hιV hdim
      ha ha₁ hR₀ hR hs.le hγ ht
  by_cases h₀ : γ 0 ∈ V
  · refine Or.inl ⟨fun t ↦ by_contra fun ht ↦ ?_, hin h₀⟩
    linarith [hin h₀, hout ht]
  · refine Or.inr ⟨fun t ht ↦ ?_, by linarith [hout h₀]⟩
    linarith [hin ht, hout h₀]

end IsLiouvilleCompletion

end Hamiltonian

end TauCeti
