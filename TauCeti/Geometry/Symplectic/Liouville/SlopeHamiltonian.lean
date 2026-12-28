/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
public import TauCeti.Geometry.Symplectic.Liouville.OrbitAction
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Radial Hamiltonians of a given slope on a Liouville completion

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`), with
Liouville field `Z` and radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W`, which is
`1` on `W` and grows like `eᵗ` along the Liouville flow on the cylindrical end. Symplectic
homology is the direct limit, as the slope `a` tends to infinity, of the Floer homologies of
Hamiltonians linear at infinity of slope `a`. This file constructs such Hamiltonians, one for each
slope, and determines their `1`-periodic orbits and the actions of these orbits.

For levels `1 < R₀ < R` of the radial coordinate and a slope `a`, the **slope Hamiltonian**
(`TauCeti.liouvilleSlopeHamiltonian`) is

`H_a = a (R - R₀) G ((r - R₀) / (R - R₀))`,

built from the primitive `G = TauCeti.smoothTransitionIntegral` of the smooth transition function,
which vanishes on `(-∞, 0]` and has slope `1` on `[1, ∞)`. It vanishes on `{r ≤ R₀}`, which
contains a neighbourhood of `W`, it equals `a r + b` on `{r ≥ R}`, and for `a ≥ 0` it is a convex
nondecreasing function of `r`. Hence `H_a` is smooth, although `r` is not smooth along the boundary
of `W`; it is linear at infinity with slope `a`; and `H_a = a H_1` is nondecreasing in the slope,
so that the homotopies between the Hamiltonians of increasing slopes can be chosen nondecreasing
in the homotopy parameter.

**The `1`-periodic orbits.** The Hamiltonian vector field of `H_a` is `a σ X_r` off `W`, with
`σ = smoothTransition ((r - R₀) / (R - R₀)) ∈ [0, 1]`, and it vanishes on `{r ≤ R₀}`. So an
integral curve of `X_{H_a}` meeting `{r ≤ R₀}` is constant, and a `1`-periodic orbit meeting
`{r > R₀}` lies on a level `c > R₀`, where `T = a σ(c) ∈ (0, a]` is the period of a closed orbit of
`X_r`, that is, of the Reeb flow of the boundary of `W`
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`), and
its action `-∫_γ α - ∫₀¹ H_a(γ(t)) dt` is at least `R₀ T`, because the profile of `H_a` is convex
and vanishes at `R₀`. Consequently:

* **Action windows.** If `ε < R₀ T` for every period `T ∈ (0, a]` of a closed orbit of `X_r`, every
  `1`-periodic orbit is either constant, with action `0`, or has action greater than `ε`. This
  splits the `1`-periodic orbits into the constant ones, of action `0`, and the nonconstant ones,
  of action greater than `ε`, as the zero-energy part and the positive part of symplectic homology
  require.
* **Confinement.** If the slope `a` is not the period of a closed orbit of `X_r`, every
  `1`-periodic orbit lies in the region `{r < R}`, whose closure `{r ≤ R}` is compact.

The constant orbits of `H_a` fill the whole region `{r ≤ R₀}`, so they are degenerate. The orbits
of a Hamiltonian that is a `C²`-small function on a truncation `{r ≤ R₀}` and radial beyond it are
treated by `IsLiouvilleCompletion.exists_pos_forall_eq_const_or_neg_pathIntegral_sub_integral_gt`
in `TauCeti.Geometry.Symplectic.Liouville.OrbitAction`.

## Main definitions

* `TauCeti.liouvilleSlopeHamiltonian Z W R₀ R a`: the Hamiltonian
  `a (R - R₀) G ((r - R₀) / (R - R₀))` of slope `a`, for `G = TauCeti.smoothTransitionIntegral`.
* `TauCeti.liouvilleSlopeProfile R₀ R a`: its radial profile
  `s ↦ a (R - R₀) G ((s - R₀) / (R - R₀))`.

## Main results

* `TauCeti.liouvilleSlopeHamiltonian_eq_comp`: the slope Hamiltonian is its radial profile
  composed with `r`; `TauCeti.deriv_liouvilleSlopeProfile`,
  `TauCeti.convexOn_liouvilleSlopeProfile` and `TauCeti.monotone_liouvilleSlopeProfile` give the
  derivative, convexity and monotonicity of the profile.
* `TauCeti.liouvilleSlopeHamiltonian_eq_zero_iff`, `TauCeti.liouvilleSlopeHamiltonian_of_ge`: the
  slope Hamiltonian vanishes exactly on `{r ≤ R₀}` and is affine of slope `a` on `{r ≥ R}`.
* `TauCeti.liouvilleSlopeHamiltonian_eq_mul`, `TauCeti.monotone_liouvilleSlopeHamiltonian_slope`:
  `H_a = a H_1`, and it is nondecreasing in the slope.

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `contMDiff_liouvilleSlopeHamiltonian`: the slope Hamiltonian is smooth.
* `isLinearAtInfinity_liouvilleSlopeHamiltonian`: it is linear at infinity with slope `a`.
* `liouvilleSlopeHamiltonian_eventuallyEq_zero`: it vanishes near every point of `{r < R₀}`.
* `mvfderiv_liouvilleSlopeHamiltonian_apply`,
  `mvfderiv_liouvilleSlopeHamiltonian_apply_pos_iff`: its derivative along the Liouville field is
  `a σ r`, positive exactly on `{r > R₀}` for `a > 0`.
* `isCompact_setOf_liouvilleSlopeHamiltonian_le`: its sublevel sets are compact for `a > 0`.
* `exists_contMDiff_isCompact_setOf_le`: a completion of `W` has a smooth function `f ≥ 0` with
  compact sublevel sets, zero on `W`, that the Liouville field increases wherever `f > 0`.
* `hamiltonianVectorField_liouvilleSlopeHamiltonian`,
  `hamiltonianVectorField_liouvilleSlopeHamiltonian_eq_zero`: its Hamiltonian vector field is
  `a σ X_r` on the cylindrical end and vanishes on `{r ≤ R₀}`.
* `apply_eq_of_isMIntegralCurve_liouvilleSlopeHamiltonian`: its orbits meeting `{r ≤ R₀}` are
  constant.
* `exists_periodic_and_mul_le_neg_pathIntegral_sub_integral_liouvilleSlopeHamiltonian`: a
  `1`-periodic orbit meeting `{r > R₀}` gives a closed orbit of `X_r` of period `T ∈ (0, a]`, and
  has action at least `R₀ T`.
* `neg_pathIntegral_sub_integral_liouvilleSlopeHamiltonian_eq_zero_or_gt`: the action windows.
* `liouvilleRadialCoordinate_lt_of_isMIntegralCurve_liouvilleSlopeHamiltonian`: the confinement of
  the `1`-periodic orbits when the slope is not a period.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Hamiltonians linear at infinity and the direct limit over the slope).
* A. Oancea, *A survey of Floer homology for manifolds with contact type boundary or symplectic
  homology*, Ensaios Matemáticos 7 (2004), Section 3 (radial Hamiltonians and the actions of
  their orbits).
-/

public section

open Filter Function Set
open scoped Manifold Topology

namespace TauCeti

/-! ### The radial profile -/

section Profile

variable {R₀ R a : ℝ}

/-- The radial profile `s ↦ a (R - R₀) G ((s - R₀) / (R - R₀))` of the slope Hamiltonian, where
`G = TauCeti.smoothTransitionIntegral`: the slope Hamiltonian is this profile composed with the
radial coordinate (`TauCeti.liouvilleSlopeHamiltonian_eq_comp`). -/
noncomputable def liouvilleSlopeProfile (R₀ R a s : ℝ) : ℝ :=
  a * ((R - R₀) * smoothTransitionIntegral ((s - R₀) / (R - R₀)))

/-- The explicit formula of the radial profile. -/
theorem liouvilleSlopeProfile_def (s : ℝ) :
    liouvilleSlopeProfile R₀ R a s =
      a * ((R - R₀) * smoothTransitionIntegral ((s - R₀) / (R - R₀))) :=
  (rfl)

/-- The derivative of the radial profile is `a ψ ((s - R₀) / (R - R₀))`, for the smooth transition
function `ψ = Real.smoothTransition`. -/
theorem hasDerivAt_liouvilleSlopeProfile (s : ℝ) :
    HasDerivAt (liouvilleSlopeProfile R₀ R a)
      (a * Real.smoothTransition ((s - R₀) / (R - R₀))) s := by
  rcases eq_or_ne (R - R₀) 0 with hR | hR
  · -- For `R = R₀` the profile vanishes identically.
    have : liouvilleSlopeProfile R₀ R a = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [liouvilleSlopeProfile_def, hR]
    simpa [this, hR] using hasDerivAt_const s (0 : ℝ)
  have h₁ : HasDerivAt (fun s ↦ (s - R₀) / (R - R₀)) (1 / (R - R₀)) s :=
    ((hasDerivAt_id' s).sub_const R₀).div_const (R - R₀)
  have : HasDerivAt (liouvilleSlopeProfile R₀ R a)
      (a * ((R - R₀) * (Real.smoothTransition ((s - R₀) / (R - R₀)) * (1 / (R - R₀))))) s :=
    (((hasDerivAt_smoothTransitionIntegral _).comp s h₁).const_mul (R - R₀)).const_mul a
  exact this.congr_deriv (by field_simp)

theorem deriv_liouvilleSlopeProfile (s : ℝ) :
    deriv (liouvilleSlopeProfile R₀ R a) s = a * Real.smoothTransition ((s - R₀) / (R - R₀)) :=
  (hasDerivAt_liouvilleSlopeProfile s).deriv

theorem contDiff_liouvilleSlopeProfile {n : ℕ∞} : ContDiff ℝ n (liouvilleSlopeProfile R₀ R a) :=
  contDiff_const.mul (contDiff_const.mul
    (contDiff_smoothTransitionIntegral.comp ((contDiff_id.sub contDiff_const).div_const _)))

theorem differentiable_liouvilleSlopeProfile : Differentiable ℝ (liouvilleSlopeProfile R₀ R a) :=
  contDiff_liouvilleSlopeProfile.differentiable one_ne_zero

/-- The radial profile vanishes on `(-∞, R₀]`. -/
theorem liouvilleSlopeProfile_of_le (hR : R₀ ≤ R) {s : ℝ} (hs : s ≤ R₀) :
    liouvilleSlopeProfile R₀ R a s = 0 := by
  rw [liouvilleSlopeProfile_def, smoothTransitionIntegral_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) (sub_nonneg.2 hR)), mul_zero, mul_zero]

/-- The radial profile is affine of slope `a` on `[R, ∞)`. -/
theorem liouvilleSlopeProfile_of_ge (hR : R₀ < R) {s : ℝ} (hs : R ≤ s) :
    liouvilleSlopeProfile R₀ R a s = a * (s - R + (R - R₀) * smoothTransitionIntegral 1) := by
  have hR' : 0 < R - R₀ := sub_pos.2 hR
  rw [liouvilleSlopeProfile_def,
    smoothTransitionIntegral_of_one_le ((one_le_div hR').2 (by linarith))]
  field_simp
  ring

/-- For `a ≥ 0` the radial profile is convex, since `G` is. -/
theorem convexOn_liouvilleSlopeProfile (hR : R₀ ≤ R) (ha : 0 ≤ a) :
    ConvexOn ℝ univ (liouvilleSlopeProfile R₀ R a) :=
  ((convexOn_smoothTransitionIntegral.comp_affineMap
    ((R - R₀)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ R₀))).smul
      (mul_nonneg ha (sub_nonneg.2 hR))).congr fun s _ ↦ by
    simp [liouvilleSlopeProfile_def, div_eq_inv_mul, mul_assoc]

/-- For `a ≥ 0` the radial profile is nondecreasing, since `G` is. -/
theorem monotone_liouvilleSlopeProfile (hR : R₀ ≤ R) (ha : 0 ≤ a) :
    Monotone (liouvilleSlopeProfile R₀ R a) :=
  ((monotone_smoothTransitionIntegral.comp fun _ _ hst ↦
    div_le_div_of_nonneg_right (sub_le_sub_right hst R₀) (sub_nonneg.2 hR)).const_mul
      (sub_nonneg.2 hR)).const_mul ha

/-- For `a ≥ 0` and the radial profile `φ`, the quantity `s φ'(s) - φ(s)`, which is the action of an
orbit on the level `s`, is at most `a R` at every `s ≥ 0`. -/
theorem mul_deriv_sub_liouvilleSlopeProfile_le (hR : R₀ < R) (ha : 0 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    s * deriv (liouvilleSlopeProfile R₀ R a) s - liouvilleSlopeProfile R₀ R a s ≤ a * R := by
  have hG (t : ℝ) : 0 ≤ a * ((R - R₀) * smoothTransitionIntegral t) :=
    mul_nonneg ha (mul_nonneg (sub_pos.2 hR).le (smoothTransitionIntegral_nonneg t))
  have hd : s * deriv (liouvilleSlopeProfile R₀ R a) s ≤ s * a := by
    rw [deriv_liouvilleSlopeProfile]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha (Real.smoothTransition.le_one _)) hs
  rcases le_total s R with hsR | hsR
  · have : 0 ≤ liouvilleSlopeProfile R₀ R a s := by
      rw [liouvilleSlopeProfile_def]
      exact hG _
    nlinarith
  · rw [liouvilleSlopeProfile_of_ge hR hsR]
    linarith [hG 1]

end Profile

/-! ### The slope Hamiltonian -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {W : Set M} {R₀ R a : ℝ} {x : M}

/-- The **slope Hamiltonian** of slope `a` on a completion of the Liouville domain `W` with
Liouville field `Z`: `a (R - R₀) G ((r - R₀) / (R - R₀))`, where `r` is the radial coordinate
`TauCeti.liouvilleRadialCoordinate Z W` and `G = TauCeti.smoothTransitionIntegral` is the primitive
of the smooth transition function; that is, the radial profile `TauCeti.liouvilleSlopeProfile`
evaluated at `r`. For `1 < R₀ < R` and `a ≥ 0` it is a smooth convex function of `r`, vanishing on
`{r ≤ R₀}` and linear at infinity with slope `a`. -/
noncomputable def liouvilleSlopeHamiltonian (Z : (x : M) → TangentSpace I x) (W : Set M)
    (R₀ R a : ℝ) (x : M) : ℝ :=
  liouvilleSlopeProfile R₀ R a (liouvilleRadialCoordinate Z W x)

/-- The explicit formula of the slope Hamiltonian, unfolding its radial profile. -/
theorem liouvilleSlopeHamiltonian_def (x : M) :
    liouvilleSlopeHamiltonian Z W R₀ R a x =
      a * ((R - R₀) *
        smoothTransitionIntegral ((liouvilleRadialCoordinate Z W x - R₀) / (R - R₀))) :=
  (rfl)

/-- The slope Hamiltonian is its radial profile composed with the radial coordinate. -/
theorem liouvilleSlopeHamiltonian_eq_comp :
    liouvilleSlopeHamiltonian Z W R₀ R a =
      liouvilleSlopeProfile R₀ R a ∘ liouvilleRadialCoordinate Z W :=
  (rfl)

/-- The slope Hamiltonian vanishes on `{r ≤ R₀}`. -/
theorem liouvilleSlopeHamiltonian_eq_zero (hR : R₀ ≤ R)
    (hx : liouvilleRadialCoordinate Z W x ≤ R₀) : liouvilleSlopeHamiltonian Z W R₀ R a x = 0 :=
  liouvilleSlopeProfile_of_le hR hx

/-- **The slope Hamiltonian vanishes exactly on `{r ≤ R₀}`**, for a nonzero slope. -/
theorem liouvilleSlopeHamiltonian_eq_zero_iff (hR : R₀ < R) (ha : a ≠ 0) :
    liouvilleSlopeHamiltonian Z W R₀ R a x = 0 ↔ liouvilleRadialCoordinate Z W x ≤ R₀ := by
  simp [liouvilleSlopeHamiltonian_def, ha, (sub_pos.2 hR).ne', div_nonpos_iff, (sub_pos.2 hR).le,
    not_le.2 (sub_pos.2 hR)]

/-- **The slope Hamiltonian is affine of slope `a` on `{r ≥ R}`**: there it is
`a (r - R + (R - R₀) G(1))`, for `G = TauCeti.smoothTransitionIntegral`. -/
theorem liouvilleSlopeHamiltonian_of_ge (hR : R₀ < R) (hx : R ≤ liouvilleRadialCoordinate Z W x) :
    liouvilleSlopeHamiltonian Z W R₀ R a x =
      a * (liouvilleRadialCoordinate Z W x - R + (R - R₀) * smoothTransitionIntegral 1) :=
  liouvilleSlopeProfile_of_ge hR hx

/-- The slope Hamiltonian of slope `a` is `a` times the slope Hamiltonian of slope `1`. -/
theorem liouvilleSlopeHamiltonian_eq_mul (x : M) :
    liouvilleSlopeHamiltonian Z W R₀ R a x = a * liouvilleSlopeHamiltonian Z W R₀ R 1 x := by
  rw [liouvilleSlopeHamiltonian_def, liouvilleSlopeHamiltonian_def, one_mul]

/-- The slope Hamiltonian of slope `0` is zero. -/
@[simp]
theorem liouvilleSlopeHamiltonian_zero_slope : liouvilleSlopeHamiltonian Z W R₀ R 0 = 0 :=
  funext fun _ ↦ zero_mul _

/-- The slope Hamiltonian of a nonnegative slope is nonnegative. -/
theorem liouvilleSlopeHamiltonian_nonneg (hR : R₀ ≤ R) (ha : 0 ≤ a) (x : M) :
    0 ≤ liouvilleSlopeHamiltonian Z W R₀ R a x :=
  mul_nonneg ha (mul_nonneg (sub_nonneg.2 hR) (smoothTransitionIntegral_nonneg _))

/-- **The slope Hamiltonian is nondecreasing in the slope.** -/
theorem monotone_liouvilleSlopeHamiltonian_slope (hR : R₀ ≤ R) (x : M) :
    Monotone fun a ↦ liouvilleSlopeHamiltonian Z W R₀ R a x :=
  fun _ _ haa' ↦
    mul_le_mul_of_nonneg_right haa'
      (mul_nonneg (sub_nonneg.2 hR) (smoothTransitionIntegral_nonneg _))

namespace IsLiouvilleCompletion

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}

/-- **The slope Hamiltonian is smooth.** -/
theorem contMDiff_liouvilleSlopeHamiltonian (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀) (hR : R₀ ≤ R) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (liouvilleSlopeHamiltonian Z W R₀ R a) := by
  rw [liouvilleSlopeHamiltonian_eq_comp]
  refine h.contMDiff_comp_liouvilleRadialCoordinate hZ contDiff_liouvilleSlopeProfile h₁
    fun s hs ↦ ?_
  rw [liouvilleSlopeProfile_of_le hR hs.2, liouvilleSlopeProfile_of_le hR h₁.le]

/-- **The slope Hamiltonian is linear at infinity with slope `a`.** -/
theorem isLinearAtInfinity_liouvilleSlopeHamiltonian (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : R₀ < R) :
    IsLinearAtInfinity Z W (liouvilleSlopeHamiltonian Z W R₀ R a) a :=
  (h.isLinearAtInfinity_iff hZ).2 ⟨R, a * ((R - R₀) * smoothTransitionIntegral 1 - R), fun x hx ↦ by
    rw [liouvilleSlopeHamiltonian_of_ge hR hx]
    ring⟩

/-- The slope Hamiltonian vanishes near every point of `{r < R₀}`. -/
theorem liouvilleSlopeHamiltonian_eventuallyEq_zero (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : R₀ ≤ R)
    (hx : liouvilleRadialCoordinate Z W x < R₀) :
    liouvilleSlopeHamiltonian Z W R₀ R a =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt (h.continuous_liouvilleRadialCoordinate hZ)
    continuous_const).mem_nhds hx] with y hy
  exact liouvilleSlopeHamiltonian_eq_zero hR (le_of_lt hy)

/-- **The derivative of the slope Hamiltonian along the Liouville field** is `a σ r`, with
`σ = smoothTransition ((r - R₀) / (R - R₀))`. -/
theorem mvfderiv_liouvilleSlopeHamiltonian_apply (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀) (hR : R₀ ≤ R) :
    mvfderiv I (liouvilleSlopeHamiltonian Z W R₀ R a) x (Z x) =
      a * Real.smoothTransition ((liouvilleRadialCoordinate Z W x - R₀) / (R - R₀)) *
        liouvilleRadialCoordinate Z W x := by
  by_cases hx : x ∈ W
  · -- Near a point of `W` the Hamiltonian vanishes identically, and `σ = 0` there.
    have hr := (h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hx
    rw [(h.liouvilleSlopeHamiltonian_eventuallyEq_zero hZ hR (hr.trans_lt h₁)).mvfderiv_eq,
      mvfderiv_const, hr, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 h₁.le) (sub_nonneg.2 hR))]
    simp
  · rw [liouvilleSlopeHamiltonian_eq_comp, mvfderiv_comp_apply_of_differentiableAt
      differentiable_liouvilleSlopeProfile.differentiableAt
      ((h.contMDiffAt_liouvilleRadialCoordinate hZ hx).mdifferentiableAt (by simp)),
      h.mvfderiv_liouvilleRadialCoordinate_apply hZ hx, fderiv_eq_smul_deriv,
      deriv_liouvilleSlopeProfile, smul_eq_mul, mul_comm]

/-- **The Liouville field increases the slope Hamiltonian exactly on `{r > R₀}`**, for a positive
slope. -/
theorem mvfderiv_liouvilleSlopeHamiltonian_apply_pos_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀) (hR : R₀ < R) (ha : 0 < a) :
    0 < mvfderiv I (liouvilleSlopeHamiltonian Z W R₀ R a) x (Z x) ↔
      R₀ < liouvilleRadialCoordinate Z W x := by
  rw [h.mvfderiv_liouvilleSlopeHamiltonian_apply hZ h₁ hR.le]
  refine ⟨fun hpos ↦ ?_, fun hx ↦ ?_⟩
  · by_contra! hx
    simp [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx)
      (sub_pos.2 hR).le)] at hpos
  · have hσ := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hx) (sub_pos.2 hR))
    exact mul_pos (mul_pos ha hσ) (liouvilleRadialCoordinate_pos Z W x)

/-- **The sublevel sets of the slope Hamiltonian are compact**, for a positive slope. -/
theorem isCompact_setOf_liouvilleSlopeHamiltonian_le (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : R₀ < R) (ha : 0 < a) (c : ℝ) :
    IsCompact {x | liouvilleSlopeHamiltonian Z W R₀ R a x ≤ c} := by
  have hH : Continuous (liouvilleSlopeHamiltonian Z W R₀ R a) := by
    rw [liouvilleSlopeHamiltonian_eq_comp]
    exact differentiable_liouvilleSlopeProfile.continuous.comp
      (h.continuous_liouvilleRadialCoordinate hZ)
  -- Where `H ≤ c`, either `r ≤ R`, or `a (r - R) ≤ H ≤ c`.
  refine (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ (max R (R + c / a))).of_isClosed_subset
    (isClosed_le hH continuous_const) fun x hx ↦
      mem_ofPred_eq ▸ le_max_iff.2 (or_iff_not_imp_left.2 fun hxR ↦ ?_)
  rw [mem_ofPred_eq, liouvilleSlopeHamiltonian_of_ge hR (not_le.1 hxR).le, ← le_div_iff₀' ha] at hx
  have := mul_nonneg (sub_pos.2 hR).le (smoothTransitionIntegral_nonneg 1)
  linarith

/-- **A completion has a smooth exhausting function increasing along the Liouville field.** On a
completion of `W` there is a smooth function `f ≥ 0` with compact sublevel sets that vanishes on `W`
and that the Liouville field increases wherever `f` is positive. -/
theorem exists_contMDiff_isCompact_setOf_le (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ c, IsCompact {x | f x ≤ c}) ∧ (∀ x ∈ W, f x = 0) ∧
        ∀ x, 0 < f x → 0 < mvfderiv I f x (Z x) := by
  -- The slope Hamiltonian of slope `1` with `R₀ = 2` and `R = 3`.
  have h₂₃ : (2 : ℝ) < 3 := by norm_num
  refine ⟨liouvilleSlopeHamiltonian Z W 2 3 1,
    h.contMDiff_liouvilleSlopeHamiltonian hZ one_lt_two h₂₃.le,
    liouvilleSlopeHamiltonian_nonneg h₂₃.le zero_le_one,
    h.isCompact_setOf_liouvilleSlopeHamiltonian_le hZ h₂₃ one_pos,
    fun x hx ↦ liouvilleSlopeHamiltonian_eq_zero h₂₃.le
      (((h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hx).trans_le one_le_two), fun x hx ↦ ?_⟩
  rw [h.mvfderiv_liouvilleSlopeHamiltonian_apply_pos_iff hZ one_lt_two h₂₃ one_pos, ← not_le,
    ← liouvilleSlopeHamiltonian_eq_zero_iff h₂₃ one_ne_zero]
  exact hx.ne'

/-- **The Hamiltonian vector field of the slope Hamiltonian on the cylindrical end** is
`a σ X_r` with `σ = smoothTransition ((r - R₀) / (R - R₀))`. -/
theorem hamiltonianVectorField_liouvilleSlopeHamiltonian (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ W) :
    ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a) x =
      (a * Real.smoothTransition ((liouvilleRadialCoordinate Z W x - R₀) / (R - R₀))) •
        ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W) x := by
  rw [h.hamiltonianVectorField_eq_smul_of_eventuallyEq hZ hx
    (Eventually.of_forall fun _ ↦ congrFun liouvilleSlopeHamiltonian_eq_comp _)
    differentiable_liouvilleSlopeProfile.differentiableAt, deriv_liouvilleSlopeProfile]

/-- **The Hamiltonian vector field of the slope Hamiltonian vanishes on `{r ≤ R₀}`.** -/
theorem hamiltonianVectorField_liouvilleSlopeHamiltonian_eq_zero (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀) (hR : R₀ ≤ R)
    (hx : liouvilleRadialCoordinate Z W x ≤ R₀) :
    ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a) x = 0 := by
  by_cases hxW : x ∈ W
  · -- Near a point of `W` the Hamiltonian vanishes identically.
    have hr := (h.liouvilleRadialCoordinate_eq_one_iff hZ).2 hxW
    rw [(h.liouvilleSlopeHamiltonian_eventuallyEq_zero hZ hR
      (hr.trans_lt h₁)).hamiltonianVectorField_eq ω,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply]
  · rw [h.hamiltonianVectorField_liouvilleSlopeHamiltonian hZ hxW,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx)
        (sub_nonneg.2 hR)), mul_zero, zero_smul]

variable {γ : ℝ → M}

/-- **An orbit of the slope Hamiltonian meeting `{r ≤ R₀}` is constant.** An integral curve of
the Hamiltonian vector field of the slope Hamiltonian stays on a level of `r` once it meets
`{r > R₀}`, so an integral curve meeting `{r ≤ R₀}` stays there, where the field vanishes. -/
theorem apply_eq_of_isMIntegralCurve_liouvilleSlopeHamiltonian (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀) (hR : R₀ ≤ R)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a)))
    {t₀ : ℝ} (ht₀ : liouvilleRadialCoordinate Z W (γ t₀) ≤ R₀) (t : ℝ) : γ t = γ t₀ := by
  have hle (s : ℝ) : liouvilleRadialCoordinate Z W (γ s) ≤ R₀ := by
    by_contra! hs
    have := h.liouvilleRadialCoordinate_eq_of_isMIntegralCurve hZ h₁.le
      (fun _ _ ↦ congrFun liouvilleSlopeHamiltonian_eq_comp _)
      differentiable_liouvilleSlopeProfile.differentiableOn hγ hs t₀
    linarith
  exact IsMIntegralCurve.apply_eq_of_forall_eq_zero hγ
    (fun s ↦ h.hamiltonianVectorField_liouvilleSlopeHamiltonian_eq_zero hZ h₁ hR (hle s)) t₀ t

/-- A `1`-periodic orbit of the slope Hamiltonian meeting `{r > R₀}` on the level `c` gives a
closed orbit of `X_r` of period `a σ(c)`, with `σ = smoothTransition ((r - R₀) / (R - R₀))`, on
every level `c' > 1`. -/
private theorem exists_periodic_of_isMIntegralCurve_liouvilleSlopeHamiltonian
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀)
    (hR : R₀ < R) (ha : a ≠ 0)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a)))
    (hγ1 : Periodic γ 1) {t₀ : ℝ} (ht₀ : R₀ < liouvilleRadialCoordinate Z W (γ t₀)) {c' : ℝ}
    (hc' : 1 < c') :
    ∃ δ : ℝ → M, IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
      Periodic δ (a * Real.smoothTransition ((liouvilleRadialCoordinate Z W (γ t₀) - R₀) /
        (R - R₀))) ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c' := by
  have hF : ∀ y, R₀ < liouvilleRadialCoordinate Z W y →
      liouvilleSlopeHamiltonian Z W R₀ R a y =
        liouvilleSlopeProfile R₀ R a (liouvilleRadialCoordinate Z W y) :=
    fun _ _ ↦ congrFun liouvilleSlopeHamiltonian_eq_comp _
  have hσ : 0 < Real.smoothTransition ((liouvilleRadialCoordinate Z W (γ t₀) - R₀) / (R - R₀)) :=
    Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 ht₀) (sub_pos.2 hR))
  have := (h.exists_periodic_hamiltonianVectorField_iff hZ h₁.le hF ht₀
    differentiable_liouvilleSlopeProfile.differentiableAt
    (by rw [deriv_liouvilleSlopeProfile]; exact mul_ne_zero ha hσ.ne') hc').1
    ⟨γ, hγ, hγ1, h.liouvilleRadialCoordinate_eq_of_isMIntegralCurve hZ h₁.le hF
      differentiable_liouvilleSlopeProfile.differentiableOn hγ ht₀⟩
  rwa [deriv_liouvilleSlopeProfile] at this

/-- **The nonconstant orbits of the slope Hamiltonian.** Let `γ` be a `1`-periodic orbit of the
Hamiltonian vector field of the slope Hamiltonian of slope `a > 0` that meets `{r > R₀}`. Then
there is `T ∈ (0, a]` that is the period of a closed orbit of `X_r` on any given level `c' > 1`,
and the action of `γ` is at least `R₀ T`. The number `T` is `a σ(c)` for the level `c` of `γ`,
with `σ = smoothTransition ((r - R₀) / (R - R₀))`, and the bound holds because the profile of the
slope Hamiltonian is convex and vanishes at `R₀`. -/
theorem exists_periodic_and_mul_le_neg_pathIntegral_sub_integral_liouvilleSlopeHamiltonian
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀)
    (hR : R₀ < R) (ha : 0 < a)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a)))
    (hγ1 : Periodic γ 1) {t₀ : ℝ} (ht₀ : R₀ < liouvilleRadialCoordinate Z W (γ t₀)) {c' : ℝ}
    (hc' : 1 < c') :
    ∃ T, 0 < T ∧ T ≤ a ∧ (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
        Periodic δ T ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c') ∧
      R₀ * T ≤ -pathIntegral α.val γ 0 1 -
        ∫ t in 0..1, liouvilleSlopeHamiltonian Z W R₀ R a (γ t) := by
  set σ := Real.smoothTransition ((liouvilleRadialCoordinate Z W (γ t₀) - R₀) / (R - R₀))
  have hσ : 0 < σ := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 ht₀) (sub_pos.2 hR))
  refine ⟨a * σ, mul_pos ha hσ, mul_le_of_le_one_right ha.le (Real.smoothTransition.le_one _),
    h.exists_periodic_of_isMIntegralCurve_liouvilleSlopeHamiltonian hZ h₁ hR ha.ne' hγ hγ1 ht₀
      hc', ?_⟩
  have := h.mul_deriv_sub_le_neg_pathIntegral_sub_integral hZ h₁.le
    (fun _ _ ↦ congrFun liouvilleSlopeHamiltonian_eq_comp _)
    differentiable_liouvilleSlopeProfile.differentiableOn
    ((convexOn_liouvilleSlopeProfile hR.le ha.le).subset (subset_univ _) (convex_Ici _)) hγ ht₀
  rwa [deriv_liouvilleSlopeProfile, liouvilleSlopeProfile_of_le hR.le le_rfl, sub_zero] at this

/-- **The action windows of the slope Hamiltonian.** Let `ε` be such that `ε < R₀ T` for every
period `T ∈ (0, a]` of a closed orbit of `X_r` on some level `c' > 1`, that is, of the Reeb flow
of the boundary of `W`. Then every `1`-periodic orbit of the Hamiltonian vector field of the slope
Hamiltonian of slope `a > 0` is either constant, with action `0`, or has action greater than
`ε`. -/
theorem neg_pathIntegral_sub_integral_liouvilleSlopeHamiltonian_eq_zero_or_gt
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀)
    (hR : R₀ < R) (ha : 0 < a) {ε c' : ℝ} (hc' : 1 < c')
    (hper : ∀ T, 0 < T → T ≤ a → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
        Periodic δ T ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c') → ε < R₀ * T)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a)))
    (hγ1 : Periodic γ 1) :
    ((∀ t, γ t = γ 0) ∧
        -pathIntegral α.val γ 0 1 - ∫ t in 0..1, liouvilleSlopeHamiltonian Z W R₀ R a (γ t) = 0) ∨
      ε < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, liouvilleSlopeHamiltonian Z W R₀ R a (γ t) := by
  by_cases hend : ∃ t₀, R₀ < liouvilleRadialCoordinate Z W (γ t₀)
  · obtain ⟨t₀, ht₀⟩ := hend
    obtain ⟨T, hT, hTa, hδ, hle⟩ :=
      h.exists_periodic_and_mul_le_neg_pathIntegral_sub_integral_liouvilleSlopeHamiltonian hZ h₁
        hR ha hγ hγ1 ht₀ hc'
    exact Or.inr ((hper T hT hTa hδ).trans_le hle)
  · -- The orbit stays in `{r ≤ R₀}`, so it is constant at a zero of the Hamiltonian.
    simp only [not_exists, not_lt] at hend
    have hc := h.apply_eq_of_isMIntegralCurve_liouvilleSlopeHamiltonian hZ h₁ hR.le hγ (hend 0)
    refine Or.inl ⟨hc, ?_⟩
    rw [show γ = fun _ ↦ γ 0 from funext hc, pathIntegral_const_curve]
    simp [liouvilleSlopeHamiltonian_eq_zero hR.le (hend 0)]

/-- **The orbits of the slope Hamiltonian are confined.** If the slope `a ≠ 0` is not the period of
a closed orbit of `X_r` on some level `c' > 1`, that is, of the Reeb flow of the boundary of `W`,
then every `1`-periodic orbit of the Hamiltonian vector field of the slope Hamiltonian lies in the
region `{r < R}`, whose closure `{r ≤ R}` is compact: on `{r ≥ R}` the Hamiltonian is `a r + b`,
whose nonconstant `1`-periodic orbits are closed orbits of `X_r` of period `a`. -/
theorem liouvilleRadialCoordinate_lt_of_isMIntegralCurve_liouvilleSlopeHamiltonian
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (h₁ : 1 < R₀)
    (hR : R₀ < R) (ha : a ≠ 0) {c' : ℝ} (hc' : 1 < c')
    (hna : ¬ ∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
        Periodic δ a ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c')
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField (liouvilleSlopeHamiltonian Z W R₀ R a)))
    (hγ1 : Periodic γ 1) (t : ℝ) : liouvilleRadialCoordinate Z W (γ t) < R := by
  by_contra! ht
  have hδ := h.exists_periodic_of_isMIntegralCurve_liouvilleSlopeHamiltonian hZ h₁ hR ha hγ hγ1
    (hR.trans_le ht) hc'
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hR)).2 (by linarith)),
    mul_one] at hδ
  exact hna hδ

end IsLiouvilleCompletion

end TauCeti
