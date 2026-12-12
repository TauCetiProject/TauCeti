/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ModulusMajorant
import TauCeti.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Topology.Order.LocalExtr
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact `C¹` and approximate smooth contacts for Fréchet differentials

On a finite-dimensional real normed space `V`, an element `p` of the Fréchet superdifferential
`D⁺u(x)` is the derivative at `x` of a `C¹` function `φ` on all of `V` that touches `u` from above
at `x` strictly: `φ x = u x` and `u y < φ y` for `y ≠ x` near `x`. Conversely, if `u - φ` has a
local maximum at `x` for a function `φ` differentiable at `x`, then `fderiv ℝ φ x ∈ D⁺u(x)`
(`TauCeti.mem_frechetSuperdifferential_iff_exists_isLocalMax`). No regularity of `u` is assumed.

This is the form of the test-function characterization in which the viscosity predicates of
first-order equations can be tested by `C¹` functions only (Evans, §10.1.2, Lemma;
Crandall–Evans–Lions, Proposition 1.1).

The construction works in coordinates `w : Fin n → ℝ` with the sup norm, where the defect
`G w = u (x + w) - u x - p w` satisfies `G w ≤ ‖w‖ ρ(‖w‖)` for the monotone modulus
`ρ r = sup {G w / ‖w‖ | 0 < ‖w‖ ≤ r}`, which tends to `0` at `0`. Averaging twice,
`ρ₁ r = r⁻¹ ∫_r^{2r} ρ` is continuous with `ρ ≤ ρ₁`, and `σ r = ∫_r^{2r} ρ₁` is `C¹` with
`r ρ(r) ≤ σ r`. The test function adds `∑ i, (σ (w i) + σ (-w i) + w i ^ 2)`, which is `C¹`
because every summand is, and which dominates `σ ‖w‖ + ‖w‖ ^ 2` at a coordinate of maximal
modulus.

## Main statements

* `TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff` — `p ∈ D⁺u(x)` exactly when some
  `C¹` function `φ` on `V` with `fderiv ℝ φ x = p` touches `u` strictly from above at `x`;
* `TauCeti.mem_frechetSubdifferential_iff_exists_contDiff` — the same for `D⁻u(x)`, touching from
  below.
* `TauCeti.exists_contDiff_infty_upper_contact` and `TauCeti.exists_contDiff_infty_lower_contact`:
  smooth strict contacts at nearby points approximate either differential, assuming upper or lower
  semicontinuity, respectively.

The nearby smooth upper contact is adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas,
commit `69b65dd`, Apache-2.0), `exists_contDiff_upper_contact` in
`PDE/Analysis/Calculus/SmoothContact.lean`. The lower contact follows by negation.

The refinement in which `φ` is also `C^∞` on `V \ {x}` is not in this file.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.2, Lemma.
* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Proposition 1.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter Set
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {u : V → ℝ} {x : V} {p : V →L[ℝ] ℝ}

/-- **Test-function characterization by `C¹` functions**: on a finite-dimensional space, `p` lies
in the Fréchet superdifferential of `u` at `x` exactly when it is the derivative at `x` of a `C¹`
function `φ` on `V` that touches `u` strictly from above at `x`: `φ x = u x` and `u y < φ y` for
every `y ≠ x` near `x`. In particular `u - φ` has a strict local maximum at `x`. -/
theorem mem_frechetSuperdifferential_iff_exists_contDiff :
    p ∈ frechetSuperdifferential u x ↔
      ∃ φ : V → ℝ, ContDiff ℝ 1 φ ∧ fderiv ℝ φ x = p ∧ φ x = u x ∧
        ∀ᶠ y in 𝓝[≠] x, u y < φ y := by
  refine ⟨fun hp ↦ ?_, fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ?_⟩
  · set e := (Module.finBasis ℝ V).equivFunL
    set G : (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun w ↦ u (x + e.symm w) - u x - p (e.symm w)
      with hG
    have hGε : ∀ ε > 0, ∀ᶠ w in 𝓝 0, G w ≤ ε * ‖w‖ := by
      intro ε hε
      have ht : Tendsto (fun w ↦ x + e.symm w) (𝓝 0) (𝓝 x) :=
        (continuous_const.add e.symm.continuous).tendsto' 0 x (by simp)
      filter_upwards [ht.eventually
        (eventually_le_add_mul_norm_map_of_mem_frechetSuperdifferential e hp hε)] with w hw
      simp only [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply] at hw
      rw [hG]
      linarith
    obtain ⟨Ψ, hΨ, hΨ0, hΨnn, hΨG⟩ :=
      exists_contDiff_strict_majorant_of_eventually_le_mul_norm fun ε hε ↦
        nhdsWithin_le_nhds (hGε ε hε)
    have hΨd : HasFDerivAt Ψ (0 : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℝ) 0 := by
      have hmin : IsLocalMin Ψ 0 := Eventually.of_forall fun w ↦ hΨ0 ▸ hΨnn w
      have hd := (hΨ.differentiable one_ne_zero 0).hasFDerivAt
      rw [hmin.hasFDerivAt_eq_zero hd] at hd
      exact hd
    have h₁ : HasFDerivAt (fun y : V ↦ y - x) (ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).sub_const x
    refine ⟨fun y ↦ u x + p (y - x) + Ψ (e (y - x)), (contDiff_const.add
      (p.contDiff.comp (contDiff_id.sub contDiff_const))).add
        (hΨ.comp (e.contDiff.comp (contDiff_id.sub contDiff_const))), ?_, by simp [hΨ0], ?_⟩
    · -- The translated coordinate chart sends the contact point to the origin.
      have hcenter : e (x - x) = 0 := by simp
      have hchart : HasFDerivAt Ψ 0 (e (x - x)) := hcenter.symm ▸ hΨd
      have h : HasFDerivAt (fun y ↦ u x + p (y - x) + Ψ (e (y - x))) p x :=
        (((hasFDerivAt_const (u x) x).add (p.hasFDerivAt.comp x h₁)).add
          (hchart.comp x (e.hasFDerivAt.comp x h₁))).congr_fderiv (by ext; simp)
      exact h.fderiv
    · have ht : Tendsto (fun y ↦ e (y - x)) (𝓝[≠] x) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((e.continuous.comp (continuous_id.sub continuous_const)).tendsto' x 0
            (by simp)).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun y hy ↦ by simpa [sub_eq_zero] using hy)
      filter_upwards [ht.eventually hΨG] with y hy
      simp only [hG, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel] at hy
      linarith
  · rw [← hφx]
    exact (isLocalMax_sub_of_eventually_lt hφu hlt).mem_frechetSuperdifferential
      ((hφ.differentiable one_ne_zero) x).hasFDerivAt

/-- **Test-function characterization by `C¹` functions**: on a finite-dimensional space, `p` lies
in the Fréchet subdifferential of `u` at `x` exactly when it is the derivative at `x` of a `C¹`
function `φ` on `V` that touches `u` strictly from below at `x`. -/
theorem mem_frechetSubdifferential_iff_exists_contDiff :
    p ∈ frechetSubdifferential u x ↔
      ∃ φ : V → ℝ, ContDiff ℝ 1 φ ∧ fderiv ℝ φ x = p ∧ φ x = u x ∧
        ∀ᶠ y in 𝓝[≠] x, φ y < u y := by
  rw [← Set.neg_mem_neg, ← frechetSuperdifferential_neg,
    mem_frechetSuperdifferential_iff_exists_contDiff]
  refine ⟨fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg, ?_, by simp [hφu],
    hlt.mono fun y hy ↦ by linarith⟩, fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg,
    by rw [fderiv_fun_neg, hφx], by simp [hφu], hlt.mono fun y hy ↦ by linarith⟩⟩
  rw [fderiv_fun_neg, hφx, neg_neg]

variable {Ω : Set V}

/-- For `p ∈ D⁺u(x₀)` and `u` upper semicontinuous on an open set `Ω ∋ x₀`, the estimates used
below hold on a closed Euclidean ball around `x₀`. -/
private theorem exists_closedBall_estimates (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {x₀ : V} (hx₀ : x₀ ∈ Ω) {p : V →L[ℝ] ℝ} (hp : p ∈ frechetSuperdifferential u x₀) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ r > 0, ∀ z ∈ Euclidean.closedBall x₀ r, z ∈ Ω ∧
      u z ≤ u x₀ + p (z - x₀) + η * ‖toEuclidean z - toEuclidean x₀‖ ∧
      u z < u x₀ + δ ∧ dist z x₀ < δ ∧ -δ < p (z - x₀) := by
  have hc : ∀ᶠ z in 𝓝 x₀, u z < u x₀ + δ := by
    have := hu x₀ hx₀ (u x₀ + δ) (by linarith)
    rwa [hΩ.nhdsWithin_eq hx₀] at this
  have hpc : Tendsto (fun z ↦ p (z - x₀)) (𝓝 x₀) (𝓝 0) :=
    (p.continuous.comp (continuous_id.sub continuous_const)).tendsto' x₀ 0 (by simp)
  refine Euclidean.nhds_basis_closedBall.eventually_iff.1 ?_
  filter_upwards [hΩ.mem_nhds hx₀,
    eventually_le_add_mul_norm_map_of_mem_frechetSuperdifferential toEuclidean hp hη,
    hc, Metric.ball_mem_nhds x₀ hδ, hpc (Ioi_mem_nhds (neg_lt_zero.2 hδ))]
    with z hzΩ hzp hzc hzd hzpc
  exact ⟨hzΩ, by simpa only [map_sub] using hzp, hzc, hzd, hzpc⟩

/-- If `u` is upper semicontinuous on the closed Euclidean ball `K` of radius `r` around `x₀` and
lies below `u x₀ + p (z - x₀) + η ‖z - x₀‖` on `K`, then `u - ψ` attains its maximum over `K`
inside the open ball, for the paraboloid `ψ z = p (z - x₀) + (2η / r) ‖z - x₀‖²`; norms are taken
in `toEuclidean`. -/
private theorem exists_isMaxOn_sub_paraboloid {x₀ : V} {p : V →L[ℝ] ℝ} {η r : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hu : UpperSemicontinuousOn u (Euclidean.closedBall x₀ r))
    (hup : ∀ z ∈ Euclidean.closedBall x₀ r,
      u z ≤ u x₀ + p (z - x₀) + η * ‖toEuclidean z - toEuclidean x₀‖) :
    ∃ y ∈ Euclidean.closedBall x₀ r, ‖toEuclidean y - toEuclidean x₀‖ < r ∧
      IsMaxOn (fun z ↦ u z + -(p (z - x₀) + 2 * η / r * ‖toEuclidean z - toEuclidean x₀‖ ^ 2))
        (Euclidean.closedBall x₀ r) y := by
  have hx₀K : x₀ ∈ Euclidean.closedBall x₀ r :=
    Euclidean.ball_subset_closedBall (Euclidean.mem_ball_self hr)
  have hψ : Continuous fun z ↦ -(p (z - x₀) + 2 * η / r * ‖toEuclidean z - toEuclidean x₀‖ ^ 2) :=
    ((p.continuous.comp (continuous_id.sub continuous_const)).add (continuous_const.mul
      ((toEuclidean.continuous.sub continuous_const).norm.pow 2))).neg
  obtain ⟨y, hyK, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨x₀, hx₀K⟩
    Euclidean.isCompact_closedBall (hu.add (hψ.upperSemicontinuous.upperSemicontinuousOn _))
  refine ⟨y, hyK, (Euclidean.mem_closedBall_iff_norm.1 hyK).lt_of_ne fun hyr ↦ ?_, hmax⟩
  -- On the boundary sphere `u - ψ ≤ u x₀ - η r < u x₀`, the value at the centre.
  have h₀ := hmax hx₀K
  have h₁ := hup y hyK
  simp only [sub_self, map_zero, norm_zero, mem_ofPred_eq, hyr] at h₀ h₁
  have : 2 * η / r * r ^ 2 = 2 * η * r := by field_simp
  linarith [mul_pos hη hr]

/-- If `y` maximizes `u - ψ` over a neighbourhood of `y`, then `ψ + ‖· - y‖²`, shifted by a
constant, lies strictly above `u` at every `z ≠ y` near `y`; the norm is taken in `toEuclidean`. -/
private theorem eventually_lt_of_isMaxOn {ψ : V → ℝ} {K : Set V} {y : V} (hK : K ∈ 𝓝 y)
    (hmax : IsMaxOn (fun z ↦ u z + -ψ z) K y) :
    ∀ᶠ z in 𝓝[≠] y, u z < ψ z + ‖toEuclidean z - toEuclidean y‖ ^ 2 + (u y - ψ y) := by
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with z hz hzy
  have h₁ : u z + -ψ z ≤ u y + -ψ y := hmax hz
  have h₂ : 0 < ‖toEuclidean z - toEuclidean y‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (toEuclidean.injective.ne hzy))) 2
  linarith

/-- The derivative at `y` of `p (· - x₀) + c ‖· - x₀‖² + ‖· - y‖²`, plus a constant, lies within
`2 c ‖toEuclidean‖ ‖y - x₀‖` of `p`; the norms of points are taken in `toEuclidean`. -/
private theorem norm_fderiv_paraboloid_sub_le (p : V →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) (x₀ y : V)
    (k : ℝ) :
    ‖fderiv ℝ (fun z ↦ p (z - x₀) + c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2 +
      ‖toEuclidean z - toEuclidean y‖ ^ 2 + k) y - p‖ ≤
      2 * c * (‖toEuclidean y - toEuclidean x₀‖ *
        ‖(toEuclidean (E := V) : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))‖) := by
  set E := (toEuclidean (E := V) : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
  have h₁ : HasFDerivAt (fun z ↦ toEuclidean z - toEuclidean x₀) E y :=
    toEuclidean.hasFDerivAt.sub_const _
  have h₂ : HasFDerivAt (fun z ↦ toEuclidean z - toEuclidean y) E y :=
    toEuclidean.hasFDerivAt.sub_const _
  have hD : HasFDerivAt (fun z ↦ p (z - x₀) + c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2 +
      ‖toEuclidean z - toEuclidean y‖ ^ 2 + k)
      (p + (2 * c) • (innerSL ℝ (toEuclidean y - toEuclidean x₀)).comp E) y :=
    ((((p.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).add
      (h₁.norm_sq.const_mul c)).add h₂.norm_sq).add_const _).congr_fderiv (by
        ext h
        simp only [ContinuousLinearMap.comp_id, map_sub, ContinuousLinearMap.sub_comp, sub_self,
          map_zero, ContinuousLinearMap.zero_comp, nsmul_zero, add_zero, add_apply, smul_apply,
          sub_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, nsmul_eq_mul,
          Nat.cast_ofNat, smul_eq_mul, add_right_inj]
        ring)
  rw [hD.fderiv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hc)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hc)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])

/-- An element `p` of `D⁺u(x₀)`, for `u` upper semicontinuous on an open set `Ω ∋ x₀`, is the limit
of derivatives of `C^∞` functions touching `u` strictly from above at points `y → x₀` of `Ω` with
`u y → u x₀`. -/
theorem exists_contDiff_infty_upper_contact (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {x₀ : V} (hx₀ : x₀ ∈ Ω) {p : V →L[ℝ] ℝ} (hp : p ∈ frechetSuperdifferential u x₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ y ∈ Ω, dist y x₀ < δ ∧ |u y - u x₀| < δ ∧ ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ φ y = u y ∧
      (∀ᶠ z in 𝓝[≠] y, u z < φ z) ∧ ‖fderiv ℝ φ y - p‖ < δ := by
  set a := ‖(toEuclidean (E := V) : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))‖
  set η := δ / (4 * (a + 1))
  have hη : 0 < η := by positivity
  obtain ⟨r, hr, hrK⟩ := exists_closedBall_estimates hΩ hu hx₀ hp hη hδ
  obtain ⟨y, hyK, hyr, hmax⟩ := exists_isMaxOn_sub_paraboloid hη hr
    (hu.mono fun z hz ↦ (hrK z hz).1) fun z hz ↦ (hrK z hz).2.1
  obtain ⟨hyΩ, -, hyδ, hyd, hyp⟩ := hrK y hyK
  set c := 2 * η / r
  have hc : 0 ≤ c := by positivity
  set ψ : V → ℝ := fun z ↦ p (z - x₀) + c * ‖toEuclidean z - toEuclidean x₀‖ ^ 2
  have hψ : ContDiff ℝ ∞ ψ := (p.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_const.mul ((toEuclidean.contDiff.sub contDiff_const).norm_sq ℝ))
  have hy₀ : u x₀ + -ψ x₀ ≤ u y + -ψ y :=
    hmax (Euclidean.ball_subset_closedBall (Euclidean.mem_ball_self hr))
  have hψ₀ : ψ x₀ = 0 := by simp [ψ]
  have hψy : p (y - x₀) ≤ ψ y := le_add_of_nonneg_right (by positivity)
  refine ⟨y, hyΩ, hyd, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩,
    fun z ↦ ψ z + ‖toEuclidean z - toEuclidean y‖ ^ 2 + (u y - ψ y),
    (hψ.add ((toEuclidean.contDiff.sub contDiff_const).norm_sq ℝ)).add contDiff_const,
    by simp, eventually_lt_of_isMaxOn (Filter.mem_of_superset (Euclidean.isOpen_ball.mem_nhds
      (Euclidean.mem_ball_iff_norm.2 hyr))
      Euclidean.ball_subset_closedBall) hmax,
    (norm_fderiv_paraboloid_sub_le p hc x₀ y _).trans_lt ?_⟩
  have ha : a + 1 ≠ 0 := by positivity
  have h4 : 4 * η * (a + 1) = δ := by
    simp only [η]
    field_simp
  calc 2 * c * (‖toEuclidean y - toEuclidean x₀‖ * a) ≤ 2 * c * (r * a) := by gcongr
    _ = 4 * η * a := by
        simp only [c]
        field_simp
        ring
    _ < δ := by linarith

/-- A Fréchet subgradient of a lower semicontinuous function is approximated by derivatives of
smooth functions touching strictly from below at nearby points with nearby values. -/
theorem exists_contDiff_infty_lower_contact (hΩ : IsOpen Ω) (hu : LowerSemicontinuousOn u Ω)
    {x₀ : V} (hx₀ : x₀ ∈ Ω) {p : V →L[ℝ] ℝ} (hp : p ∈ frechetSubdifferential u x₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ y ∈ Ω, dist y x₀ < δ ∧ |u y - u x₀| < δ ∧ ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ φ y = u y ∧
      (∀ᶠ z in 𝓝[≠] y, φ z < u z) ∧ ‖fderiv ℝ φ y - p‖ < δ := by
  have hp' : -p ∈ frechetSuperdifferential (fun z ↦ -u z) x₀ := by simpa using hp
  obtain ⟨y, hy, hyd, huy, ψ, hψ, hψy, hlt, hd⟩ :=
    exists_contDiff_infty_upper_contact hΩ hu.neg hx₀ hp' hδ
  refine ⟨y, hy, hyd, ?_, fun z ↦ -ψ z, hψ.neg, by simpa using congrArg Neg.neg hψy,
    hlt.mono fun z hz ↦ neg_lt.1 hz, ?_⟩
  · simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using huy
  · rw [fderiv_fun_neg, show -fderiv ℝ ψ y - p = -(fderiv ℝ ψ y - -p) by abel, norm_neg]
    exact hd

end TauCeti
