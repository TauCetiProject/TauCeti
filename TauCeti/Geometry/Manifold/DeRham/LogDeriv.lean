/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
-- Private: the endpoint-ratio identity of winding numbers, the injectivity of integer
-- multiples of `2πi`, the base points of path components, the values of constant smooth maps and
-- the closed `0`-forms are used only inside proofs.
import TauCeti.Analysis.Complex.WindingNormalization
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Topology.Connected.PathConnected

/-!
# Periods of logarithmic derivatives

The logarithmic derivative `dlog u = u⁻¹ du` of a complex function `u` on a manifold
(`TauCeti.mlogDeriv`, in `TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv`) integrates along
a `C¹` curve avoiding the zeros of `u` to a number whose exponential is the ratio of the endpoint
values,

`exp (∫_γ dlog u) = u (γ b) / u (γ a)`

(`TauCeti.exp_pathIntegral_mlogDeriv`). This is the endpoint-ratio identity for the winding number
of the plane curve `u ∘ γ` about the origin. Hence the periods of `dlog u` lie in `2πiℤ`
(`TauCeti.exists_pathIntegral_mlogDeriv_eq_int_mul`).

Conversely, on a connected manifold a closed `1`-form `φ` whose integrals along smooth loops at a
base point `x₀` lie in `2πiℤ` is the logarithmic derivative of a nowhere-vanishing function `u`
with `u x₀ = 1` (`TauCeti.exists_mlogDeriv_eq_of_forall_pathIntegral_eq_int_mul`). The function is
`u y = exp (∫_γ φ)` along any smooth curve `γ` from `x₀` to `y`. Two such curves give integrals
that differ by a period, so `u` is well defined. Near each point `u` is a constant multiple of
`exp g` for a local primitive `g` of `φ`, so `u` is smooth with `dlog u = φ`. The construction is
the multiplicative form of the line-integral primitive of
`TauCeti.exists_mextDeriv_eq_of_forall_pathIntegral_eq_zero`.

Together with `TauCeti.re_mlogDeriv_apply_eq_zero` and
`TauCeti.norm_eq_of_re_mlogDeriv_apply_eq_zero` (in
`TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv`), imaginary closed `1`-forms with periods
in `2πiℤ` are exactly the logarithmic derivatives of circle-valued functions.

The endpoint-ratio identity extends to continuous paths, integrated through the covering space of
local primitives: `exp (∫_γ dlog u) = u y / u x` for every path class `γ` from `x` to `y`
(`TauCeti.exp_pathClassIntegral_mlogDeriv`). Along a lift of `γ` the primitive differs locally
from a branch of `log u` by an additive constant
(`TauCeti.IsPrimitiveOn.eventually_mul_exp_neg_eq`). Consequently the periods
of `dlog u` on the first singular homology group `H₁(M; ℤ)` lie in `2πiℤ`
(`TauCeti.exists_homologyPeriodHom_mlogDeriv_eq_int_mul`): along each singular `1`-simplex the
integral differs from the change of `log u` by a multiple of `2πi`, and these changes cancel on
cycles. Conversely, with no connectedness assumption, a closed `1`-form whose periods on
`H₁(M; ℤ)` lie in `2πiℤ` is the logarithmic derivative of a nowhere-vanishing function
(`TauCeti.exists_mlogDeriv_eq_of_homologyPeriodHom_eq_int_mul`), built on each path component from
a base point chosen in it.

For the group `C^∞(M, U(1))` of smooth circle-valued maps, the gauge group of a Hermitian line
bundle on `M`, this gives the period homomorphism `C^∞(M, U(1)) → Hom(H₁(M; ℤ), ℤ)`,
`u ↦ (c ↦ (2πi)⁻¹ ∫_c dlog u)` (`TauCeti.circlePeriodHom`). With no connectedness assumption:

* the periods of `u` vanish exactly when `u = exp (i f)` for a smooth real function `f`
  (`TauCeti.circlePeriodHom_eq_one_iff`); so the quotient of `C^∞(M, U(1))` by the subgroup of
  maps with a smooth logarithm embeds into `Hom(H₁(M; ℤ), ℤ)`;
* every smooth closed imaginary `1`-form with periods in `2πiℤ` on `H₁(M; ℤ)` is `dlog u` for a
  smooth circle-valued map `u` (`TauCeti.exists_mlogDeriv_coe_eq`), so the image of the period
  homomorphism consists of the integral period homomorphisms of such forms
  (`TauCeti.mem_range_circlePeriodHom_iff`).

Both constructions work on each path component separately, from a base point chosen in it. On a
connected manifold the kernel of `dlog` itself is the constants
(`TauCeti.mlogDeriv_coe_eq_zero_iff`, in `TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv`).

## Main declarations

* `TauCeti.exp_pathIntegral_mlogDeriv`, `TauCeti.exists_pathIntegral_mlogDeriv_eq_int_mul`: the
  periods of `dlog u` lie in `2πiℤ`.
* `TauCeti.exists_mlogDeriv_eq_of_forall_pathIntegral_eq_int_mul`: a closed `1`-form with periods
  in `2πiℤ` is the logarithmic derivative of a nowhere-vanishing function.
* `TauCeti.exp_pathClassIntegral_mlogDeriv`: the endpoint-ratio identity along continuous paths.
* `TauCeti.exists_homologyPeriodHom_mlogDeriv_eq_int_mul`: the periods of `dlog u` on `H₁(M; ℤ)`
  lie in `2πiℤ`; `TauCeti.exists_mlogDeriv_eq_of_homologyPeriodHom_eq_int_mul` is the converse.
* `TauCeti.circlePeriodHom`: the period homomorphism of smooth circle-valued maps, characterized
  by `ContMDiffMap.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom`.
* `TauCeti.circlePeriodHom_eq_one_iff`, `TauCeti.exists_mlogDeriv_coe_eq`,
  `TauCeti.mem_range_circlePeriodHom_iff`: the kernel and the image of the period homomorphism.
* `ContMDiffMap.homologyPeriodHom_circleLogDeriv`, `TauCeti.exists_circleLogDeriv_eq`: the real
  logarithmic derivatives `-i dlog u` of smooth circle-valued maps are exactly the closed real
  `1`-forms with periods in `2πℤ`.
* `TauCeti.deRhamCohomology.circlePeriodLattice`: the lattice `2π H¹(M; ℤ)` of de Rham classes
  with periods in `2πℤ`, which by `TauCeti.deRhamCohomology.mk_mem_circlePeriodLattice_iff` are
  the classes of the real logarithmic derivatives.
* `TauCeti.circlePeriodHom_const`, `TauCeti.circlePeriodHom_circleExp`: constant maps and the
  maps `exp (i f)` have trivial periods; `ContMDiffMap.eq_zero_of_circleExp_eq_one`: on a
  preconnected manifold, `exp (i f) = 1` forces `f = 0` once `f` vanishes at one point.
* `ContMDiffMap.circleLogDerivClass`: the de Rham class of `-i dlog u`. It turns products into sums
  (`ContMDiffMap.circleLogDerivClass_mul`, `ContMDiffMap.circleLogDerivClass_prod`,
  `ContMDiffMap.circleLogDerivClass_zpow`), vanishes on the maps `exp (i f)`
  (`ContMDiffMap.circleLogDerivClass_circleExp`), and its periods are `2π` times those of `u`
  (`TauCeti.deRhamCohomology.homologyPeriod_circleLogDerivClass`), so it vanishes exactly when the
  periods of `u` do (`ContMDiffMap.circleLogDerivClass_eq_zero_iff`). The classes of `-i dlog u`
  are exactly the lattice `2π H¹(M; ℤ)`
  (`ContMDiffMap.circleLogDerivClass_mem_circlePeriodLattice`,
  `TauCeti.deRhamCohomology.mem_circlePeriodLattice_iff_exists_circleLogDerivClass_eq`).
* `TauCeti.circleLogDerivClassHom`: the action `u ↦ [-i dlog u]` of the gauge group on the first
  de Rham cohomology, with kernel the kernel of the period map
  (`TauCeti.ker_circleLogDerivClassHom`) and image the lattice `2π H¹(M; ℤ)`
  (`TauCeti.range_circleLogDerivClassHom`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section *Conservative
  Covector Fields*.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (the gauge group of
  circle-valued maps and its logarithmic derivatives).
-/
public section

noncomputable section

open Set Filter Complex MeasureTheory
open scoped Manifold ContDiff Topology Real

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Periods -/

/-- **The integral of `dlog u` along a curve exponentiates to the endpoint ratio.** Along a `C¹`
curve `γ` on which the `C¹` function `u` does not vanish,
`exp (∫_γ dlog u) = u (γ b) / u (γ a)`. -/
theorem exp_pathIntegral_mlogDeriv {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 1 u) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hu₀ : ∀ t ∈ uIcc a b, u (γ t) ≠ 0) :
    exp (pathIntegral (mlogDeriv I u) γ a b) = u (γ b) / u (γ a) := by
  have hc : ContDiff ℝ 1 (u ∘ γ) := contMDiff_iff_contDiff.mp (hu.comp hγ)
  have hd (t : ℝ) : HasDerivAt (u ∘ γ)
      (mvfderiv I u (γ t) (Manifold.curveVelocity I γ t)) t :=
    Manifold.hasDerivAt_comp_curve ((hu (γ t)).mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt one_ne_zero))
  -- The line integral is the winding-number integral of the plane curve `u ∘ γ`.
  have hint : pathIntegral (mlogDeriv I u) γ a b =
      ∫ t in a..b, ((u ∘ γ) t - 0)⁻¹ * deriv (u ∘ γ) t := by
    rw [pathIntegral_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mlogDeriv_apply, (hd t).deriv, sub_zero, Function.comp_apply]
  have hcont : ContinuousOn (u ∘ γ) (uIcc a b) := hc.continuous.continuousOn
  have hii := Contour.intervalIntegrable_inv_sub_mul_deriv hcont hu₀
    (hc.continuous_deriv_one.intervalIntegrable a b)
  have hac : AbsolutelyContinuousOnInterval (u ∘ γ) a b :=
    (hc.contDiffOn (s := uIcc a b)).absolutelyContinuousOnInterval
  have he := hac.exp_two_pi_I_mul_windingNumber (z := 0) fun ⟨t, ht, h⟩ ↦ hu₀ t ht h
  rw [Contour.windingNumber_eq_integral_of_avoidance hcont hu₀ hii, ← mul_assoc,
    mul_inv_cancel₀ two_pi_I_ne_zero, one_mul] at he
  rw [hint, he, sub_zero, sub_zero, Function.comp_apply, Function.comp_apply]

/-- **The periods of `dlog u` lie in `2πiℤ`.** The integral of the logarithmic derivative of a
`C¹` function `u` around a closed `C¹` curve on which `u` does not vanish is an integer multiple
of `2πi`. -/
theorem exists_pathIntegral_mlogDeriv_eq_int_mul {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 1 u)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hu₀ : ∀ t ∈ uIcc a b, u (γ t) ≠ 0)
    (hab : γ a = γ b) : ∃ n : ℤ, pathIntegral (mlogDeriv I u) γ a b = n * (2 * π * Complex.I) := by
  rw [← exp_eq_one_iff, exp_pathIntegral_mlogDeriv hu hγ hu₀, hab,
    div_self (hu₀ b right_mem_uIcc)]

/-! ### Closed forms with periods in `2πiℤ` -/

/-- If near each point `x` the function `exp ∘ f` is a constant multiple of `exp g` for a function
`g` that is `C^r` at `x` with `dg = φ` at `x` (`1 ≤ r`), then `exp ∘ f` is `C^r` with logarithmic
derivative `φ`. -/
private theorem contMDiff_exp_comp_and_mlogDeriv_eq {r : ℕ∞} (hr : 1 ≤ r)
    {φ : RoughForm I M ℂ 1} {f : M → ℂ}
    (h : ∀ x, ∃ g : M → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) r g x ∧
      (∀ᶠ y in 𝓝 x, exp (f y) = exp (f x - g x) * exp (g y)) ∧
      mextDeriv (RoughForm.ofFunction I g) x = φ x) :
    ContMDiff I 𝓘(ℝ, ℂ) r (fun y ↦ exp (f y)) ∧ mlogDeriv I (fun y ↦ exp (f y)) = φ := by
  refine ⟨fun x ↦ ?_, funext fun x ↦ ?_⟩
  · obtain ⟨g, hg, hfg, -⟩ := h x
    exact ((contDiff_const.mul Complex.contDiff_exp).contDiffAt.comp_contMDiffAt hg)
      |>.congr_of_eventuallyEq hfg
  · obtain ⟨g, hg, hfg, hdg⟩ := h x
    rw [mlogDeriv_eq_of_eventuallyEq_mul_exp (exp_ne_zero _)
      ((hg.of_le (by exact_mod_cast hr)).mdifferentiableAt one_ne_zero) hfg, hdg]

/-- If the integrals of `φ` along smooth loops at `x₀` lie in `2πiℤ`, then two smooth curves from
`x₀` to `y`, constant on `(-∞, 0]` and on `[1, ∞)`, have line integrals with the same
exponential. -/
private theorem exp_pathIntegral_eq_of_forall_pathIntegral_eq_int_mul [IsManifold I 1 M]
    {φ : RoughForm I M ℂ 1} (hφ : IsSmoothForm I 0 φ) {x₀ y : M}
    (h : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → γ 0 = x₀ → γ 1 = x₀ →
      ∃ n : ℤ, pathIntegral φ γ 0 1 = n * (2 * π * Complex.I))
    {γ γ' : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ₀ : ∀ t ≤ 0, γ t = x₀)
    (hγ₁ : ∀ t, 1 ≤ t → γ t = y) (hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ')
    (hγ'₀ : ∀ t ≤ 0, γ' t = x₀) (hγ'₁ : ∀ t, 1 ≤ t → γ' t = y) :
    exp (pathIntegral φ γ 0 1) = exp (pathIntegral φ γ' 0 1) := by
  obtain ⟨ℓ, hℓ, hℓ₀, hℓ₁, hℓφ⟩ :=
    exists_contMDiff_loop_pathIntegral_eq_sub hφ hγ hγ₀ hγ₁ hγ' hγ'₀ hγ'₁
  obtain ⟨n, hn⟩ := h ℓ hℓ hℓ₀ hℓ₁
  exact exp_eq_exp_iff_exists_int.mpr ⟨n, by rw [← hn, hℓφ]; ring⟩

/-- **Closed forms with periods in `2πiℤ` are logarithmic derivatives.** On a connected manifold,
a closed `C^r` complex `1`-form `φ` (`1 ≤ r`) whose integral along every smooth loop at a base
point `x₀` is an integer multiple of `2πi` is the logarithmic derivative of a nowhere-vanishing
`C^r` function `u` with `u x₀ = 1`. The function is `u y = exp (∫_γ φ)` along smooth curves `γ`
from `x₀` to `y`. -/
theorem exists_mlogDeriv_eq_of_forall_pathIntegral_eq_int_mul [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] [PreconnectedSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    {φ : RoughForm I M ℂ 1} (hφ : IsSmoothForm I r φ) (hclosed : mextDeriv φ = 0) (x₀ : M)
    (h : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → γ 0 = x₀ → γ 1 = x₀ →
      ∃ n : ℤ, pathIntegral φ γ 0 1 = n * (2 * π * Complex.I)) :
    ∃ u : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) r u ∧ (∀ x, u x ≠ 0) ∧ u x₀ = 1 ∧ mlogDeriv I u = φ := by
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by simp)
  -- The exponent `f` is the integral along chosen smooth curves from `x₀`.
  choose γ hγ hγ₀ hγ₁ using fun y : M ↦ exists_contMDiff_curve (I := I) (n := ⊤) x₀ y
  set f : M → ℂ := fun y ↦ pathIntegral φ (γ y) 0 1 with hf_def
  -- Near each point `x`, `exp ∘ f` is a constant multiple of `exp g` for a local primitive `g`.
  have hloc (x : M) : ∃ g : M → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) r g x ∧
      (∀ᶠ y in 𝓝 x, exp (f y) = exp (f x - g x) * exp (g y)) ∧
      mextDeriv (RoughForm.ofFunction I g) x = φ x := by
    obtain ⟨g, hg, hdg, hδ⟩ := exists_local_primitive_pathIntegral_eq_add_sub hr hφ
      (Eventually.of_forall fun y ↦ congrFun hclosed y) (hγ x) (hγ₀ x) (hγ₁ x)
    refine ⟨g, hg, ?_, hdg⟩
    filter_upwards [hδ] with y ⟨δ, hδ, hδ₀, hδ₁, hδφ⟩
    rw [hf_def, exp_pathIntegral_eq_of_forall_pathIntegral_eq_int_mul hφ₀ h (hγ y) (hγ₀ y)
      (hγ₁ y) hδ hδ₀ hδ₁, hδφ, ← exp_add]
    congr 1
    ring
  obtain ⟨hu, hdu⟩ := contMDiff_exp_comp_and_mlogDeriv_eq hr hloc
  refine ⟨fun y ↦ exp (f y), hu, fun x ↦ exp_ne_zero _, ?_, hdu⟩
  obtain ⟨n, hn⟩ := h _ (hγ x₀) (hγ₀ x₀ 0 le_rfl) (hγ₁ x₀ 1 le_rfl)
  exact exp_eq_one_iff.mpr ⟨n, hn⟩

/-! ### Integrals of `dlog u` along continuous paths -/

section PathClass

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- **The integral of `dlog u` along a path exponentiates to the endpoint ratio.** For a
nowhere-vanishing `C²` function `u` and a homotopy class `γ` of continuous paths from `x` to `y`,
`exp (∫_γ dlog u) = u y / u x`. -/
theorem exp_pathClassIntegral_mlogDeriv {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u)
    (hu₀ : ∀ x, u x ≠ 0) {x y : M} (γ : Path.Homotopic.Quotient x y) :
    exp (pathClassIntegral (mlogDeriv I u) γ) = u y / u x := by
  induction γ with | mk γ =>
  have hφ : IsSmoothForm I 1 (mlogDeriv I u) := isSmoothForm_mlogDeriv hu hu₀
  have hclosed : mextDeriv (mlogDeriv I u) = 0 := mextDeriv_mlogDeriv hu hu₀
  have hp := PrimitiveSpace.isCoveringMap_proj (r := 1) le_rfl hφ hclosed
  have he : γ 0 = PrimitiveSpace.proj _ (PrimitiveSpace.graph (mlogDeriv I u) 0 x) :=
    γ.source.trans (PrimitiveSpace.proj_graph x).symm
  set Γ := hp.liftPath γ.toContinuousMap _ he
  have hΓ (t : unitInterval) : PrimitiveSpace.proj _ (Γ t) = γ t :=
    congrFun (hp.liftPath_lifts γ.toContinuousMap _ he) t
  -- Along the lift, `u exp (-value)` is locally constant: the value runs along primitives.
  set w : unitInterval → ℂ := fun t ↦ u (γ t) * exp (-PrimitiveSpace.value _ (Γ t))
  have hw : IsLocallyConstant w := (IsLocallyConstant.iff_eventually_eq w).mpr fun t₀ ↦ by
    obtain ⟨g, -, U, hxU, hgU, c, hc⟩ :=
      PrimitiveSpace.exists_isPrimitiveOn_eventually_value_eq le_rfl hφ hclosed
        Γ.continuous.continuousAt (t := t₀)
    rw [hΓ] at hxU
    have hloc := hgU.eventually_mul_exp_neg_eq (hu.mdifferentiable (by norm_num)).mdifferentiableOn
      (fun y _ ↦ hu₀ y) hxU
    filter_upwards [hc, γ.continuous.continuousAt.preimage_mem_nhds hloc] with s hs hs'
    obtain ⟨-, hc₀⟩ := hc.self_of_nhds
    simp only [w, hs.2, hc₀, hΓ, neg_add, exp_add, ← mul_assoc]
    exact congrArg (· * exp (-c)) hs'
  have h := hw.apply_eq_of_preconnectedSpace 1 0
  simp only [w, γ.source, γ.target, Γ, hp.liftPath_zero, PrimitiveSpace.value_graph,
    Pi.zero_apply, neg_zero, exp_zero, mul_one] at h
  rw [pathClassIntegral_mk_eq_sub hφ hclosed Γ.continuous hΓ, hp.liftPath_zero,
    PrimitiveSpace.value_graph, eq_div_iff (hu₀ x), ← h]
  simp only [Γ, Pi.zero_apply, sub_zero, exp_neg]
  field_simp

end PathClass

end TauCeti

namespace TauCeti

open CategoryTheory TauCeti.HurewiczOne TauCeti.TopCat
open scoped Simplicial

attribute [local instance] finrank_real_complex_fact'

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-! ### Periods on singular homology -/

/-- **The periods of `dlog u` on `H₁(M; ℤ)` lie in `2πiℤ`.** For a nowhere-vanishing `C²`
function `u`, the integral of `dlog u` over every singular `1`-cycle is an integer multiple of
`2πi`. -/
theorem exists_homologyPeriodHom_mlogDeriv_eq_int_mul {u : M → ℂ}
    (hu : ContMDiff I 𝓘(ℝ, ℂ) 2 u) (hu₀ : ∀ x, u x ≠ 0)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    ∃ n : ℤ, homologyPeriodHom (mlogDeriv I u) c = n * (2 * π * Complex.I) := by
  -- Along a singular `1`-simplex the integral differs from the change of `log u` by such a
  -- multiple, and the changes of `log u` cancel on cycles.
  have hs (s : (_root_.TopCat.toSSet.obj (.of M)) _⦋1⦌) : ∃ n : ℤ,
      pathClassIntegral (mlogDeriv I u) (.mk (path₁ s)) =
        log (u (target₁ s)) - log (u (source₁ s)) + n * (2 * π * Complex.I) := by
    rw [← exp_eq_exp_iff_exists_int, exp_pathClassIntegral_mlogDeriv hu hu₀, exp_sub,
      exp_log (hu₀ _), exp_log (hu₀ _)]
  choose N hN using hs
  have hL : chainsDesc (fun s ↦ pathClassIntegral (mlogDeriv I u) (.mk (path₁ s))) =
      LinearMap.toSpanSingleton ℤ ℂ (2 * π * Complex.I) ∘ₗ chainsDesc N +
        chainsDesc (fun v ↦ log (u (_root_.TopCat.toSSetObj₀Equiv v))) ∘ₗ
          (((singularChains ℤ).obj (.of M)).d 1 0).hom :=
    singularChains_linearMap_ext fun s ↦ by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        singularChains_d_simplexChain (n := 0), Fin.sum_univ_two]
      simp only [map_add, map_zsmul, chainsDesc_simplexChain_one]
      rw [toSSetObj₀Equiv_δ_zero, toSSetObj₀Equiv_δ_one, hN]
      simp only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        Nat.mod_succ, pow_zero, pow_one, one_smul, neg_smul]
      ring
  obtain ⟨z, rfl⟩ := (H₁AddEquivHomology ℤ (.of M)).surjective.comp H₁.mk_surjective c
  refine ⟨chainsDesc N (z : ((singularChains ℤ).obj (.of M)).X 1), ?_⟩
  rw [Function.comp_apply, homologyPeriodHom_H₁AddEquivHomology_mk, hL]
  simp [mem_cycles₁_iff.1 z.property, zsmul_eq_mul]

/-! ### Periods of smooth circle-valued maps -/

/-- The integers `n(c)` with `∫_c dlog u = 2πi n(c)`, for a smooth circle-valued map `u`. -/
private def circlePeriod (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ((singularChains ℤ).obj (.of M)).homology 1 → ℤ := fun c ↦
  (exists_homologyPeriodHom_mlogDeriv_eq_int_mul (u.contMDiff_coe_circle.of_le (by simp))
    (fun x ↦ Circle.coe_ne_zero (u x)) c).choose

/-- The defining property of `circlePeriod`. -/
private theorem homologyPeriodHom_mlogDeriv_eq_circlePeriod (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriodHom (mlogDeriv I fun x ↦ (u x : ℂ)) c = circlePeriod u c * (2 * π * Complex.I) :=
  (exists_homologyPeriodHom_mlogDeriv_eq_int_mul (u.contMDiff_coe_circle.of_le (by simp))
    (fun x ↦ Circle.coe_ne_zero (u x)) c).choose_spec

variable (I M) in
/-- The **periods of smooth circle-valued maps**: for a smooth map `u : M → U(1)`, the integral of
`dlog u` over a singular `1`-cycle is `2πi` times an integer, and these integers form a
homomorphism `H₁(M; ℤ) → ℤ`. Taking them is a homomorphism from the group of smooth circle-valued
maps, the gauge group of a Hermitian line bundle, to `Hom(H₁(M; ℤ), ℤ)`, since `dlog` turns
products into sums. -/
def circlePeriodHom :
    C^∞⟮I, M; 𝓡 1, Circle⟯ →* Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)
    where
  toFun u := .ofAdd
    { toFun := circlePeriod u
      map_zero' := Complex.intCast_mul_two_pi_I_injective <| by
        simp only [← homologyPeriodHom_mlogDeriv_eq_circlePeriod, map_zero, Int.cast_zero,
          zero_mul]
      map_add' c c' := Complex.intCast_mul_two_pi_I_injective <| by
        simp only [Int.cast_add, add_mul, ← homologyPeriodHom_mlogDeriv_eq_circlePeriod,
          map_add] }
  map_one' := by
    refine congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun c ↦ ?_)
    refine Complex.intCast_mul_two_pi_I_injective ?_
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply, Int.cast_zero,
      zero_mul, ← homologyPeriodHom_mlogDeriv_eq_circlePeriod, ContMDiffMap.coe_one, Pi.one_apply,
      Circle.coe_one, mlogDeriv_const, homologyPeriodHom_zero]
  map_mul' u v := by
    refine congrArg Multiplicative.ofAdd (AddMonoidHom.ext fun c ↦ ?_)
    refine Complex.intCast_mul_two_pi_I_injective ?_
    have hs (w : C^∞⟮I, M; 𝓡 1, Circle⟯) : IsSmoothForm I 1 (mlogDeriv I fun x ↦ (w x : ℂ)) :=
      w.isSmoothForm_mlogDeriv_coe.of_le (by simp)
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAdd_ofAdd,
      AddMonoidHom.add_apply, Int.cast_add, add_mul,
      ← homologyPeriodHom_mlogDeriv_eq_circlePeriod, ContMDiffMap.mlogDeriv_coe_mul,
      homologyPeriodHom_add (hs u) u.mextDeriv_mlogDeriv_coe (hs v) v.mextDeriv_mlogDeriv_coe]

/-- **The periods of `dlog u`.** The integral of `dlog u` over a singular `1`-cycle `c` is `2πi`
times the period of the smooth circle-valued map `u` on `c`. -/
theorem _root_.ContMDiffMap.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom
    (u : C^∞⟮I, M; 𝓡 1, Circle⟯) (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriodHom (mlogDeriv I fun x ↦ (u x : ℂ)) c =
      (Multiplicative.toAdd (circlePeriodHom I M u) c : ℂ) * (2 * π * Complex.I) :=
  homologyPeriodHom_mlogDeriv_eq_circlePeriod u c

/-- A smooth circle-valued map `u` with `u = exp g` has vanishing periods: `dlog u = dg` is
exact. -/
private theorem homologyPeriodHom_mlogDeriv_eq_zero_of_eq_exp {u : C^∞⟮I, M; 𝓡 1, Circle⟯}
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) 2 g) (hug : ∀ x, (u x : ℂ) = exp (g x)) :
    homologyPeriodHom (mlogDeriv I fun x ↦ (u x : ℂ)) = 0 := by
  have hψ : IsSmoothForm I 2 (RoughForm.ofFunction I g) := isSmoothForm_ofFunction_iff.mpr hg
  have hdlog : mlogDeriv I (fun x ↦ (u x : ℂ)) = mextDeriv (RoughForm.ofFunction I g) := by
    funext x
    rw [funext hug]
    exact mlogDeriv_exp ((hg x).mdifferentiableAt (by simp))
  rw [hdlog]
  exact homologyPeriodHom_mextDeriv hψ

/-- A smooth circle-valued map whose `dlog` has vanishing periods is `exp (i f)` for a smooth real
function `f`. -/
private theorem exists_eq_circleExp_of_homologyPeriodHom_eq_zero
    {u : C^∞⟮I, M; 𝓡 1, Circle⟯} (h : homologyPeriodHom (mlogDeriv I fun x ↦ (u x : ℂ)) = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, u x = Circle.exp (f x) := by
  have hu := u.contMDiff_coe_circle
  have hu₀ (x : M) : (u x : ℂ) ≠ 0 := Circle.coe_ne_zero (u x)
  -- Vanishing periods make `dlog u` exact: `dlog u = dg`.
  obtain ⟨ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_of_homologyPeriodHom_eq_zero (r := ⊤) le_top
    u.isSmoothForm_mlogDeriv_coe u.mextDeriv_mlogDeriv_coe h
  rw [RoughForm.eq_ofFunction ψ] at hψ hdψ
  set g : M → ℂ := fun x ↦ ψ x 0
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g := isSmoothForm_ofFunction_iff.mp hψ
  have hgU : IsPrimitiveOn (mlogDeriv I fun x ↦ (u x : ℂ)) g univ :=
    ⟨isOpen_univ, (hg.mdifferentiable (by simp)).mdifferentiableOn, fun y _ ↦ congrFun hdψ y⟩
  -- Hence `u exp (-g)` is locally constant, and so is its logarithm `a`: `u = exp (a + g)`.
  have hconst : IsLocallyConstant fun x ↦ (u x : ℂ) * exp (-g x) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
      hgU.eventually_mul_exp_neg_eq (hu.mdifferentiable (by simp)).mdifferentiableOn
        (fun y _ ↦ hu₀ y) (mem_univ x)
  set a : M → ℂ := fun x ↦ log ((u x : ℂ) * exp (-g x))
  have ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a := (hconst.comp log).contMDiff
  have hexp (x : M) : (u x : ℂ) = exp (a x + g x) := by
    simp [a, exp_add, exp_neg, exp_log, hu₀ x]
  -- The exponent is imaginary because `u` has modulus one.
  have hre (x : M) : (a x + g x).re = 0 := by
    have h1 := congrArg norm (hexp x)
    rw [Circle.norm_coe, norm_exp] at h1
    exact (Real.exp_eq_one_iff _).mp h1.symm
  refine ⟨fun x ↦ (a x + g x).im, imCLM.contDiff.contMDiff.comp (ha.add hg),
    fun x ↦ Circle.ext ?_⟩
  rw [Circle.coe_exp, hexp x]
  congr 1
  apply Complex.ext <;> simp [hre x]

/-- **The kernel of the period map consists of the maps admitting a smooth logarithm.** A smooth
circle-valued map has vanishing periods exactly when it is `exp (i f)` for a smooth real function
`f`. -/
theorem circlePeriodHom_eq_one_iff {u : C^∞⟮I, M; 𝓡 1, Circle⟯} :
    circlePeriodHom I M u = 1 ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, u x = Circle.exp (f x) := by
  have hper : circlePeriodHom I M u = 1 ↔
      homologyPeriodHom (mlogDeriv I fun x ↦ (u x : ℂ)) = 0 := by
    rw [← toAdd_eq_zero]
    refine ⟨fun h ↦ AddMonoidHom.ext fun c ↦ ?_, fun h ↦ AddMonoidHom.ext fun c ↦ ?_⟩
    · rw [u.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom, h]
      simp
    · refine Complex.intCast_mul_two_pi_I_injective ?_
      simpa [h] using (u.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom c).symm
  rw [hper]
  refine ⟨exists_eq_circleExp_of_homologyPeriodHom_eq_zero, fun ⟨f, hf, huf⟩ ↦ ?_⟩
  have hg : ContMDiff I 𝓘(ℝ, ℂ) 2 fun x ↦ (f x : ℂ) * Complex.I :=
    (ofRealCLM.contDiff.mul contDiff_const).contMDiff.comp (hf.of_le (by simp))
  exact homologyPeriodHom_mlogDeriv_eq_zero_of_eq_exp hg fun x ↦ by rw [huf x, Circle.coe_exp]

/-- A constant circle-valued map has trivial periods. -/
@[simp]
theorem circlePeriodHom_const (z : Circle) :
    circlePeriodHom I M (ContMDiffMap.const z) = 1 :=
  circlePeriodHom_eq_one_iff.mpr
    ⟨fun _ ↦ Complex.arg z, contMDiff_const, fun x ↦ by
      rw [ContMDiffMap.const_apply, Circle.exp_arg]⟩

/-- The map `exp (i f)` of a smooth real function `f` has trivial periods. -/
@[simp]
theorem circlePeriodHom_circleExp (f : C^∞⟮I, M; ℝ⟯) : circlePeriodHom I M f.circleExp = 1 :=
  circlePeriodHom_eq_one_iff.mpr ⟨f, f.contMDiff, f.circleExp_apply⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- On a preconnected manifold, `exp (i f) = 1` for a smooth real function `f` vanishing at one
point only when `f = 0`: the function `f` takes values in `2πℤ`, so it is locally constant. -/
theorem _root_.ContMDiffMap.eq_zero_of_circleExp_eq_one [PreconnectedSpace M] {f : C^∞⟮I, M; ℝ⟯}
    (hf : f.circleExp = 1) {x₀ : M} (hx₀ : f x₀ = 0) : f = 0 := by
  have hd := congrArg ContMDiffMap.circleLogDeriv hf
  rw [ContMDiffMap.circleLogDeriv_circleExp, ContMDiffMap.circleLogDeriv_one,
    ← mem_closedForms_iff_mextDerivₗ_eq_zero, mem_closedForms_zero_iff] at hd
  simp only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at hd
  ext x
  rw [hd.apply_eq_of_preconnectedSpace x x₀, hx₀, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- **Closed forms with periods in `2πiℤ` on singular homology are logarithmic derivatives.** A
closed `C^r` complex `1`-form `φ` (`1 ≤ r`) whose integrals over singular `1`-cycles lie in `2πiℤ`
is the logarithmic derivative of a nowhere-vanishing `C^r` function `u` taking the value `1` in
each path component. The function is `u y = exp (∫_γ φ)` along a path `γ` to `y` from a base
point chosen in the path component of `y`. -/
theorem exists_mlogDeriv_eq_of_homologyPeriodHom_eq_int_mul {r : ℕ∞} (hr : 1 ≤ r)
    {φ : RoughForm I M ℂ 1} (hφ : IsSmoothForm I r φ) (hclosed : mextDeriv φ = 0)
    (hper : ∀ c, ∃ n : ℤ, homologyPeriodHom φ c = n * (2 * π * Complex.I)) :
    ∃ u : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) r u ∧ (∀ x, u x ≠ 0) ∧ (∀ x, ∃ y, Joined y x ∧ u y = 1) ∧
      mlogDeriv I u = φ := by
  have hφ₁ : IsSmoothForm I 1 φ := hφ.of_le (by exact_mod_cast hr)
  -- Paths with the same endpoints have the same exponentiated integral: they differ by a period.
  have hpath {a a' y : M} (e : a = a') (p : Path a y) (q : Path a' y) :
      exp (pathClassIntegral φ (.mk p)) = exp (pathClassIntegral φ (.mk q)) := by
    subst e
    obtain ⟨n, hn⟩ :=
      hper (H₁AddEquivHomology ℤ (.of M) (loopClass ℤ (X := .of M) (p.trans q.symm)))
    rw [homologyPeriodHom_loopClass, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, pathClassIntegral_trans, pathClassIntegral_symm] at hn
    exact exp_eq_exp_iff_exists_int.mpr ⟨n, by rw [← hn]; ring⟩
  obtain ⟨b, hb, hbj⟩ := exists_pathComponent_representative (X := M)
  set f : M → ℂ := fun y ↦ pathClassIntegral φ (.mk (hb y).somePath)
  -- Near each point `x`, `exp ∘ f` is a constant multiple of `exp g` for a local primitive `g`.
  have hloc (x : M) : ∃ g : M → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) r g x ∧
      (∀ᶠ y in 𝓝 x, exp (f y) = exp (f x - g x) * exp (g y)) ∧
      mextDeriv (RoughForm.ofFunction I g) x = φ x := by
    obtain ⟨g, hg, U, hxU, hgU⟩ := exists_contMDiff_isPrimitiveOn hr hφ hclosed x
    refine ⟨g, hg x, ?_, hgU.mextDeriv_eq x hxU⟩
    filter_upwards [hgU.eventually_exists_path_pathClassIntegral_eq_sub hφ₁ hclosed hxU]
      with y ⟨γ, hγ⟩
    rw [hpath (hbj ⟨γ⟩).symm (hb y).somePath ((hb x).somePath.trans γ),
      Path.Homotopic.Quotient.mk_trans, pathClassIntegral_trans, hγ, ← exp_add]
    congr 1
    ring
  obtain ⟨hu, hdu⟩ := contMDiff_exp_comp_and_mlogDeriv_eq hr hloc
  refine ⟨fun y ↦ exp (f y), hu, fun x ↦ exp_ne_zero _, fun x ↦ ⟨b x, hb x, ?_⟩, hdu⟩
  beta_reduce
  rw [hpath (hbj (hb x)) _ (Path.refl (b x)), Path.Homotopic.Quotient.mk_refl,
    pathClassIntegral_refl, exp_zero]

/-- **Closed imaginary forms with periods in `2πiℤ` are logarithmic derivatives of circle-valued
maps.** A smooth closed imaginary `1`-form whose integrals over singular `1`-cycles lie in `2πiℤ`
is `dlog u` for a smooth map `u : M → U(1)`. -/
theorem exists_mlogDeriv_coe_eq {φ : RoughForm I M ℂ 1}
    (hφ : IsSmoothForm I ∞ φ) (hclosed : mextDeriv φ = 0) (hre : ∀ x v, (φ x v).re = 0)
    (hper : ∀ c, ∃ n : ℤ, homologyPeriodHom φ c = n * (2 * π * Complex.I)) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, mlogDeriv I (fun x ↦ (u x : ℂ)) = φ := by
  obtain ⟨u, hu, -, h1, hdu⟩ :=
    exists_mlogDeriv_eq_of_homologyPeriodHom_eq_int_mul (r := ⊤) le_top hφ hclosed hper
  -- The modulus is locally constant and equal to `1` somewhere in each path component.
  have hc := isLocallyConstant_norm_of_re_mlogDeriv_apply_eq_zero (hu.mdifferentiable (by simp))
    (hdu ▸ hre)
  have hnorm (x : M) : u x ∈ Metric.sphere (0 : ℂ) 1 := by
    obtain ⟨y, ⟨γ⟩, hy⟩ := h1 x
    rw [mem_sphere_zero_iff_norm, ← hc.apply_eq_of_isPreconnected
      (isConnected_range γ.continuous).isPreconnected ⟨0, γ.source⟩ ⟨1, γ.target⟩, hy, norm_one]
  exact ⟨⟨fun x ↦ ⟨u x, hnorm x⟩, hu.codRestrict_sphere hnorm⟩, hdu⟩

/-- **The image of the period map.** A homomorphism `n : H₁(M; ℤ) → ℤ` is the period of a
smooth circle-valued map exactly when `2πi n` is the period homomorphism of a smooth closed
imaginary `1`-form. -/
theorem mem_range_circlePeriodHom_iff
    {n : Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)} :
    n ∈ (circlePeriodHom I M).range ↔ ∃ φ : RoughForm I M ℂ 1, IsSmoothForm I ∞ φ ∧
      mextDeriv φ = 0 ∧ (∀ x v, (φ x v).re = 0) ∧
      ∀ c, homologyPeriodHom φ c = (Multiplicative.toAdd n c : ℂ) * (2 * π * Complex.I) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨φ, hφ, hclosed, hre, hper⟩ ↦ ?_⟩
  · refine ⟨_, u.isSmoothForm_mlogDeriv_coe, u.mextDeriv_mlogDeriv_coe,
      fun x v ↦ re_mlogDeriv_apply_eq_zero ((u.contMDiff_coe_circle x).mdifferentiableAt (by simp))
        (Eventually.of_forall fun y ↦ Circle.norm_coe (u y)) v, fun c ↦ ?_⟩
    rw [u.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom, hu]
  · obtain ⟨u, hu⟩ := exists_mlogDeriv_coe_eq hφ hclosed hre fun c ↦ ⟨_, hper c⟩
    refine ⟨u, Multiplicative.toAdd.injective ?_⟩
    refine AddMonoidHom.ext fun c ↦ Complex.intCast_mul_two_pi_I_injective ?_
    simp only [← ContMDiffMap.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom, hu, hper]

/-- **The periods of the real logarithmic derivative.** The integral of `circleLogDeriv u` over a
singular `1`-cycle `c` is `2π` times the period of the smooth circle-valued map `u` on `c`. -/
theorem _root_.ContMDiffMap.homologyPeriodHom_circleLogDeriv (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriodHom (u.circleLogDeriv : RoughForm I M ℝ 1) c =
      Multiplicative.toAdd (circlePeriodHom I M u) c * (2 * π) := by
  rw [u.coe_circleLogDeriv, homologyPeriodHom_mapCoeff _
    (u.isSmoothForm_mlogDeriv_coe.of_le (by simp)) u.mextDeriv_mlogDeriv_coe,
    AddMonoidHom.comp_apply, u.homologyPeriodHom_mlogDeriv_eq_circlePeriodHom]
  simp

/-- **Closed real forms with periods in `2πℤ` are real logarithmic derivatives.** A smooth closed
real `1`-form whose integrals over singular `1`-cycles lie in `2πℤ` is `circleLogDeriv u` for a
smooth map `u : M → U(1)`. -/
theorem exists_circleLogDeriv_eq {φ : SmoothForm I M ℝ 1} (hclosed : mextDeriv φ.val = 0)
    (hper : ∀ c, ∃ n : ℤ, homologyPeriodHom φ.val c = n * (2 * π)) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, u.circleLogDeriv = φ := by
  -- `i φ` is a closed imaginary form with periods in `2πiℤ`, hence `dlog u` for some `u`.
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hφ₁ : IsSmoothForm I 1 φ.val := φ.isSmoothForm.of_le (by simp)
  obtain ⟨u, hu⟩ := exists_mlogDeriv_coe_eq (φ := RoughForm.mapCoeff L φ.val)
    (φ.isSmoothForm.mapCoeff L)
    (by rw [mextDeriv_mapCoeff L hφ₁, hclosed, RoughForm.mapCoeff_zero])
    (fun x v ↦ by simp [L])
    fun c ↦ by
      obtain ⟨n, hn⟩ := hper c
      refine ⟨n, ?_⟩
      rw [homologyPeriodHom_mapCoeff L hφ₁ hclosed, AddMonoidHom.comp_apply,
        AddMonoidHom.coe_ofClass, hn]
      simp only [L, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      push_cast
      ring
  refine ⟨u, Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)⟩
  rw [u.circleLogDeriv_apply, hu]
  simp [L]

namespace deRhamCohomology

variable (I M) in
/-- The lattice `2π H¹(M; ℤ)` in the first de Rham cohomology: the classes whose periods on every
singular `1`-cycle lie in `2πℤ`. -/
def circlePeriodLattice : AddSubgroup (deRhamCohomology I M 1) where
  carrier := {c | ∀ z, ∃ n : ℤ, homologyPeriod c z = n * (2 * π)}
  add_mem' {c d} hc hd z := by
    obtain ⟨m, hm⟩ := hc z
    obtain ⟨n, hn⟩ := hd z
    exact ⟨m + n, by rw [map_add, AddMonoidHom.add_apply, hm, hn]; push_cast; ring⟩
  zero_mem' z := ⟨0, by simp⟩
  neg_mem' {c} hc z := by
    obtain ⟨n, hn⟩ := hc z
    exact ⟨-n, by rw [map_neg, AddMonoidHom.neg_apply, hn]; push_cast; ring⟩

@[simp]
theorem mem_circlePeriodLattice_iff {c : deRhamCohomology I M 1} :
    c ∈ circlePeriodLattice I M ↔ ∀ z, ∃ n : ℤ, homologyPeriod c z = n * (2 * π) :=
  Iff.rfl

/-- **The lattice `2π H¹(M; ℤ)` consists of the classes of real logarithmic derivatives.** The de
Rham class of a closed `1`-form lies in `2π H¹(M; ℤ)` exactly when the form is the real
logarithmic derivative of a smooth circle-valued map. -/
theorem mk_mem_circlePeriodLattice_iff {a : closedForms I M 1} :
    mk I 1 a ∈ circlePeriodLattice I M ↔
      ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, u.circleLogDeriv = a.val := by
  rw [mem_circlePeriodLattice_iff, homologyPeriod_mk]
  refine ⟨fun h ↦ exists_circleLogDeriv_eq ((mem_closedForms I a.val).mp a.property) h,
    fun ⟨u, hu⟩ z ↦ ⟨_, hu ▸ u.homologyPeriodHom_circleLogDeriv z⟩⟩

/-! ### The classes of the real logarithmic derivatives -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The **class of the real logarithmic derivative** `-i dlog u` of a smooth circle-valued map, in
the first de Rham cohomology. A gauge transformation `u` changes the closed part of a connection
form `i b` on a Hermitian line bundle by a multiple of `-i dlog u`, so its harmonic part by a
multiple of this class. -/
def _root_.ContMDiffMap.circleLogDerivClass (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    deRhamCohomology I M 1 :=
  mk I 1 ⟨u.circleLogDeriv, (mem_closedForms I _).mpr u.mextDeriv_circleLogDeriv⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog u` is the de Rham class of the closed form `-i dlog u`. -/
theorem _root_.ContMDiffMap.circleLogDerivClass_def (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    u.circleLogDerivClass =
      mk I 1 ⟨u.circleLogDeriv, (mem_closedForms I _).mpr u.mextDeriv_circleLogDeriv⟩ := by
  rw [ContMDiffMap.circleLogDerivClass]

/-- The periods of the class of `-i dlog u` are `2π` times the periods of `u`. -/
@[simp]
theorem homologyPeriod_circleLogDerivClass (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriod u.circleLogDerivClass c = (circlePeriodHom I M u).toAdd c * (2 * π) := by
  rw [ContMDiffMap.circleLogDerivClass_def, homologyPeriod_mk,
    u.homologyPeriodHom_circleLogDeriv]

/-- The class of `-i dlog u` vanishes exactly when `u` has trivial periods. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_eq_zero_iff {u : C^∞⟮I, M; 𝓡 1, Circle⟯} :
    u.circleLogDerivClass = 0 ↔ circlePeriodHom I M u = 1 := by
  rw [← homologyPeriod_injective.eq_iff, map_zero, ← toAdd_eq_zero, AddMonoidHom.ext_iff,
    AddMonoidHom.ext_iff]
  simp [Real.pi_ne_zero]

/-- The class of `-i dlog u` lies in the lattice `2π H¹(M; ℤ)`. -/
theorem _root_.ContMDiffMap.circleLogDerivClass_mem_circlePeriodLattice
    (u : C^∞⟮I, M; 𝓡 1, Circle⟯) : u.circleLogDerivClass ∈ circlePeriodLattice I M := by
  rw [ContMDiffMap.circleLogDerivClass_def, mk_mem_circlePeriodLattice_iff]
  exact ⟨u, rfl⟩

/-- **The lattice `2π H¹(M; ℤ)` consists of the classes of `-i dlog u`.** A class lies in the
lattice exactly when it is the class of the real logarithmic derivative of a smooth circle-valued
map. -/
theorem mem_circlePeriodLattice_iff_exists_circleLogDerivClass_eq {c : deRhamCohomology I M 1} :
    c ∈ circlePeriodLattice I M ↔ ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, u.circleLogDerivClass = c := by
  refine ⟨fun hc ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ u.circleLogDerivClass_mem_circlePeriodLattice⟩
  obtain ⟨a, rfl⟩ := mk_surjective I 1 c
  obtain ⟨u, hu⟩ := mk_mem_circlePeriodLattice_iff.mp hc
  refine ⟨u, ?_⟩
  rw [ContMDiffMap.circleLogDerivClass_def]
  exact congrArg (mk I 1) (Subtype.ext hu)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog (u v)` is the sum of the classes of `-i dlog u` and `-i dlog v`. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_mul (u v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    (u * v).circleLogDerivClass = u.circleLogDerivClass + v.circleLogDerivClass := by
  rw [ContMDiffMap.circleLogDerivClass_def, ContMDiffMap.circleLogDerivClass_def,
    ContMDiffMap.circleLogDerivClass_def, ← map_add]
  congr 1
  exact Subtype.ext (ContMDiffMap.circleLogDeriv_mul u v)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The identity component acts trivially on classes.** The class of `-i dlog (exp (i f)) = df`
vanishes. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_circleExp (f : C^∞⟮I, M; ℝ⟯) :
    f.circleExp.circleLogDerivClass = 0 := by
  rw [ContMDiffMap.circleLogDerivClass_def, mk_eq_zero_iff]
  simp only [ContMDiffMap.circleLogDeriv_circleExp, exactForms_succ]
  exact LinearMap.mem_range_self _ _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog` of a constant circle-valued map vanishes. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_const (z : Circle) :
    (ContMDiffMap.const z : C^∞⟮I, M; 𝓡 1, Circle⟯).circleLogDerivClass = 0 := by
  rw [ContMDiffMap.circleLogDerivClass_def, mk_eq_zero_iff]
  simp only [ContMDiffMap.circleLogDeriv_const]
  exact zero_mem _

end deRhamCohomology

/-! ### The action of smooth circle-valued maps on classes -/

omit [FiniteDimensional ℝ E] [T2Space M] in
variable (I M) in
/-- **The action of the gauge group on the first de Rham cohomology.** The homomorphism
`u ↦ [-i dlog u]` from the group of smooth circle-valued maps to the first de Rham cohomology,
written multiplicatively. Its kernel is the kernel of the period map
(`TauCeti.ker_circleLogDerivClassHom`) and its image is the lattice `2π H¹(M; ℤ)`
(`TauCeti.range_circleLogDerivClassHom`). -/
def circleLogDerivClassHom :
    C^∞⟮I, M; 𝓡 1, Circle⟯ →* Multiplicative (deRhamCohomology I M 1) :=
  MonoidHom.mk' (fun u ↦ .ofAdd u.circleLogDerivClass) fun u v ↦ by
    rw [ContMDiffMap.circleLogDerivClass_mul, ofAdd_add]

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp]
theorem circleLogDerivClassHom_apply (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    circleLogDerivClassHom I M u = .ofAdd u.circleLogDerivClass := by
  rw [circleLogDerivClassHom, MonoidHom.mk'_apply]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem toAdd_circleLogDerivClassHom_apply (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    (circleLogDerivClassHom I M u).toAdd = u.circleLogDerivClass := by
  rw [circleLogDerivClassHom_apply, toAdd_ofAdd]

/-- The kernel of `u ↦ [-i dlog u]` is the kernel of the period map: the class vanishes exactly
when the periods do. -/
theorem ker_circleLogDerivClassHom :
    (circleLogDerivClassHom I M).ker = (circlePeriodHom I M).ker := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, circleLogDerivClassHom_apply, ofAdd_eq_one,
    ContMDiffMap.circleLogDerivClass_eq_zero_iff]

/-- **The image of `u ↦ [-i dlog u]` is the lattice `2π H¹(M; ℤ)`.** -/
theorem range_circleLogDerivClassHom :
    (circleLogDerivClassHom I M).range = (deRhamCohomology.circlePeriodLattice I M).toSubgroup := by
  ext c
  rw [MonoidHom.mem_range, Multiplicative.mem_toSubgroup,
    deRhamCohomology.mem_circlePeriodLattice_iff_exists_circleLogDerivClass_eq]
  simp only [circleLogDerivClassHom_apply]
  exact exists_congr fun u ↦ ⟨fun h ↦ by rw [← h, toAdd_ofAdd], fun h ↦ by rw [h, ofAdd_toAdd]⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog 1` vanishes. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_one :
    (1 : C^∞⟮I, M; 𝓡 1, Circle⟯).circleLogDerivClass = 0 := by
  rw [← toAdd_circleLogDerivClassHom_apply, map_one, toAdd_one]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog u⁻¹` is the negative of the class of `-i dlog u`. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_inv (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    u⁻¹.circleLogDerivClass = -u.circleLogDerivClass := by
  rw [← toAdd_circleLogDerivClassHom_apply, map_inv, toAdd_inv,
    toAdd_circleLogDerivClassHom_apply]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog (u ^ k)` is `k` times the class of `-i dlog u`. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_zpow (u : C^∞⟮I, M; 𝓡 1, Circle⟯) (k : ℤ) :
    (u ^ k).circleLogDerivClass = k • u.circleLogDerivClass := by
  rw [← toAdd_circleLogDerivClassHom_apply, map_zpow, toAdd_zpow,
    toAdd_circleLogDerivClassHom_apply]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog` of a finite product is the sum of the classes. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_prod {ι : Type*} (s : Finset ι)
    (u : ι → C^∞⟮I, M; 𝓡 1, Circle⟯) :
    (∏ i ∈ s, u i).circleLogDerivClass = ∑ i ∈ s, (u i).circleLogDerivClass := by
  rw [← toAdd_circleLogDerivClassHom_apply, map_prod, toAdd_prod]
  simp only [toAdd_circleLogDerivClassHom_apply]

end TauCeti
