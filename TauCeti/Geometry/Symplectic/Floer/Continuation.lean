/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Integral.Rectangle
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The energy of continuation cylinders

Floer continuation maps, and the cylinders inserted when the end Hamiltonians of a pair of pants
are changed, count solutions `u : ℝ × [0, 1] → V` of the Floer equation

`∂_s u + J_{(s, t)} (∂_t u - X_{H_{(s, t)}}(u)) = 0`

for an `s`-dependent family of Hamiltonians `H_{(s, t)}`, that is, for the perturbation one-form
`K = H_{(s, t)} dt`, with domain-dependent almost complex structures `J_{(s, t)}`. Its curvature
is `R_K = ∂_s H`, so, unlike for a cylindrical perturbation, the energy is no longer the change of
action. This file proves the energy and action bounds of continuation cylinders in a symplectic
vector space for the standard interpolation between two Hamiltonians.

For a map `u` whose loops `t ↦ u(s, t)` are closed, the energy over `[a, b] × [0, 1]` is

`E = A_{H(b, ·)}(u(b, ·)) - A_{H(a, ·)}(u(a, ·)) - ∫∫ (∂_s H)(s, t, u(s, t))`

(`SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral`, in
`TauCeti.Geometry.Symplectic.Floer.Action`), where `A_H` is the Hamiltonian action
`TauCeti.SymplecticForm.hamiltonianAction`. Over the whole cylinder, for a solution with tame `J`
whose loop actions converge at the two ends, the energy is the difference of the limiting actions
minus the integral of `∂_s H` along `u`
(`SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral`).

More generally, for the linear homotopy `H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))`
(`TauCeti.Floer.linearHomotopy`) with a monotone `C¹` profile `β`, if `H₀ - H₁ ≤ B` along `u`,
then the energy over `[a, b] × [0, 1]` is at most the change of action plus `(β(b) - β(a)) ∫₀¹ B`
(`SymplecticForm.integral_floerEnergyDensity_linearHomotopy_le`), so the action drops by at most
`(β(b) - β(a)) ∫₀¹ B` along a solution with tame `J`
(`SymplecticForm.hamiltonianAction_le_hamiltonianAction_add_of_linearHomotopy`). For a profile with
values in `[0, 1]` and `B ≥ 0` this is at most `∫₀¹ B`, uniformly over stretched profiles
`β(s / λ)`.

The standard interpolation from `H₀` to `H₁` is the *continuation homotopy*
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`), the linear
homotopy with `β` the smooth transition function from `0` on `s ≤ 0` to `1` on `s ≥ 1`. Its
curvature is `β'(s) (H₁ - H₀)(t)` where `H₀` and `H₁` are differentiable in time, so, since `β' ≥ 0`
has total integral one, its integrated absolute curvature over `[a, b] × [0, 1]` along any map is at
most `∫₀¹ h` whenever `|H₁ - H₀| ≤ h` for an integrable `h`, for all `a` and `b`
(`SymplecticForm.integral_abs_hamiltonianCurvature_continuationHomotopy_le`). If only `H₀ - H₁ ≤ h`,
then the energy is at most the change of action plus `∫₀¹ h`
(`SymplecticForm.integral_floerEnergyDensity_continuationHomotopy_le`). As the energy of a solution
is nonnegative, the action at the end `s → -∞` of a continuation cylinder exceeds the action at the
end `s → ∞` by at most `∫₀¹ h`: if `A_{H₀}(u(s, ·)) → A₁` as `s → -∞` and `A_{H₁}(u(s, ·)) → A₂` as
`s → ∞`, then

`A₁ ≤ A₂ + ∫₀¹ h`

(`SymplecticForm.le_add_integral_of_tendsto_hamiltonianAction_continuationHomotopy`). When
`H₀ - H₁` is bounded above, taking `h(t) = sup_x (H₀ - H₁)(t, x)` gives the action shift
`∫₀¹ sup_x (H₀ - H₁) dt`, the bound by which continuation maps move the action filtration.

These are statements for a symplectic vector space target and maps of the strip whose loops are
closed. The manifold-target versions are in `TauCeti.Geometry.Symplectic.Floer.CylinderAction`,
for the contractible action of a weakly exact form, and in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold`, for the actions of capped loops. The
existence, compactness and counting of continuation cylinders are not treated here.

## Main definitions

* `TauCeti.Floer.linearHomotopy β H₀ H₁`: the interpolation `H₀ + β(s) (H₁ - H₀)` with profile
  `β`.
* `TauCeti.Floer.continuationHomotopy H₀ H₁`: the linear homotopy with the smooth transition
  profile.

## Main results

* `TauCeti.Floer.linearHomotopy_of_eq_zero`, `TauCeti.Floer.linearHomotopy_of_eq_one`: the
  linear homotopy is `H₀` where `β = 0` and `H₁` where `β = 1`.
* `TauCeti.Floer.continuationHomotopy_self`: the continuation homotopy from `H` to itself is the
  cylindrical perturbation `H_t dt`.
* `TauCeti.Floer.continuationHomotopy_eq_left_of_nonpos`,
  `TauCeti.Floer.continuationHomotopy_eq_right_of_one_le`: the continuation homotopy is `H₀` for
  `s ≤ 0` and `H₁` for `s ≥ 1`.
* `TauCeti.Floer.fderiv_linearHomotopy_stdComplexLineReal`: for `H₀` and `H₁` differentiable in
  time, the `s`-derivative of the linear homotopy with profile `β` is `β'(s) (H₁ - H₀)`.
* `SymplecticForm.integral_floerEnergyDensity_linearHomotopy_le`,
  `SymplecticForm.hamiltonianAction_le_hamiltonianAction_add_of_linearHomotopy`: the energy bound
  and the action shift of a linear homotopy with a monotone profile over a rectangle.
* `TauCeti.Floer.abs_continuationHomotopy_le`: a common bound for `H₀` and `H₁` bounds the
  continuation homotopy.
* `TauCeti.Floer.fderiv_continuationHomotopy_stdComplexLineReal`,
  `SymplecticForm.hamiltonianCurvature_continuationHomotopy`: for `H₀` and `H₁` differentiable in
  time, the `s`-derivative and the curvature of the continuation homotopy are `β'(s) (H₁ - H₀)`.
* `SymplecticForm.eqOn_floerOperator_of_continuationHomotopy`: a solution of the Floer equation of
  the continuation homotopy solves the Floer equation of `H₀(t) dt` where `s ≤ 0`.
* `SymplecticForm.floerOperator_continuationHomotopy_eq_zero_of_eventuallyEq`: a map that is near
  `ζ` a translate of such a solution by `c` solves at `ζ` the Floer equation of the continuation
  homotopy frozen at the height `ζ.1 - c`.
* `SymplecticForm.integral_abs_hamiltonianCurvature_continuationHomotopy_le`: its integrated
  absolute curvature over `[a, b] × [c, d]` is at most `∫_c^d h` if `|H₁ - H₀| ≤ h` on `[c, d]` for
  an integrable `h`, uniformly in `a` and `b`.
* `SymplecticForm.integral_floerEnergyDensity_continuationHomotopy_le`,
  `SymplecticForm.lintegral_floerEnergyDensity_continuationHomotopy_le`: the energy is at most the
  change of action plus `∫₀¹ h` for `H₀ - H₁ ≤ h`, over a rectangle and over the whole cylinder.
* `SymplecticForm.hamiltonianAction_le_hamiltonianAction_add_of_continuationHomotopy`,
  `SymplecticForm.le_add_integral_of_tendsto_hamiltonianAction_continuationHomotopy`: the action
  shift of a continuation cylinder, over a rectangle and between the limiting actions.
* `SymplecticForm.setLIntegral_univ_prod_Icc_floerEnergyDensity_continuationHomotopy_le`: for a
  cylinder of period one in `t`, the energy bound over every strip `ℝ × [c, c + 1]`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Function MeasureTheory Set Filter Topology Real

namespace TauCeti

namespace Floer

variable {V : Type*} {H₀ H₁ : ℝ → V → ℝ}

/-- The **linear homotopy** `H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` from `H₀` to `H₁` with
profile `β : ℝ → ℝ`. It equals `H₀` where `β = 0` and `H₁` where `β = 1`. -/
def linearHomotopy (β : ℝ → ℝ) (H₀ H₁ : ℝ → V → ℝ) (z : ℝ × ℝ) (x : V) : ℝ :=
  H₀ z.2 x + β z.1 * (H₁ z.2 x - H₀ z.2 x)

theorem linearHomotopy_def (β : ℝ → ℝ) (z : ℝ × ℝ) (x : V) :
    linearHomotopy β H₀ H₁ z x = H₀ z.2 x + β z.1 * (H₁ z.2 x - H₀ z.2 x) :=
  (rfl)

/-- The linear homotopy from `0` to `H₁` with profile `β` is `β(s) H₁(t)`. -/
@[simp]
theorem linearHomotopy_zero_left (β : ℝ → ℝ) (H₁ : ℝ → V → ℝ) (z : ℝ × ℝ) (x : V) :
    linearHomotopy β 0 H₁ z x = β z.1 * H₁ z.2 x := by
  simp [linearHomotopy_def]

/-- The linear homotopy is `H₀` where the profile vanishes. -/
@[simp]
theorem linearHomotopy_of_eq_zero {β : ℝ → ℝ} {z : ℝ × ℝ} (h : β z.1 = 0) (x : V) :
    linearHomotopy β H₀ H₁ z x = H₀ z.2 x := by
  simp [linearHomotopy_def, h]

/-- The linear homotopy is `H₁` where the profile equals `1`. -/
@[simp]
theorem linearHomotopy_of_eq_one {β : ℝ → ℝ} {z : ℝ × ℝ} (h : β z.1 = 1) (x : V) :
    linearHomotopy β H₀ H₁ z x = H₁ z.2 x := by
  simp [linearHomotopy_def, h]

/-- At a parameter `s` where the profile vanishes, the linear homotopy is the Hamiltonian `H₀`
at every time `t`. -/
theorem linearHomotopy_eq_left_of_eq_zero {β : ℝ → ℝ} {s : ℝ} (h : β s = 0) (t : ℝ) :
    linearHomotopy β H₀ H₁ (s, t) = H₀ t :=
  funext (linearHomotopy_of_eq_zero (z := (s, t)) h)

/-- At a parameter `s` where the profile equals `1`, the linear homotopy is the Hamiltonian `H₁`
at every time `t`. -/
theorem linearHomotopy_eq_right_of_eq_one {β : ℝ → ℝ} {s : ℝ} (h : β s = 1) (t : ℝ) :
    linearHomotopy β H₀ H₁ (s, t) = H₁ t :=
  funext (linearHomotopy_of_eq_one (z := (s, t)) h)

/-- The linear homotopy of two time-dependent Hamiltonians which are `Cⁿ` at `(t, x)`, with a
profile which is `Cⁿ` at `s`, is `Cⁿ` at `((s, t), x)`. -/
theorem contDiffAt_uncurry_linearHomotopy [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞}
    {β : ℝ → ℝ} {p : (ℝ × ℝ) × V} (hβ : ContDiffAt ℝ n β p.1.1)
    (hH₀ : ContDiffAt ℝ n (uncurry H₀) (p.1.2, p.2))
    (hH₁ : ContDiffAt ℝ n (uncurry H₁) (p.1.2, p.2)) :
    ContDiffAt ℝ n (uncurry (linearHomotopy β H₀ H₁)) p := by
  have hp : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2)) p :=
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  exact (hH₀.comp p hp).add ((hβ.comp p (contDiff_fst.comp contDiff_fst).contDiffAt).mul
    ((hH₁.comp p hp).sub (hH₀.comp p hp)))

/-- The linear homotopy of two `Cⁿ` time-dependent Hamiltonians with a `Cⁿ` profile is `Cⁿ`. -/
theorem contDiff_uncurry_linearHomotopy [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞}
    {β : ℝ → ℝ} (hβ : ContDiff ℝ n β) (hH₀ : ContDiff ℝ n (uncurry H₀))
    (hH₁ : ContDiff ℝ n (uncurry H₁)) :
    ContDiff ℝ n (uncurry (linearHomotopy β H₀ H₁)) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_uncurry_linearHomotopy hβ.contDiffAt hH₀.contDiffAt hH₁.contDiffAt

/-- Where the linear homotopy is differentiable, its `s`-derivative, its derivative along the
direction `1` of the domain, is `β'(s) (H₁ - H₀)(t)`. -/
theorem fderiv_linearHomotopy_stdComplexLineReal_of_differentiableAt {β : ℝ → ℝ} {z : ℝ × ℝ}
    {x : V} (hF : DifferentiableAt ℝ (fun w ↦ linearHomotopy β H₀ H₁ w x) z) :
    fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w x) z stdComplexLineReal =
      deriv β z.1 * (H₁ z.2 x - H₀ z.2 x) := by
  rw [stdComplexLineReal_eq, fderiv_apply_mk_one_zero hF]
  simp only [linearHomotopy_def]
  by_cases hc : H₁ z.2 x - H₀ z.2 x = 0
  · simp [hc]
  have hline := (hasDerivAt_slice_left (s := z.1) (b := z.2) hF).differentiableAt
  have hβ : DifferentiableAt ℝ β z.1 := by
    convert (hline.sub_const (H₀ z.2 x)).mul_const (H₁ z.2 x - H₀ z.2 x)⁻¹ using 1
    ext s
    simp only [linearHomotopy_def, add_sub_cancel_left]
    field_simp
  rw [deriv_const_add, deriv_mul_const hβ]

/-- Where `H₀` and `H₁` are differentiable in time, the `s`-derivative of the linear homotopy
`H₀ + β(s) (H₁ - H₀)` with profile `β`, its derivative along the direction `1` of the domain, is
`β'(s) (H₁ - H₀)(t)`. The profile need not be differentiable: where it is not, both sides are zero.
-/
theorem fderiv_linearHomotopy_stdComplexLineReal {β : ℝ → ℝ} {z : ℝ × ℝ} {x : V}
    (hH₀ : DifferentiableAt ℝ (fun t ↦ H₀ t x) z.2)
    (hH₁ : DifferentiableAt ℝ (fun t ↦ H₁ t x) z.2) :
    fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w x) z stdComplexLineReal =
      deriv β z.1 * (H₁ z.2 x - H₀ z.2 x) := by
  by_cases hF : DifferentiableAt ℝ (fun w ↦ linearHomotopy β H₀ H₁ w x) z
  · exact fderiv_linearHomotopy_stdComplexLineReal_of_differentiableAt hF
  rw [fderiv_zero_of_not_differentiableAt hF, zero_apply]
  by_cases hβ : DifferentiableAt ℝ β z.1
  · exact absurd ((hH₀.comp z differentiableAt_snd).add ((hβ.comp z differentiableAt_fst).mul
      ((hH₁.comp z differentiableAt_snd).sub (hH₀.comp z differentiableAt_snd)))) hF
  · rw [deriv_zero_of_not_differentiableAt hβ, zero_mul]

/-- The **continuation homotopy** `H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` from `H₀` to `H₁`,
the linear homotopy whose profile `β = Real.smoothTransition` increases from `0` on `s ≤ 0` to `1`
on `s ≥ 1`. As the Hamiltonian of the perturbation `K = H_{(s, t)} dt` of the cylinder, it equals
`H₀` for `s ≤ 0` and `H₁` for `s ≥ 1`. -/
noncomputable def continuationHomotopy (H₀ H₁ : ℝ → V → ℝ) : ℝ × ℝ → V → ℝ :=
  linearHomotopy smoothTransition H₀ H₁

/-- The continuation homotopy is the linear homotopy with profile `Real.smoothTransition`. -/
theorem continuationHomotopy_eq_linearHomotopy :
    continuationHomotopy H₀ H₁ = linearHomotopy smoothTransition H₀ H₁ :=
  (rfl)

theorem continuationHomotopy_def (z : ℝ × ℝ) (x : V) :
    continuationHomotopy H₀ H₁ z x = H₀ z.2 x + smoothTransition z.1 * (H₁ z.2 x - H₀ z.2 x) :=
  (rfl)

/-- The continuation homotopy from a Hamiltonian to itself is that Hamiltonian at every `s`: its
perturbation `H_{(s, t)} dt` is the cylindrical perturbation `H_t dt` of Floer cylinders. -/
@[simp]
theorem continuationHomotopy_self (H : ℝ → V → ℝ) :
    continuationHomotopy H H = fun z ↦ H z.2 := by
  ext z x
  simp [continuationHomotopy_def]

/-- The continuation homotopy from `(a / 2) ‖y‖²` to `(b / 2) ‖y‖²` is the quadratic Hamiltonian
of the coefficient `a + β(s) (b - a)`. -/
theorem continuationHomotopy_div_two_mul_norm_sq [Norm V] (a b : ℝ) :
    continuationHomotopy (fun (_ : ℝ) (y : V) ↦ a / 2 * ‖y‖ ^ 2) (fun _ y ↦ b / 2 * ‖y‖ ^ 2) =
      fun z y ↦ (a + smoothTransition z.1 * (b - a)) / 2 * ‖y‖ ^ 2 := by
  funext z y
  rw [continuationHomotopy_def]
  ring

/-- The continuation homotopy is `H₀` for `s ≤ 0`. -/
@[simp]
theorem continuationHomotopy_of_nonpos {z : ℝ × ℝ} (hz : z.1 ≤ 0) (x : V) :
    continuationHomotopy H₀ H₁ z x = H₀ z.2 x :=
  linearHomotopy_of_eq_zero (smoothTransition.zero_of_nonpos hz) x

/-- The continuation homotopy is `H₁` for `s ≥ 1`. -/
@[simp]
theorem continuationHomotopy_of_one_le {z : ℝ × ℝ} (hz : 1 ≤ z.1) (x : V) :
    continuationHomotopy H₀ H₁ z x = H₁ z.2 x :=
  linearHomotopy_of_eq_one (smoothTransition.one_of_one_le hz) x

/-- At a parameter `s ≤ 0` the continuation homotopy is the time-dependent Hamiltonian `H₀`. -/
theorem continuationHomotopy_eq_left_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    (fun t ↦ continuationHomotopy H₀ H₁ (s, t)) = H₀ :=
  funext fun t ↦ funext (continuationHomotopy_of_nonpos (z := (s, t)) hs)

/-- At a parameter `s ≥ 1` the continuation homotopy is the time-dependent Hamiltonian `H₁`. -/
theorem continuationHomotopy_eq_right_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    (fun t ↦ continuationHomotopy H₀ H₁ (s, t)) = H₁ :=
  funext fun t ↦ funext (continuationHomotopy_of_one_le (z := (s, t)) hs)

/-- At a parameter `s ≤ 0` the continuation homotopy is its value at `s = 0`. -/
theorem continuationHomotopy_eq_of_nonpos {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    continuationHomotopy H₀ H₁ (s, t) = continuationHomotopy H₀ H₁ (0, t) :=
  funext fun x ↦ by
    rw [continuationHomotopy_of_nonpos (z := (s, t)) hs,
      continuationHomotopy_of_nonpos (z := (0, t)) le_rfl]

/-- At a parameter `s ≥ 1` the continuation homotopy is its value at `s = 1`. -/
theorem continuationHomotopy_eq_of_one_le {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    continuationHomotopy H₀ H₁ (s, t) = continuationHomotopy H₀ H₁ (1, t) :=
  funext fun x ↦ by
    rw [continuationHomotopy_of_one_le (z := (s, t)) hs,
      continuationHomotopy_of_one_le (z := (1, t)) le_rfl]

/-- The continuation homotopy of two Hamiltonians of period one in time has period one in `t`. -/
theorem continuationHomotopy_add_one (hH₀ : Periodic H₀ 1) (hH₁ : Periodic H₁ 1) (s t : ℝ) :
    continuationHomotopy H₀ H₁ (s, t + 1) = continuationHomotopy H₀ H₁ (s, t) :=
  funext fun x ↦ by simp [continuationHomotopy_def, hH₀ t, hH₁ t]

/-- The continuation homotopy is a convex combination of `H₀` and `H₁`, so a common bound
`|H₀|, |H₁| ≤ B` bounds it. -/
theorem abs_continuationHomotopy_le {B : ℝ} {z : ℝ × ℝ} {x : V} (h₀ : |H₀ z.2 x| ≤ B)
    (h₁ : |H₁ z.2 x| ≤ B) : |continuationHomotopy H₀ H₁ z x| ≤ B := by
  have hβ₀ := smoothTransition.nonneg z.1
  have hβ₁ := smoothTransition.le_one z.1
  rw [continuationHomotopy_def, abs_le]
  obtain ⟨h₀l, h₀u⟩ := abs_le.1 h₀
  obtain ⟨h₁l, h₁u⟩ := abs_le.1 h₁
  constructor <;> nlinarith

/-- The continuation homotopy of two `Cⁿ` time-dependent Hamiltonians is `Cⁿ`. -/
theorem contDiff_uncurry_continuationHomotopy [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞}
    (hH₀ : ContDiff ℝ n (uncurry H₀)) (hH₁ : ContDiff ℝ n (uncurry H₁)) :
    ContDiff ℝ n (uncurry (continuationHomotopy H₀ H₁)) :=
  contDiff_uncurry_linearHomotopy smoothTransition.contDiff hH₀ hH₁

/-- The continuation homotopy from `H₀_μ` to `H₁_μ`, for families `H₀`, `H₁` of time-dependent
Hamiltonians that are jointly `Cⁿ` in the parameter `μ`, the time and the point, is jointly `Cⁿ`
in `μ`, the point of the cylinder and the point. -/
theorem contDiff_uncurry_continuationHomotopy_family [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ∞} {H₀ H₁ : ℝ → ℝ → V → ℝ}
    (hH₀ : ContDiff ℝ n fun p : ℝ × ℝ × V ↦ H₀ p.1 p.2.1 p.2.2)
    (hH₁ : ContDiff ℝ n fun p : ℝ × ℝ × V ↦ H₁ p.1 p.2.1 p.2.2) :
    ContDiff ℝ n
      (uncurry fun p : ℝ × (ℝ × ℝ) ↦ continuationHomotopy (H₀ p.1) (H₁ p.1) p.2) := by
  -- It is the continuation homotopy of `H₀`, `H₁` viewed as Hamiltonians on `ℝ × V`, read at
  -- `(μ, y)`.
  have heq : (uncurry fun p : ℝ × (ℝ × ℝ) ↦ continuationHomotopy (H₀ p.1) (H₁ p.1) p.2) =
      uncurry (continuationHomotopy (fun t (q : ℝ × V) ↦ H₀ q.1 t q.2)
        (fun t (q : ℝ × V) ↦ H₁ q.1 t q.2)) ∘ fun q ↦ (q.1.2, (q.1.1, q.2)) := by
    funext q
    simp only [comp_apply, uncurry_def, continuationHomotopy_def]
  have hswap : ContDiff ℝ n fun p : ℝ × ℝ × V ↦ (p.2.1, p.1, p.2.2) :=
    contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  rw [heq]
  exact (contDiff_uncurry_continuationHomotopy (V := ℝ × V) (hH₀.comp hswap)
    (hH₁.comp hswap)).comp (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd))

/-- Where `H₀` and `H₁` are differentiable in time, the `s`-derivative of the continuation homotopy,
its derivative along the direction `1` of the domain, is `β'(s) (H₁ - H₀)(t)`. -/
theorem fderiv_continuationHomotopy_stdComplexLineReal {z : ℝ × ℝ} {x : V}
    (hH₀ : DifferentiableAt ℝ (fun t ↦ H₀ t x) z.2)
    (hH₁ : DifferentiableAt ℝ (fun t ↦ H₁ t x) z.2) :
    fderiv ℝ (fun w ↦ continuationHomotopy H₀ H₁ w x) z stdComplexLineReal =
      deriv smoothTransition z.1 * (H₁ z.2 x - H₀ z.2 x) := by
  rw [continuationHomotopy_eq_linearHomotopy]
  exact fderiv_linearHomotopy_stdComplexLineReal hH₀ hH₁

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H₀ H₁ : ℝ → V → ℝ} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b : ℝ}

section ContinuationHomotopy

/-- **The curvature of the continuation homotopy.** Where `H₀` and `H₁` are differentiable in time,
the perturbation `K = H_{(s, t)} dt` of the continuation homotopy `H = H₀ + β(s) (H₁ - H₀)` has
curvature `β'(s) (H₁ - H₀)(t)`. -/
theorem hamiltonianCurvature_continuationHomotopy (ω : SymplecticForm V) {z : ℝ × ℝ} {x : V}
    (hH₀ : DifferentiableAt ℝ (fun t ↦ H₀ t x) z.2)
    (hH₁ : DifferentiableAt ℝ (fun t ↦ H₁ t x) z.2) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) z x =
      deriv smoothTransition z.1 * (H₁ z.2 x - H₀ z.2 x) := by
  rw [hamiltonianCurvature_zero_left, fderiv_continuationHomotopy_stdComplexLineReal hH₀ hH₁]

/-- **Below the height `0` a continuation cylinder solves the equation of `H₀`.** A solution of
the Floer equation of the continuation homotopy from `H₀` to `H₁` solves, at the points `z` with
`z.1 ≤ 0`, the Floer equation of the cylindrical datum `H₀(t) dt`. -/
theorem eqOn_floerOperator_of_continuationHomotopy (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {v : ℝ × ℝ → V}
    (hvF : ∀ z, ω.floerOperator J (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v z = 0) :
    EqOn (ω.floerOperator J (fun _ _ ↦ 0) (fun p ↦ H₀ p.2) v) 0 (Iic 0 ×ˢ univ) := fun z hz ↦ by
  rw [Pi.zero_apply, ← hvF z]
  exact ω.floerOperator_congr_data v rfl rfl
    (funext fun y ↦ (continuationHomotopy_of_nonpos hz.1 y).symm)

/-- **A translate of a continuation cylinder solves the frozen continuation equation.** Let `v`
solve the Floer equation of the continuation homotopy from `H₀` to `H₁` for structures `J_t`
independent of `s`. If `f` agrees near `ζ` with the translate `y ↦ v (y - (c, 0))`, then at `ζ` the
Floer operator of `f` vanishes for the cylindrical datum of the continuation homotopy frozen at the
height `ζ.1 - c`. -/
theorem floerOperator_continuationHomotopy_eq_zero_of_eventuallyEq (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {v f : ℝ × ℝ → V}
    (hvF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v z = 0)
    {c : ℝ} {ζ : ℝ × ℝ} (hev : f =ᶠ[𝓝 ζ] fun y ↦ v (y - (c, 0))) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun q ↦ continuationHomotopy H₀ H₁ (ζ.1 - c, q.2)) f ζ = 0 := by
  have hζ : ζ - (c, 0) = (ζ.1 - c, ζ.2) := by ext <;> simp
  rw [ω.floerOperator_congr_of_eventuallyEq _ _ _ hev,
    ω.floerOperator_comp_sub J (fun t ↦ continuationHomotopy H₀ H₁ (ζ.1 - c, t)) v c ζ, hζ,
    ← hvF (ζ.1 - c, ζ.2)]
  -- At `(ζ.1 - c, ζ.2)` the frozen datum is the continuation datum.
  exact ω.floerOperator_congr_data v rfl rfl rfl

/-- **Uniform curvature bound for the continuation homotopy.** Let `h` be integrable on `[c, d]` and
bound `|H₁ - H₀|` there, uniformly on the target. Over any rectangle `[a, b] × [c, d]`, the
integrated absolute curvature of the continuation homotopy along any map `u` is at most `∫_c^d h`,
independently of `a` and `b`. The Hamiltonians need not be differentiable in time: the curvature is
defined with `fderiv`, which is zero by convention where the homotopy is not differentiable in the
point of the cylinder. -/
theorem integral_abs_hamiltonianCurvature_continuationHomotopy_le (ω : SymplecticForm V)
    {c d : ℝ} (u : ℝ × ℝ → V)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc c d, ∀ x, |H₁ t x - H₀ t x| ≤ h t)
    (hhi : IntegrableOn h (Icc c d)) :
    ∫ z in Icc a b ×ˢ Icc c d,
        |ω.hamiltonianCurvature (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) z (u z)| ≤
      ∫ t in Icc c d, h t := by
  set f : ℝ × ℝ → ℝ := fun z ↦
    |ω.hamiltonianCurvature (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) z (u z)|
  have hβ'0 (s : ℝ) : 0 ≤ deriv smoothTransition s := smoothTransition.monotone.deriv_nonneg
  have hh0 : 0 ≤ ∫ t in Icc c d, h t :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦ (abs_nonneg _).trans (hh t ht 0)
  by_cases hfi : IntegrableOn f (Icc a b ×ˢ Icc c d)
  swap
  · rw [integral_undef hfi]
    exact hh0
  -- The pointwise bound `|R_K(z, u z)| ≤ β'(s) h(t)`.
  have hfg (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc c d) :
      f z ≤ deriv smoothTransition z.1 * h z.2 := by
    simp only [f, hamiltonianCurvature_zero_left, continuationHomotopy_eq_linearHomotopy]
    by_cases hF : DifferentiableAt ℝ (fun w ↦ linearHomotopy smoothTransition H₀ H₁ w (u z)) z
    · rw [fderiv_linearHomotopy_stdComplexLineReal_of_differentiableAt hF, abs_mul,
        abs_of_nonneg (hβ'0 z.1)]
      exact mul_le_mul_of_nonneg_left (hh z.2 hz.2 (u z)) (hβ'0 z.1)
    · rw [fderiv_zero_of_not_differentiableAt hF, zero_apply, abs_zero]
      exact mul_nonneg (hβ'0 z.1) ((abs_nonneg _).trans (hh z.2 hz.2 0))
  -- The bound integrates to `(∫ β') (∫ h) ≤ ∫ h` over the rectangle.
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hgi : IntegrableOn (fun z : ℝ × ℝ ↦ deriv smoothTransition z.1 * h z.2)
      (Icc a b ×ˢ Icc c d) := by
    rw [IntegrableOn, hvol, ← Measure.prod_restrict]
    exact (smoothTransition.integrable_deriv.integrableOn (s := Icc a b)).mul_prod hhi
  calc ∫ z in Icc a b ×ˢ Icc c d, f z
      ≤ ∫ z in Icc a b ×ˢ Icc c d, deriv smoothTransition z.1 * h z.2 :=
        setIntegral_mono_on hfi hgi (measurableSet_Icc.prod measurableSet_Icc) hfg
    _ = (∫ s in Icc a b, deriv smoothTransition s) * ∫ t in Icc c d, h t := by
        rw [hvol]
        exact setIntegral_prod_mul _ h _ _
    _ ≤ 1 * ∫ t in Icc c d, h t :=
        mul_le_mul_of_nonneg_right (smoothTransition.setIntegral_deriv_le_one _) hh0
    _ = ∫ t in Icc c d, h t := one_mul _

/-- **The energy bound of a linear homotopy over a rectangle.** Let `H₀` and `H₁` be `C¹`
time-dependent Hamiltonians, let `β` be a monotone `C¹` profile, and let `u` be `C²` on an open
neighbourhood `U` of `[a, b] × [0, 1]`, with `u(s, 1) = u(s, 0)` for `s ∈ [a, b]`. If
`H₀ - H₁ ≤ B` along `u` for a function `B` integrable on `[0, 1]`, then for the linear homotopy
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` the Floer energy of `u` over the rectangle is at most
`A_{H(b, ·)}(u(b, ·)) - A_{H(a, ·)}(u(a, ·)) + (β(b) - β(a)) ∫₀¹ B`. -/
theorem integral_floerEnergyDensity_linearHomotopy_le (ω : SymplecticForm V)
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁)) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβm : Monotone β) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (linearHomotopy β H₀ H₁) u z ≤
      ω.hamiltonianAction (fun t ↦ linearHomotopy β H₀ H₁ (b, t)) (fun t ↦ u (b, t)) -
        ω.hamiltonianAction (fun t ↦ linearHomotopy β H₀ H₁ (a, t)) (fun t ↦ u (a, t)) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral
    (contDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hU hu hab hRU hper]
  -- It remains to bound `-∫ ∂_s H(u) = ∫ β'(s) (H₀ - H₁)(t, u)` by `(∫ β') (∫ B)`.
  have hd {G : ℝ → V → ℝ} (hG : ContDiff ℝ 1 (uncurry G)) (t : ℝ) (x : V) :
      DifferentiableAt ℝ (fun t ↦ G t x) t :=
    (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
  have hcurv (z : ℝ × ℝ) : fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z stdComplexLineReal =
      deriv β z.1 * (H₁ z.2 (u z) - H₀ z.2 (u z)) :=
    fderiv_linearHomotopy_stdComplexLineReal (hd hH₀ _ _) (hd hH₁ _ _)
  simp only [hcurv]
  have hp : ContinuousOn (fun z : ℝ × ℝ ↦ (z.2, u z)) U :=
    continuous_snd.continuousOn.prodMk hu.continuousOn
  have hle := neg_mul_setIntegral_le_setIntegral_deriv_mul
    (f := fun z ↦ H₁ z.2 (u z) - H₀ z.2 (u z)) hβ hβm hab
    (((hH₁.continuous.comp_continuousOn hp).sub (hH₀.continuous.comp_continuousOn hp)).mono hRU)
    hB fun z hz ↦ by linarith [hHB z hz]
  linarith

/-- **The action shift of a linear homotopy over a rectangle.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_linearHomotopy_le`, if `u` solves the Floer
equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` for the linear homotopy on the rectangle, with
almost complex structures `J_z` tamed by `ω`, then the action of the loop at `s = a` for
`H(a, ·)` is at most the action of the loop at `s = b` for `H(b, ·)` plus `(β(b) - β(a)) ∫₀¹ B`.
When `β` takes values in `[0, 1]` and `B ≥ 0`, the error term is at most `∫₀¹ B`, whatever the
profile `β`; in particular it does not depend on how far the homotopy is stretched. -/
theorem hamiltonianAction_le_hamiltonianAction_add_of_linearHomotopy (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁)) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβm : Monotone β) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ω.hamiltonianAction (fun t ↦ linearHomotopy β H₀ H₁ (a, t)) (fun t ↦ u (a, t)) ≤
      ω.hamiltonianAction (fun t ↦ linearHomotopy β H₀ H₁ (b, t)) (fun t ↦ u (b, t)) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := ω.integral_floerEnergyDensity_linearHomotopy_le hH₀ hH₁ hβ hβm hU hu hab hRU hper hB
    hHB
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ ω.floerEnergyDensity_zero_left_nonneg
      (Kt := linearHomotopy β H₀ H₁) (hJ z hz) (hfloer z hz)
  linarith

/-- **The energy bound of a continuation cylinder over a rectangle.** Let `H₀` and `H₁` be `C¹`
time-dependent Hamiltonians with `H₀ - H₁ ≤ h` on `[0, 1]`, uniformly on the target, and let `u` be
`C²` on an open neighbourhood `U` of `[a, b] × [0, 1]`, with `a ≤ 0`, `1 ≤ b` and
`u(s, 1) = u(s, 0)` for `s ∈ [a, b]`. For the continuation homotopy, the Floer energy of `u` over
the rectangle is at most `A_{H₁}(u(b, ·)) - A_{H₀}(u(a, ·)) + ∫₀¹ h`. -/
theorem integral_floerEnergyDensity_continuationHomotopy_le (ω : SymplecticForm V)
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (ha : a ≤ 0) (hb : 1 ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t) (hhi : IntegrableOn h (Icc 0 1)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z ≤
      ω.hamiltonianAction H₁ (fun t ↦ u (b, t)) - ω.hamiltonianAction H₀ (fun t ↦ u (a, t)) +
        ∫ t in Icc 0 1, h t := by
  have h := ω.integral_floerEnergyDensity_linearHomotopy_le hH₀ hH₁
    (smoothTransition.contDiff (n := 1)) smoothTransition.monotone hU hu
    (ha.trans (zero_le_one.trans hb)) hRU hper hhi fun z hz ↦ hh z.2 hz.2 (u z)
  rwa [← continuationHomotopy_eq_linearHomotopy, continuationHomotopy_eq_left_of_nonpos ha,
    continuationHomotopy_eq_right_of_one_le hb, smoothTransition.zero_of_nonpos ha,
    smoothTransition.one_of_one_le hb, sub_zero, one_mul] at h

/-- **The action shift of a continuation cylinder over a rectangle.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_continuationHomotopy_le`, if `u` solves the
Floer equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` for the continuation homotopy on the
rectangle, with almost complex structures `J_z` tamed by `ω`, then
`A_{H₀}(u(a, ·)) ≤ A_{H₁}(u(b, ·)) + ∫₀¹ h`. -/
theorem hamiltonianAction_le_hamiltonianAction_add_of_continuationHomotopy
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z)) (hH₀ : ContDiff ℝ 1 (uncurry H₀))
    (hH₁ : ContDiff ℝ 1 (uncurry H₁)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (ha : a ≤ 0)
    (hb : 1 ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    ω.hamiltonianAction H₀ (fun t ↦ u (a, t)) ≤
      ω.hamiltonianAction H₁ (fun t ↦ u (b, t)) + ∫ t in Icc 0 1, h t := by
  have h := ω.integral_floerEnergyDensity_continuationHomotopy_le hH₀ hH₁ hU hu ha hb hRU hper hh
    hhi
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ ω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- **The energy bound of a continuation cylinder.** Let `H₀` and `H₁` be `C¹` time-dependent
Hamiltonians with `H₀ - H₁ ≤ h` on `[0, 1]`, uniformly on the target, and let `u` be `C²` on an
open neighbourhood `U` of `ℝ × [0, 1]`, with `u(s, 1) = u(s, 0)` for all `s`, solving the Floer
equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` there for the continuation homotopy, with almost
complex structures `J_z` tamed by `ω`. If `A_{H₀}(u(s, ·))` tends to `A₁` as `s → -∞` and
`A_{H₁}(u(s, ·))` tends to `A₂` as `s → ∞`, then the energy of `u` is at most
`A₂ - A₁ + ∫₀¹ h`. -/
theorem lintegral_floerEnergyDensity_continuationHomotopy_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H₀ (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H₁ (fun t ↦ u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z) ≤
      ENNReal.ofReal (A₂ - A₁ + ∫ t in Icc 0 1, h t) := by
  have hRsub (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hcont := ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0)
    (Kt := continuationHomotopy H₀ H₁) hU (hu.of_le one_le_two) contDiffOn_const
    (contDiff_uncurry_continuationHomotopy hH₀ hH₁).contDiffOn
  -- On each rectangle `[-n, n] × [0, 1]` with `n ≥ 1`, the energy obeys the bound.
  have hE : ∀ᶠ n : ℕ in atTop, ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z) ≤
      ENNReal.ofReal (ω.hamiltonianAction H₁ (fun t ↦ u (n, t)) -
        ω.hamiltonianAction H₀ (fun t ↦ u (-n, t)) + ∫ t in Icc 0 1, h t) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((hcont.mono ((hRsub n).trans hRU)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc))
        (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
          fun z hz ↦ ω.floerEnergyDensity_zero_left_nonneg (hJ z (hRsub n hz))
            (hfloer z (hRsub n hz)))]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ENNReal.ofReal_le_ofReal (ω.integral_floerEnergyDensity_continuationHomotopy_le hH₀ hH₁
      hU hu (neg_nonpos.2 (zero_le_one.trans hn')) hn' ((hRsub n).trans hRU) (fun s _ ↦ hper s)
      hh hhi)
  refine le_of_tendsto_of_tendsto (tendsto_setLIntegral_Icc_neg_prod volume (Icc (0 : ℝ) 1) _) ?_ hE
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (((htop.comp tendsto_natCast_atTop_atTop).sub
      (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).add_const _)

/-- **The action shift of a continuation cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_continuationHomotopy_le`, the limiting actions
satisfy `A₁ ≤ A₂ + ∫₀¹ h`: along a continuation cylinder from `H₀` at `s → -∞` to `H₁` at
`s → ∞`, the action at the end `s → -∞` exceeds the action at the end `s → ∞` by at most
`∫₀¹ h`. -/
theorem le_add_integral_of_tendsto_hamiltonianAction_continuationHomotopy (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hH₀ : ContDiff ℝ 1 (uncurry H₀)) (hH₁ : ContDiff ℝ 1 (uncurry H₁)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H₀ (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H₁ (fun t ↦ u (s, t))) atTop (𝓝 A₂)) :
    A₁ ≤ A₂ + ∫ t in Icc 0 1, h t := by
  have hRsub (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  refine le_of_tendsto_of_tendsto
    (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    ((htop.comp tendsto_natCast_atTop_atTop).add_const _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ω.hamiltonianAction_le_hamiltonianAction_add_of_continuationHomotopy
    (fun z hz ↦ hJ z (hRsub n hz)) hH₀ hH₁ hU hu (neg_nonpos.2 (zero_le_one.trans hn')) hn'
    ((hRsub n).trans hRU) (fun s _ ↦ hper s) (fun z hz ↦ hfloer z (hRsub n hz)) hh hhi

/-- **The energy bound of a continuation cylinder over every strip of height one.** Let `H₀` and
`H₁` be `C¹` Hamiltonians of period one in time with `H₀ - H₁ ≤ h` on `[0, 1]`, uniformly on the
target, and let `u` be a `C²` map of period one in `t` solving the Floer equation
`∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` for the continuation homotopy, with almost complex
structures `J_z` tamed by `ω`. If `A_{H₀}(u(s, ·))` tends to `A₁` as `s → -∞` and
`A_{H₁}(u(s, ·))` tends to `A₂` as `s → ∞`, then for every real `c` the energy of `u` over the
strip `ℝ × [c, c + 1]` is at most `A₂ - A₁ + ∫₀¹ h`. -/
theorem setLIntegral_univ_prod_Icc_floerEnergyDensity_continuationHomotopy_le
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hH₀ : ContDiff ℝ 1 (uncurry H₀))
    (hH₁ : ContDiff ℝ 1 (uncurry H₁)) (hH₀p : Periodic H₀ 1) (hH₁p : Periodic H₁ 1)
    (hu : ContDiff ℝ 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H₀ (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H₁ (fun t ↦ u (s, t))) atTop (𝓝 A₂)) (c : ℝ) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc c (c + 1),
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z) ≤
      ENNReal.ofReal (A₂ - A₁ + ∫ t in Icc 0 1, h t) := by
  -- The continuation homotopy, like `u`, has period one in `t`, hence so does the energy density.
  have hcont := ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0)
    (Kt := continuationHomotopy H₀ H₁) isOpen_univ (hu.of_le one_le_two).contDiffOn
    contDiffOn_const (contDiff_uncurry_continuationHomotopy hH₀ hH₁).contDiffOn
  rw [setLIntegral_univ_prod_Icc_add_one_eq_of_periodic
    (g := fun z ↦ ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z))
    (ENNReal.measurable_ofReal.comp (continuousOn_univ.1 hcont).measurable)
    (fun s t ↦ by
      have h := ω.periodic_floerEnergyDensity (Ks := fun _ _ ↦ 0) (v := ((0 : ℝ), (1 : ℝ)))
        (fun _ ↦ rfl) (fun z ↦ by
          rw [Prod.add_def, add_zero]; exact continuationHomotopy_add_one hH₀p hH₁p z.1 z.2)
        (fun z ↦ by rw [Prod.add_def, add_zero]; exact hper z.1 z.2) (s, t)
      rw [Prod.mk_add_mk, add_zero] at h
      rw [h]) c]
  exact ω.lintegral_floerEnergyDensity_continuationHomotopy_le hJ hH₀ hH₁ isOpen_univ
    hu.contDiffOn (subset_univ _) (fun s ↦ by simpa using hper s 0) hfloer hh hhi hbot htop

end ContinuationHomotopy

end SymplecticForm

end TauCeti
