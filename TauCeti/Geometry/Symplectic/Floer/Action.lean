/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Area.Basic
public import TauCeti.Geometry.Symplectic.Floer.Energy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Hamiltonian action and the energy of cylindrical Floer solutions

Let `(V, ω)` be a symplectic vector space and `H : ℝ → V → ℝ` a time-dependent Hamiltonian. For
a loop `x : [0, 1] → V` with `x 1 = x 0`, the symplectic area of the loop is
`a(x) = ½ ∫₀¹ ω(x(t), x'(t)) dt` (`TauCeti.SymplecticForm.loopArea`, in
`TauCeti.Geometry.Symplectic.Area.Basic`). It is the symplectic area
`∫ D^* ω` of the cone `D(r, t) = r x(t)` bounding the loop
(`SymplecticForm.integral_symplecticForm_fderiv_smul_eq_loopArea`). The Hamiltonian action of the
loop capped by this disc is

`A_H(x) = a(x) + ∫₀¹ H(t, x(t)) dt`

(`TauCeti.SymplecticForm.hamiltonianAction`), the convention `A_H(x, D) = ∫ D^* ω + ∫ H dt` of
capped Floer theory with positive ends as inputs.

On a region of the domain where the Hamiltonian perturbation is cylindrical, `K = H_t dt`, such as
a strip-like end or a neck of a punctured Floer domain, the curvature of `K` vanishes and the
boundary terms of the Floer energy identity combine into actions. For a map `u` on
`[a, b] × [0, 1]` whose bottom and top sides agree, so that each `t ↦ u(s, t)` is a loop:

* the symplectic area of `u` is `a(u(b, ·)) - a(u(a, ·))`
  (`SymplecticForm.integral_symplecticForm_fderiv_eq_loopArea_sub`), by Green's formula for the
  primitive `λₓ(v) = ½ ω(x, v)` (`SymplecticForm.integral_fderiv_apply_prod_Icc`);
* the Floer energy of `u` is `A_H(u(b, ·)) - A_H(u(a, ·))`
  (`SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`), by the energy identity
  `TauCeti.SymplecticForm.integral_floerEnergyDensity`.

For a solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` with `J` tamed by `ω`,
the energy density is nonnegative, so the action increases along the cylinder
(`SymplecticForm.hamiltonianAction_le_hamiltonianAction`) and the lower integral of the energy
density over `[a, b] × [0, 1]` is the increase of the action
(`SymplecticForm.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub`), and the
energy of a Floer solution on the whole cylinder `ℝ × [0, 1]` is the difference of the limiting
actions at its two ends
(`SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction`), by exhausting the
cylinder with rectangles (`TauCeti.tendsto_setLIntegral_Icc_neg_prod`). These are the
end and neck terms of the energy identity `E = A₁ + A₂ - A₀ + ω(A) - ∫ R_K` for pairs of pants.

For an `s`-dependent family of Hamiltonians `H_{(s, t)}`, the perturbation `K = H_{(s, t)} dt` of a
continuation cylinder has curvature `∂_s H`, and the energy of `u` over `[a, b] × [0, 1]` is

`E = A_{H(b, ·)}(u(b, ·)) - A_{H(a, ·)}(u(a, ·)) - ∫∫ (∂_s H)(s, t, u(s, t))`

(`SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral`). Over the
whole cylinder, for a solution with tame `J` whose loop actions converge at the two ends, the
energy is the difference of the limiting actions minus the integral of `∂_s H` along `u`
(`SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral`).
The cylindrical statements above are the special case of an `s`-independent family.

Only the integrals of `λ` along the bottom and top sides enter: the statements hold, for paths
`u(s, ·)` in place of loops, whenever these two integrals agree
(`SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq`
and its whole-strip and `s`-independent versions). This covers strips whose sides lie in isotropic
subspaces, where both integrals vanish (`TauCeti.Geometry.Symplectic.Floer.StripAction.Isotropic`).

For a solution with tame `J`, the action therefore drops by at most the integral of `-∂_s H` along
`u` (`SymplecticForm.hamiltonianAction_le_hamiltonianAction_sub_integral`), and it does not drop
for a monotone homotopy (`SymplecticForm.hamiltonianAction_le_hamiltonianAction_of_monotone`).

A `1`-periodic orbit `x` of `X_{H_t}` is a critical point of the action, so for a loop `γ` the
difference `A_H(γ) - A_H(x)` has no term linear in `ξ = γ - x`: it is
`∫₀¹ (½ ω(ξ, ξ') + H_t(γ) - H_t(x) - dH_t(x) ξ) dt`
(`SymplecticForm.hamiltonianAction_sub_hamiltonianAction_eq_integral`).

The action of the loop `u(s, ·)` of a `C¹` map depends continuously on `s`
(`SymplecticForm.continuous_hamiltonianAction_slice`), and it is bounded in terms of bounds for the
loop, its speed and the Hamiltonian along it (`SymplecticForm.abs_hamiltonianAction_le`); hence
the actions of the loops of `L`-Lipschitz maps with periodic loops in a compact set are bounded
uniformly in the map (`SymplecticForm.exists_forall_abs_hamiltonianAction_le`). The action
is continuous for uniform `C¹` convergence of loops
(`SymplecticForm.tendsto_hamiltonianAction`); so the actions of the loops `v i (s, ·)` of maps
converging locally uniformly with their derivatives converge
(`SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly`). Uniform convergence
of the loops alone, with a bound on their speed, still controls differences of actions: loops
`x i` and `y i` with a common uniform limit have `A_H(x i) - A_H(y i) → 0`
(`SymplecticForm.tendsto_hamiltonianAction_sub_hamiltonianAction`). In particular, if the loops
`g(s, ·)` of a Lipschitz `C¹` map converge uniformly to a closed `C¹` loop `x`, then their actions
converge to `A_H(x)` (`SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoUniformly`).
Consequently, if the two boundary loops of maps `u i` on a window `[a, b] × [0, 1]` converge
uniformly to the same loop, with bounded derivatives along them, then the energy of `u i` over the
window tends to zero (`SymplecticForm.tendsto_integral_floerEnergyDensity_of_tendstoUniformlyOn`).
This is the form of convergence that compactness off the bubbling points provides, without
convergence of the derivatives.

## Main definitions

* `TauCeti.SymplecticForm.hamiltonianAction`: the Hamiltonian action of a loop.

## Main results

* `SymplecticForm.hamiltonianAction_add_const`: adding a function `c` of time to the Hamiltonian
  adds `∫₀¹ c` to the action of every loop.
* `SymplecticForm.hamiltonianAction_comp_neg`: traversing a loop backwards negates its action for
  the time-reversed Hamiltonian `-H(-t)`.
* `SymplecticForm.hamiltonianAction_comp_add_right`: rotating a loop and the Hamiltonian by the same
  time preserves the action.
* `integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_hamiltonianCurvature`:
  the energy of a map over `[a, b] × [0, 1]`, for a perturbation which is `H_a dt` and `H_b dt` on
  the two boundary circles, is the change of action minus the integrated curvature.
* `SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`: the energy of a map over
  `[a, b] × [0, 1]` for a cylindrical perturbation is the change of action.
* `SymplecticForm.exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le`: windows of
  heights at which the loops of a map are close to a limit loop have small energy, when the actions
  of the loops converge.
* `SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq`,
  `integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_integral_eq`,
  `setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_integral_eq`,
  `SymplecticForm.monotoneOn_hamiltonianAction_of_floer_of_integral_eq` and
  `setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_integral_eq`: the energy
  identity over a rectangle, in slices and as a lower integral, the monotonicity of the action, and
  the energy of a half-strip, for maps whose horizontal sides contribute equally to the area. The
  statements for loops here and for strips with isotropic boundary are their cases.
* `SymplecticForm.integrableOn_and_integral_setIntegral_floerEnergyDensity_eq`: the same identity
  through Fubini's theorem, for the energies `∫₀¹ e(r, t) dt` of the slices.
* `SymplecticForm.hasDerivAt_hamiltonianAction_slice`: its differential form, the derivative in `s`
  of the action of the loop `u(s, ·)` is the energy of the slice.
* `SymplecticForm.hamiltonianAction_le_hamiltonianAction`: the action increases along Floer
  solutions.
* `SymplecticForm.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub`: the energy of a
  Floer solution over `[a, b] × [0, 1]` is the increase of its action, as a lower integral.
* `SymplecticForm.monotoneOn_hamiltonianAction_of_floer`: the action is monotone in `s` along a
  Floer solution on an open interval of `s`-values.
* `SymplecticForm.monotone_hamiltonianAction_of_floer`: the action is monotone in `s` along a
  Floer solution on the whole cylinder.
* `SymplecticForm.integral_floerEnergyDensity_le_hamiltonianAction_sub`: the energy of a Floer
  solution over `[a, b] × [0, 1]` is at most the increase of its action over a larger window.
* `SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction`: the energy of a
  Floer solution on the whole cylinder is the difference of its limiting actions.
* `SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_integral_eq`: the
  same on the strip, when the primitive has equal integrals along the two horizontal sides.
* `SymplecticForm.continuous_hamiltonianAction_slice`: the action of the loops of a `C¹` map is
  continuous in the loop parameter.
* `SymplecticForm.exists_hamiltonianAction_slice_eq`: the action of the loops of a `C¹` map over an
  interval of heights takes all intermediate values.
* `SymplecticForm.abs_hamiltonianAction_le`: a bound for the action of a loop.
* `SymplecticForm.exists_forall_abs_hamiltonianAction_le`: a uniform bound for the actions of the
  loops of Lipschitz maps with periodic loops in a compact set.
* `SymplecticForm.exists_forall_sq_hamiltonianAction_le`: a quadratic isoperimetric inequality
  `A_H(x) ^ 2 ≤ C (1 + ∫₀¹ ‖x' - X_{H_t}(x)‖ ^ 2)` for loops in a compact set.
* `SymplecticForm.tendsto_hamiltonianAction`: the action is continuous for uniform `C¹`
  convergence of loops.
* `SymplecticForm.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le`: the
  loops of a map converging in `C¹` to an orbit converge, and so do their actions; the
  `_of_contDiffOn` form for a map `C¹` only on an open set containing the loops.
* `SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le`:
  the same for the loops of a reading in a `C¹` chart converging exponentially, such as along an
  end.
* `SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly`: the actions of the
  loops of maps converging locally uniformly in `C¹` converge.
* `SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn`: the
  same for the loops of maps on an open set read through a `C¹` chart, such as that of an end.
* `SymplecticForm.tendsto_hamiltonianAction_comp_add`: the same for the loops of translates.
* `SymplecticForm.tendsto_hamiltonianAction_sub_hamiltonianAction`: loops of bounded speed with a
  common uniform limit have asymptotically equal actions.
* `SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoUniformly`: the actions of the loops of
  a Lipschitz `C¹` map converge to the action of their uniform limit.
* `SymplecticForm.tendsto_integral_floerEnergyDensity_of_tendstoUniformlyOn`: the energy over a
  window tends to zero when its two boundary loops converge uniformly to the same loop.
* `SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral`: the energy
  identity of a continuation cylinder over a rectangle.
* `SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq`:
  the same for a map on a rectangle whose horizontal sides contribute equally to the area.
* `SymplecticForm.hamiltonianAction_le_hamiltonianAction_sub_integral`: the action estimate along
  a continuation cylinder over a rectangle.
* `SymplecticForm.hamiltonianAction_le_hamiltonianAction_of_monotone`: the action does not drop
  along a continuation cylinder of a monotone homotopy.
* `SymplecticForm.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral`: the
  energy identity of a continuation cylinder over the whole cylinder.
* `lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral_of_integral_eq`:
  the same on the strip, when the horizontal sides contribute equally to the area.
* `SymplecticForm.hamiltonianAction_sub_hamiltonianAction_eq_integral_of_apply_eq`: the expansion
  of the action at an orbit, without linear term, for paths whose endpoint terms agree.
* `SymplecticForm.hamiltonianAction_sub_hamiltonianAction_eq_integral`: the same for loops.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1 and the
  chapter on Floer homology, on the action functional and the energy identity.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3.
-/

public section

open Function MeasureTheory Set Filter Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Action

/-- The Hamiltonian action `A_H(x) = ½ ∫₀¹ ω(x, x') dt + ∫₀¹ H(t, x(t)) dt` of a loop `x`, for a
time-dependent Hamiltonian `H`. It is the action `∫ D^* ω + ∫ H dt` of the loop capped by the
cone `D(r, t) = r x(t)`, with the sign convention in which the action increases along Floer
solutions, so that positive ends are inputs. -/
noncomputable def hamiltonianAction (ω : SymplecticForm V) (H : ℝ → V → ℝ) (x : ℝ → V) : ℝ :=
  ω.loopArea x + ∫ t in (0 : ℝ)..1, H t (x t)

theorem hamiltonianAction_def (ω : SymplecticForm V) (H : ℝ → V → ℝ) (x : ℝ → V) :
    ω.hamiltonianAction H x = ω.loopArea x + ∫ t in (0 : ℝ)..1, H t (x t) :=
  (rfl)

/-- The action of a constant loop is the time average of the Hamiltonian at that point. -/
@[simp]
theorem hamiltonianAction_const (ω : SymplecticForm V) (H : ℝ → V → ℝ) (v : V) :
    ω.hamiltonianAction H (fun _ ↦ v) = ∫ t in (0 : ℝ)..1, H t v := by
  simp [hamiltonianAction_def]

/-- **Normalizing a Hamiltonian shifts the action.** Adding a function `c` of time to the
Hamiltonian adds its time average `∫₀¹ c` to the action of every loop. -/
theorem hamiltonianAction_add_const (ω : SymplecticForm V) {H : ℝ → V → ℝ} {c : ℝ → ℝ}
    {x : ℝ → V} (hH : IntervalIntegrable (fun t ↦ H t (x t)) volume 0 1)
    (hc : IntervalIntegrable c volume 0 1) :
    ω.hamiltonianAction (fun t y ↦ H t y + c t) x =
      ω.hamiltonianAction H x + ∫ t in (0 : ℝ)..1, c t := by
  rw [hamiltonianAction_def, hamiltonianAction_def, intervalIntegral.integral_add hH hc, add_assoc]

/-- **Reversing time negates the action.** If the loop `x` and the Hamiltonian `H` are
`1`-periodic, the reversed loop `t ↦ x(-t)` has, for the reversed Hamiltonian
`(t, y) ↦ -H(-t, y)`, the opposite action. -/
theorem hamiltonianAction_comp_neg (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}
    (hH : Periodic H 1) (hx : Periodic x 1) :
    ω.hamiltonianAction (fun t y ↦ -H (-t) y) (fun t ↦ x (-t)) = -ω.hamiltonianAction H x := by
  have hper : Periodic (fun t ↦ H t (x t)) 1 := fun t ↦ by simp only [hH t, hx t]
  have h := hper.intervalIntegral_add_eq (-1) 0
  rw [neg_add_cancel, zero_add] at h
  simp only [hamiltonianAction_def, ω.loopArea_comp_neg hx, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (fun t ↦ H t (x t)), neg_zero, h]
  ring

/-- **Rotating a loop and its Hamiltonian preserves the action.** If the loop `x` and the
Hamiltonian `H` are `1`-periodic, the loop `t ↦ x(t + a)` has, for the Hamiltonian
`t ↦ H(t + a)`, the action of `x` for `H`. -/
theorem hamiltonianAction_comp_add_right (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}
    (hH : Periodic H 1) (hx : Periodic x 1) (a : ℝ) :
    ω.hamiltonianAction (fun t ↦ H (t + a)) (fun t ↦ x (t + a)) = ω.hamiltonianAction H x := by
  have hper : Periodic (fun t ↦ H t (x t)) 1 := fun t ↦ by simp only [hH t, hx t]
  have h := hper.intervalIntegral_add_eq a 0
  rw [zero_add, add_comm a] at h
  simp only [hamiltonianAction_def, ω.loopArea_comp_add_right hx,
    intervalIntegral.integral_comp_add_right (fun t ↦ H t (x t)), zero_add, h]

end Action

section Curvature

variable [FiniteDimensional ℝ V] {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b : ℝ}

/-- **The energy identity between two loops.** Let `u` be `C²` and the perturbation components
`K_s` and `K_t` be `C¹` on an open neighbourhood `U` of `[a, b] × [0, 1]`, with
`u(s, 1) = u(s, 0)` and `K_s(s, 1) = K_s(s, 0)` for `s ∈ [a, b]`, so that the bottom and top sides
of the rectangle are glued into a cylinder. If on the two boundary circles the `dt`-component of
`K` is a time-dependent Hamiltonian, `K_t(a, t) = H_a(t)` and `K_t(b, t) = H_b(t)`, then the Floer
energy of `u` over the rectangle is the change of action minus the integrated curvature:

`∫ E = A_{H_b}(u(b, ·)) - A_{H_a}(u(a, ·)) - ∫ R_K(u)`.

No condition is imposed on `K_s` along the two boundary circles or on `K` in the interior. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_hamiltonianCurvature
    (ω : SymplecticForm V) {Ks Kt : ℝ × ℝ → V → ℝ} {Ha Hb : ℝ → V → ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hKper : ∀ s ∈ Icc a b, Ks (s, 1) = Ks (s, 0)) (hKa : ∀ t ∈ Icc (0 : ℝ) 1, Kt (a, t) = Ha t)
    (hKb : ∀ t ∈ Icc (0 : ℝ) 1, Kt (b, t) = Hb t) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      ω.hamiltonianAction Hb (fun t ↦ u (b, t)) - ω.hamiltonianAction Ha (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := (Icc_prod_Icc _ _ _ _)
  have h := ω.integral_floerEnergyDensity hU (hu.of_le one_le_two) hKs hKt
    (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩) (hR ▸ hRU)
  rw [← hR] at h
  -- The `ds` terms along the bottom and top sides cancel, since both sides are the same loop.
  have hbot : ∫ s in a..b, Ks (s, 0) (u (s, 0)) = ∫ s in a..b, Ks (s, 1) (u (s, 1)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      rw [hKper s hs, hper s hs]
  -- The `dt` terms along the two ends are the Hamiltonian terms of the actions.
  have hend (c : ℝ) (H : ℝ → V → ℝ) (hc : ∀ t ∈ Icc (0 : ℝ) 1, Kt (c, t) = H t) :
      ∫ t in (0 : ℝ)..1, Kt (c, t) (u (c, t)) = ∫ t in (0 : ℝ)..1, H t (u (c, t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      rw [hc t ht]
  rw [h, hbot, hend a Ha hKa, hend b Hb hKb, ω.integral_symplecticForm_fderiv_eq_loopArea_sub hab
      (fun z hz ↦ hu.contDiffAt (hU.mem_nhds (hRU hz))) hper,
    hamiltonianAction_def, hamiltonianAction_def]
  ring

end Curvature

section Homotopy

variable [FiniteDimensional ℝ V] {H : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)}
  {a b : ℝ}

/-- **The energy identity of a continuation map with matching horizontal sides.** Let
`H_{(s, t)}` be a `C¹` family of Hamiltonians and let `u` be `C²` on an open neighbourhood `U` of
`[a, b] × [0, 1]`, such that the integrals of the primitive `ω(γ, γ')` along the top side
`s ↦ u(s, 1)` and along the bottom side `s ↦ u(s, 0)` agree: for instance the two sides agree, or
each lies in an isotropic subspace. For the perturbation `K = H_{(s, t)} dt`, the Floer energy of
`u` over the rectangle is the action of the path at `s = b` for `H(b, ·)`, minus the action of the
path at `s = a` for `H(a, ·)`, minus the integral of `∂_s H` along `u`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq
    (ω : SymplecticForm V) (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hside : ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      ω.hamiltonianAction (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) -
        ω.hamiltonianAction (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := (Icc_prod_Icc _ _ _ _)
  have h := ω.integral_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := H) hU (hu.of_le one_le_two)
    contDiffOn_const hH.contDiffOn (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩) (hR ▸ hRU)
  rw [← hR] at h
  simp only [intervalIntegral.integral_zero, hamiltonianCurvature_zero_left, sub_zero] at h
  -- The contributions of the two horizontal sides to the symplectic area cancel.
  rw [h, ω.integral_symplecticForm_fderiv_eq_loopArea_sub_sub_integral hab
      (fun z hz ↦ hu.contDiffAt (hU.mem_nhds (hRU hz))), hside, sub_self, mul_zero, sub_zero,
    hamiltonianAction_def, hamiltonianAction_def]
  ring

/-- **The energy identity of a continuation cylinder.** Let `H_{(s, t)}` be a `C¹` family of
Hamiltonians and let `u` be `C²` on an open neighbourhood `U` of `[a, b] × [0, 1]`, with
`u(s, 1) = u(s, 0)` for `s ∈ [a, b]`. For the perturbation `K = H_{(s, t)} dt`, the Floer energy of
`u` over the rectangle is the action of the loop at `s = b` for `H(b, ·)`, minus the action of the
loop at `s = a` for `H(a, ·)`, minus the integral of `∂_s H` along `u`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H u z =
      ω.hamiltonianAction (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) -
        ω.hamiltonianAction (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal :=
  ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq hH hU hu hab
    hRU (ω.integral_symplecticForm_deriv_eq_of_eqOn hab hper)

/-- **The action estimate along a continuation cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral`, if `u`
solves the Floer equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` on the rectangle for almost
complex structures `J_z` tamed by `ω`, then the action of the loop at `s = a` is at most the
action of the loop at `s = b` minus the integral of `∂_s H` along `u`. -/
theorem hamiltonianAction_le_hamiltonianAction_sub_integral (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z) (u z)) = 0) :
    ω.hamiltonianAction (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) ≤
      ω.hamiltonianAction (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal := by
  have h := ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral hH hU hu hab hRU
    hper
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ ω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- **The action increases along continuation cylinders of monotone homotopies.** Under the
hypotheses of `TauCeti.SymplecticForm.hamiltonianAction_le_hamiltonianAction_sub_integral`, if
every `s ↦ H_{(s, t)}(x)` is monotone, then the action of the loop at `s = a` for `H(a, ·)` is at
most that of the loop at `s = b` for `H(b, ·)`. -/
theorem hamiltonianAction_le_hamiltonianAction_of_monotone (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hH : ContDiff ℝ 1 (uncurry H)) (hmono : ∀ t x, Monotone fun s ↦ H (s, t) x) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z) (u z)) = 0) :
    ω.hamiltonianAction (fun t ↦ H (a, t)) (fun t ↦ u (a, t)) ≤
      ω.hamiltonianAction (fun t ↦ H (b, t)) (fun t ↦ u (b, t)) := by
  have h := ω.hamiltonianAction_le_hamiltonianAction_sub_integral hJ hH hU hu hab hRU hper hfloer
  -- `∂_s H` is the derivative of the monotone functions `s ↦ H_{(s, t)}(x)`.
  have hnonneg : 0 ≤ ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦ by
      rw [stdComplexLineReal_eq, fderiv_apply_mk_one_zero (u := fun w ↦ H w (u z))
        ((hH.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero z)]
      exact (hmono z.2 (u z)).deriv_nonneg
  linarith

/-- **The energy of a continuation map on the strip with matching horizontal sides.** Let
`H_{(s, t)}` be a `C¹` family of Hamiltonians and let `u` be `C²` on an open neighbourhood `U` of
`ℝ × [0, 1]`, such that over every interval `[a, b]` the integrals of the primitive `ω(γ, γ')` along
the top side `s ↦ u(s, 1)` and along the bottom side `s ↦ u(s, 0)` agree, and solving the Floer
equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` there for almost complex structures `J_z` tamed by
`ω`. Suppose that `∂_s H` is integrable along `u` and that the actions `A_{H(s, ·)}(u(s, ·))` tend
to `A₁` as `s → -∞` and to `A₂` as `s → ∞`. Then the energy of `u` is `A₂ - A₁` minus the integral
of `∂_s H` along `u`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral_of_integral_eq
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hside : ∀ a b : ℝ, a ≤ b → ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atBot
      (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atTop
      (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (A₂ - A₁ -
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) := by
  set f : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal
  set A : ℝ → ℝ := fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))
  have hRsub (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hcont := ω.continuousOn_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := H) hU
    (hu.of_le one_le_two) contDiffOn_const hH.contDiffOn
  -- On each rectangle `[-n, n] × [0, 1]` the energy identity holds, with nonnegative density.
  have hE (n : ℕ) : ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (A n - A (-n) - ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1, f z) := by
    rw [← ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq hH
        hU hu (neg_le_self n.cast_nonneg) ((hRsub n).trans hRU)
        (hside _ _ (neg_le_self n.cast_nonneg)),
      ofReal_integral_eq_lintegral_ofReal
        ((hcont.mono ((hRsub n).trans hRU)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc))
        (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
          fun z hz ↦ ω.floerEnergyDensity_zero_left_nonneg (hJ z (hRsub n hz))
            (hfloer z (hRsub n hz)))]
  exact setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral hint (.of_forall hE) hbot htop

/-- **The energy of a continuation cylinder.** Let `H_{(s, t)}` be a `C¹` family of Hamiltonians
and let `u` be `C²` on an open neighbourhood `U` of `ℝ × [0, 1]`, with `u(s, 1) = u(s, 0)` for all
`s`, solving the Floer equation `∂_s u + J_z (∂_t u - X_{H_z}(u)) = 0` there for almost complex
structures `J_z` tamed by `ω`. Suppose that `∂_s H` is integrable along `u` and that the actions
`A_{H(s, ·)}(u(s, ·))` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`. Then the energy of `u` is
`A₂ - A₁` minus the integral of `∂_s H` along `u`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z) (u z)) = 0)
    (hint : IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1))
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atBot
      (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atTop
      (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) =
      ENNReal.ofReal (A₂ - A₁ -
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal) :=
  ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral_of_integral_eq hJ hH
    hU hu hRU (fun _ _ hab ↦ ω.integral_symplecticForm_deriv_eq_of_eqOn hab fun s _ ↦ hper s)
    hfloer hint hbot htop

end Homotopy

section Energy

variable [FiniteDimensional ℝ V] {H : ℝ → V → ℝ} {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b : ℝ}

/-- **The energy identity with matching horizontal sides.** Let `H` be a `C¹` time-dependent
Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of `[a, b] × [0, 1]`, such that the
integrals of the primitive `ω(γ, γ')` along the top side `s ↦ u(s, 1)` and along the bottom side
`s ↦ u(s, 0)` agree: for instance the two sides agree, or each lies in an isotropic subspace. For
the cylindrical perturbation `K = H_t dt`, the Floer energy of `u` over the rectangle is the action
of the path at `s = b` minus the action of the path at `s = a`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hside : ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) := by
  -- A cylindrical family does not depend on `s`.
  simpa only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, sub_zero] using
    ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_of_integral_eq
      (H := fun w ↦ H w.2) (contDiff_uncurry_cylindrical hH) hU hu hab hRU hside

/-- **The energy identity for a cylindrical perturbation.** Let `H` be a `C¹` time-dependent
Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of `[a, b] × [0, 1]`, with
`u(s, 1) = u(s, 0)` for `s ∈ [a, b]`. For the cylindrical perturbation `K = H_t dt`, the Floer
energy of `u` over the rectangle is the action of the loop at `s = b` minus the action of the loop
at `s = a`. -/
theorem integral_floerEnergyDensity_eq_hamiltonianAction_sub (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) :=
  ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq hH hU hu hab hRU
    (ω.integral_symplecticForm_deriv_eq_of_eqOn hab hper)

/-- **Windows of heights at which the loops are close to a loop have small energy.** Let `u` be a
`C²` map with closed loops, and suppose that, along a filter `l` of heights `s`, the loops `u(s, ·)`
converge uniformly to a loop `x` and their actions converge. For `δ > 0` there is a set `S ∈ l` such
that on each window `[a, b] ⊆ S` the map is `δ`-close to `x` and has energy at most `δ`: the energy
of the window is the difference of the actions of its two sides. -/
theorem exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le (ω : SymplecticForm V)
    (hu : ContDiff ℝ 2 u) (huper : ∀ s, u (s, 1) = u (s, 0)) (hH : ContDiff ℝ 1 (uncurry H))
    {x : ℝ → V} {l : Filter ℝ} {c δ : ℝ}
    (hx : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hc : Tendsto (fun s ↦ ω.hamiltonianAction H fun t ↦ u (s, t)) l (𝓝 c)) (hδ : 0 < δ) :
    ∃ S ∈ l, ∀ a b, Icc a b ⊆ S → (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u z ≤ δ := by
  refine ⟨_, (Metric.tendstoUniformly_iff.1 hx δ hδ).and
    (hc.eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))), fun a b hab ↦
      ⟨fun z hz ↦ by simpa [dist_eq_norm'] using ((hab hz.1).1 z.2).le, ?_⟩⟩
  rcases le_or_gt a b with hab' | hab'
  · rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hH isOpen_univ
      hu.contDiffOn hab' (subset_univ _) (fun s _ ↦ huper s)]
    have ha := Real.dist_eq _ _ ▸ (hab (left_mem_Icc.2 hab')).2
    have hb := Real.dist_eq _ _ ▸ (hab (right_mem_Icc.2 hab')).2
    linarith [abs_le.1 ha, abs_le.1 hb]
  · simpa [Icc_eq_empty hab'.not_ge] using hδ.le

/-- **The energy identity in slices, with matching horizontal sides.** Under the hypotheses of
`SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq`, the energy
`∫₀¹ e(r, t) dt` of the slice at `r` is integrable over `[a, b]`, and its integral is the change
`A_H(u(b, ·)) - A_H(u(a, ·))` of the action. -/
theorem integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_integral_eq
    (ω : SymplecticForm V) (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hside : ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s)) :
    IntegrableOn (fun r ↦ ∫ t in Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (r, t)) (Icc a b) ∧
      ∫ r in Icc a b, ∫ t in Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (r, t) =
        ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) := by
  have hRint := ω.integrableOn_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) hU
    (hu.of_le one_le_two) contDiffOn_const (contDiff_uncurry_cylindrical hH).contDiffOn
    (isCompact_Icc.prod isCompact_Icc) hRU
  refine ⟨integrableOn_setIntegral_slice hRint, ?_⟩
  rw [setIntegral_setIntegral_slice_eq_setIntegral_rect hRint]
  exact ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq hH hU hu hab hRU hside

/-- **The energy identity in slices.** Let `u` be a `C²` map on an open set containing
`[a, b] × [0, 1]` whose loops satisfy `u(s, 1) = u(s, 0)`, and let `H` be a `C¹` Hamiltonian. For
the cylindrical perturbation `K = H_t dt`, the energy `∫₀¹ e(r, t) dt` of the slice at `r` is
integrable over `[a, b]`, and its integral is the change `A_H(u(b, ·)) - A_H(u(a, ·))` of the
action. This is `TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub` read
through Fubini's theorem. -/
theorem integrableOn_and_integral_setIntegral_floerEnergyDensity_eq (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) :
    IntegrableOn (fun r ↦ ∫ t in Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (r, t)) (Icc a b) ∧
      ∫ r in Icc a b, ∫ t in Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (r, t) =
        ω.hamiltonianAction H (fun t ↦ u (b, t)) - ω.hamiltonianAction H (fun t ↦ u (a, t)) :=
  ω.integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_integral_eq hH hU hu hab hRU
    (ω.integral_symplecticForm_deriv_eq_of_eqOn hab hper)

/-- **The derivative of the action along a cylinder is the energy of the slice.** Let `u` be a `C²`
map of the strip with `u(s, 1) = u(s, 0)`. Then the action of the loop `u(s, ·)` is differentiable
in `s`, with derivative the integral over `{s} × [0, 1]` of the Floer energy density of `u` for the
Hamiltonian `H`. This is the differential form of the energy identity, and `u` need not solve the
Floer equation. -/
theorem hasDerivAt_hamiltonianAction_slice (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {u : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (hper : ∀ s, u (s, 1) = u (s, 0)) (s : ℝ) :
    HasDerivAt (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t)))
      (∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) s := by
  have hec : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
      (hu.of_le one_le_two).contDiffOn contDiffOn_const
        (contDiff_uncurry_cylindrical hH).contDiffOn)
  have hgc : Continuous fun s ↦ ∫ t in Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) hec 0 1
  -- Near `s` the action is its value at `s - 1` plus the integral of the slice energies.
  have hFTC := (hgc.integral_hasStrictDerivAt (s - 1) s).hasDerivAt.const_add
    (ω.hamiltonianAction H fun t ↦ u (s - 1, t))
  refine hFTC.congr_of_eventuallyEq ((lt_mem_nhds (sub_one_lt s)).mono fun r hr ↦ ?_)
  have h := (ω.integrableOn_and_integral_setIntegral_floerEnergyDensity_eq hH isOpen_univ
    hu.contDiffOn hr.le (subset_univ _) fun s _ ↦ hper s).2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le] at h
  simp only [h, add_sub_cancel]

/-- The Floer energy density of a solution of the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` for the cylindrical perturbation `K = H_t dt` is
nonnegative when `J` is tamed by `ω`. -/
theorem floerEnergyDensity_cylindrical_nonneg (ω : SymplecticForm V) {J : AlmostComplexStructure V}
    (hJ : ω.Tames J) {z : ℝ × ℝ}
    (hfloer : fderiv ℝ u z stdComplexLineReal +
      J (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z :=
  ω.floerEnergyDensity_zero_left_nonneg hJ hfloer

/-- **The action increases along Floer solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`, if `u` solves the
Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the rectangle for almost complex
structures `J z` tamed by `ω`, which may depend on the domain point, then the action of the loop at
`s = a` is at most that of the loop at `s = b`. -/
theorem hamiltonianAction_le_hamiltonianAction (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ω.hamiltonianAction H (fun t ↦ u (a, t)) ≤ ω.hamiltonianAction H (fun t ↦ u (b, t)) :=
  ω.hamiltonianAction_le_hamiltonianAction_of_monotone (H := fun w ↦ H w.2) hJ
    (contDiff_uncurry_cylindrical hH) (fun _ _ _ _ _ ↦ le_rfl) hU hu hab hRU hper hfloer

/-- **The energy of a Floer solution over a rectangle, with matching horizontal sides.** Under the
hypotheses of `SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq`,
if `u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the rectangle for almost
complex structures `J z` tamed by `ω`, then the Floer energy of `u` over `[a, b] × [0, 1]`, as the
lower Lebesgue integral of its nonnegative energy density, is the increase
`A_H(u(b, ·)) - A_H(u(a, ·))` of the action. -/
theorem setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_integral_eq
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z)) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hside : ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫⁻ z in Icc a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (ω.hamiltonianAction H (fun t ↦ u (b, t)) -
        ω.hamiltonianAction H (fun t ↦ u (a, t))) := by
  rw [← ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq hH hU hu hab hRU
      hside, ofReal_integral_eq_lintegral_ofReal
      (ω.integrableOn_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) hU
        (hu.of_le one_le_two) contDiffOn_const (contDiff_uncurry_cylindrical hH).contDiffOn
        (isCompact_Icc.prod isCompact_Icc) hRU)
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
        fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz))]

/-- **The energy of a Floer solution over a rectangle.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_hamiltonianAction`, with the Floer equation stated as
complex linearity of the perturbed derivative, the Floer energy of `u` over `[a, b] × [0, 1]`, as
the lower Lebesgue integral of its nonnegative energy density, is the increase
`A_H(u(b, ·)) - A_H(u(a, ·))` of the action. -/
theorem setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hH : ContDiff ℝ 1 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫⁻ z in Icc a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (ω.hamiltonianAction H (fun t ↦ u (b, t)) -
        ω.hamiltonianAction H (fun t ↦ u (a, t))) :=
  ω.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_integral_eq hJ hH hU hu hab
    hRU (ω.integral_symplecticForm_deriv_eq_of_eqOn hab hper) hfloer

/-- **The action increases along a Floer solution with matching horizontal sides.** Let `S` be an
open interval of `s`-values, for instance a half-line `s > a`, and let `u` be a `C²` solution of the
Floer equation on `S × [0, 1]` with tame almost complex structures, such that over every interval
`[s₁, s₂] ⊆ S` the integrals of the primitive `ω(γ, γ')` along the two horizontal sides agree. Then
the action `A_H(u(s, ·))` of the path at `s` is monotone in `s ∈ S`. -/
theorem monotoneOn_hamiltonianAction_of_floer_of_integral_eq (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} {S : Set ℝ} (hS : IsOpen S) [S.OrdConnected]
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (S ×ˢ univ))
    (hside : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≤ s₂ →
      ∫ s in s₁..s₂, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
        ∫ s in s₁..s₂, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hJ : ∀ z ∈ S ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ S ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) S := by
  intro s₁ hs₁ s₂ hs₂ hs
  have hR : Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1 ⊆ S ×ˢ Icc 0 1 :=
    Set.prod_mono (Set.Icc_subset S hs₁ hs₂) le_rfl
  -- The energy of the rectangle `[s₁, s₂] × [0, 1]` is nonnegative.
  have h := ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_of_integral_eq hH
    (hS.prod isOpen_univ) hu hs (hR.trans (Set.prod_mono le_rfl (subset_univ _)))
    (hside s₁ hs₁ s₂ hs₂ hs)
  have h0 : 0 ≤ ∫ z in Icc s₁ s₂ ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z (hR hz)) (hfloer z (hR hz))
  simp only
  linarith

/-- **The action increases along a Floer solution.** Let `S` be an open interval of `s`-values,
for instance a half-line `s > a` or `s < a`, and let `u` be a `C²` solution of the Floer equation on
`S × [0, 1]` with `1`-periodic loops and tame almost complex structures. Then the action
`A_H(u(s, ·))` of the loop at `s` is monotone in `s ∈ S`. -/
theorem monotoneOn_hamiltonianAction_of_floer (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} {S : Set ℝ} (hS : IsOpen S) [S.OrdConnected]
    (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiffOn ℝ 2 u (S ×ˢ univ))
    (hper : ∀ s ∈ S, Periodic (fun t ↦ u (s, t)) 1)
    (hJ : ∀ z ∈ S ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ S ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    MonotoneOn (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) S :=
  ω.monotoneOn_hamiltonianAction_of_floer_of_integral_eq hS hH hu
    (fun _ hs₁ _ hs₂ h ↦ ω.integral_symplecticForm_deriv_eq_of_eqOn h fun s hs ↦ by
      simpa using hper s (Set.Icc_subset S hs₁ hs₂ hs) 0) hJ hfloer

/-- **The action increases along a Floer solution on the whole cylinder.** Let `u` be a `C²`
solution of the Floer equation on `ℝ × [0, 1]` with `1`-periodic loops and tame almost complex
structures. Then the action `A_H(u(s, ·))` of the loop at `s` is monotone in `s`. -/
theorem monotone_hamiltonianAction_of_floer (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiff ℝ 2 u)
    (hper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    Monotone fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t)) :=
  monotoneOn_univ.1 <| ω.monotoneOn_hamiltonianAction_of_floer isOpen_univ hH hu.contDiffOn
    (fun s _ ↦ hper s) hJ hfloer

/-- **The energy of a Floer cylinder is at most the action increase over a larger window.** Let
`u` be a `C²` solution of the Floer equation on `ℝ × [0, 1]` with `1`-periodic loops and tame
almost complex structures. Then the energy of `u` over `[a, b] × [0, 1]` is at most the increase
`A_H(u(b', ·)) - A_H(u(a', ·))` of the action over any larger window `[a', b'] ⊇ [a, b]`, by
`SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub` and
`SymplecticForm.monotone_hamiltonianAction_of_floer`. -/
theorem integral_floerEnergyDensity_le_hamiltonianAction_sub (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hH : ContDiff ℝ 1 (uncurry H)) (hu : ContDiff ℝ 2 u)
    (hper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a' b' : ℝ} (hab : a ≤ b) (ha : a' ≤ a) (hb : b ≤ b') :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
      ω.hamiltonianAction H (fun t ↦ u (b', t)) - ω.hamiltonianAction H (fun t ↦ u (a', t)) := by
  have hmono := ω.monotone_hamiltonianAction_of_floer hH hu hper hJ hfloer
  rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hH isOpen_univ hu.contDiffOn hab
    (subset_univ _) fun s _ ↦ by simpa using hper s 0]
  linarith [hmono ha, hmono hb]

/-- **The energy of a Floer half-strip with matching horizontal sides.** Let `u` be a `C²` solution
of the Floer equation on `(a, ∞) × [0, 1]` with tame almost complex structures, such that over every
interval `[s₁, s₂] ⊆ (a, ∞)` the integrals of the primitive `ω(γ, γ')` along the two horizontal
sides agree. If the actions `A_H(u(s, ·))` tend to `A` as `s → ∞`, then for `b > a` the energy of
`u` over `[b, ∞) × [0, 1]` is `A - A_H(u(b, ·))`. -/
theorem setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_integral_eq
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V} (hH : ContDiff ℝ 1 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hside : ∀ s₁ s₂, a < s₁ → s₁ ≤ s₂ →
      ∫ s in s₁..s₂, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
        ∫ s in s₁..s₂, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {b A : ℝ} (hb : a < b)
    (hA : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 A)) :
    ∫⁻ z in Ici b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A - ω.hamiltonianAction H (fun t ↦ u (b, t))) := by
  have hRsub (n : ℕ) : Icc b (b + n) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    Set.prod_mono (fun s h ↦ hb.trans_le h.1) le_rfl
  -- Exhaust the half-strip by the rectangles `[b, b + n] × [0, 1]`, on which the energy is the
  -- change of action.
  exact setLIntegral_Ici_prod_eq_ofReal_of_tendsto (Eventually.of_forall fun n ↦
    ω.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_integral_eq
      (fun z hz ↦ hJ z (hRsub n hz)) hH (isOpen_Ioi.prod isOpen_univ) hu
      (le_add_of_nonneg_right n.cast_nonneg)
      ((hRsub n).trans (Set.prod_mono le_rfl (subset_univ _)))
      (hside b (b + n) hb (le_add_of_nonneg_right n.cast_nonneg))
      fun z hz ↦ hfloer z (hRsub n hz)) hA

/-- **The energy of a Floer solution on the strip with matching horizontal sides.** Let `H` be a
`C¹` time-dependent Hamiltonian and let `u` be `C²` on an open neighbourhood `U` of `ℝ × [0, 1]`,
such that over every interval `[a, b]` the integrals of the primitive `ω(γ, γ')` along the top side
`s ↦ u(s, 1)` and along the bottom side `s ↦ u(s, 0)` agree, for instance because each lies in an
isotropic subspace, and solving the Floer equation `∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` there for
almost complex structures `J_z` tamed by `ω`. If the actions of the paths `t ↦ u(s, t)` tend to
`A₁` as `s → -∞` and to `A₂` as `s → ∞`, then the energy of `u` is `A₂ - A₁`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_integral_eq
    (ω : SymplecticForm V) {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z)) (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hside : ∀ a b : ℝ, a ≤ b → ∫ s in a..b, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
      ∫ s in a..b, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A₂ - A₁) := by
  simpa only [fderiv_cylindrical_apply_stdComplexLineReal, integral_zero, sub_zero] using
    ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral_of_integral_eq
      (H := fun w ↦ H w.2) hJ (contDiff_uncurry_cylindrical hH) hU hu hRU hside hfloer
      (by simp only [fderiv_cylindrical_apply_stdComplexLineReal]; exact integrableOn_zero) hbot
      htop

/-- **The energy of a Floer cylinder.** Let `H` be a `C¹` time-dependent Hamiltonian and let `u`
be `C²` on an open neighbourhood `U` of `ℝ × [0, 1]`, with `u(s, 1) = u(s, 0)` for all `s`,
solving the Floer equation `∂_s u + J_z (∂_t u - X_{H_t}(u)) = 0` there for almost complex
structures `J_z` tamed by `ω`, which may depend on the domain point. If the actions of the loops
`t ↦ u(s, t)` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`, then the energy of `u` is
`A₂ - A₁`. -/
theorem lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction (ω : SymplecticForm V)
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hH : ContDiff ℝ 1 (uncurry H))
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ u z stdComplexLineReal +
      J z (fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)) = 0)
    {A₁ A₂ : ℝ}
    (hbot : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot (𝓝 A₁))
    (htop : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (A₂ - A₁) :=
  ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_of_integral_eq hJ hH hU hu hRU
    (fun _ _ hab ↦ ω.integral_symplecticForm_deriv_eq_of_eqOn hab fun s _ ↦ hper s) hfloer hbot htop

end Energy

section Expansion

variable [FiniteDimensional ℝ V] {H : ℝ → V → ℝ} {x : ℝ → V}

open intervalIntegral in
/-- **The action near a critical path.** Let `x` be an orbit of the Hamiltonian vector field of a
`C¹` Hamiltonian `H`, and let `γ` be a path with continuous derivative `γ'` whose endpoint terms
`ω(x, γ - x)` agree at `t = 0` and `t = 1`, as for loops, or for paths from an isotropic subspace
`L₀` to an isotropic subspace `L₁` when `x` also runs from `L₀` to `L₁`. Then the action difference
has no term linear in `ξ = γ - x`:
`A_H(γ) - A_H(x) = ∫₀¹ (½ ω(ξ, ξ') + H_t(γ) - H_t(x) - dH_t(x) ξ) dt`. -/
theorem hamiltonianAction_sub_hamiltonianAction_eq_integral_of_apply_eq (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    {γ γ' : ℝ → V} (hγ' : Continuous γ') (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hend : ω (x 1) (γ 1 - x 1) = ω (x 0) (γ 0 - x 0)) :
    ω.hamiltonianAction H γ - ω.hamiltonianAction H x =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) *
        ω (γ t - x t) (γ' t - ω.hamiltonianVectorField (H t) (x t)) +
        (H t (γ t) - H t (x t) - fderiv ℝ (H t) (x t) (γ t - x t))) := by
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  set ξ : ℝ → V := fun t ↦ γ t - x t with hξdef
  set ξ' : ℝ → V := fun t ↦ γ' t - X t (x t) with hξ'def
  simp only [← ω.apply_hamiltonianVectorField]
  have hXc : Continuous (uncurry X) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hXcomp {p : ℝ → V} (hp : Continuous p) : Continuous fun t ↦ X t (p t) :=
    hXc.comp (continuous_id.prodMk hp)
  have hHcomp {p : ℝ → V} (hp : Continuous p) : Continuous fun t ↦ H t (p t) :=
    hH.continuous.comp (continuous_id.prodMk hp)
  have hξc : Continuous ξ := hγc.sub hxc
  have hξ'c : Continuous ξ' := hγ'.sub (hXcomp hxc)
  -- The derivative of `ω(x, ξ)` integrates to zero over `[0, 1]`.
  have i₆ : IntervalIntegrable (fun t ↦ ω (X t (x t)) (ξ t) + ω (x t) (ξ' t)) volume 0 1 :=
    ((ω.continuous_apply_comp (hXcomp hxc) hξc).add
      (ω.continuous_apply_comp hxc hξ'c)).intervalIntegrable _ _
  have hφ : ∫ t in (0 : ℝ)..1, (ω (X t (x t)) (ξ t) + ω (x t) (ξ' t)) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t ↦ ω (x t) (ξ t))
      (fun t _ ↦ ω.hasDerivAt_apply_comp (hx t) ((hγ t).sub (hx t))) i₆]
    simp only [hξdef, hend, sub_self]
  -- Pointwise, the action density differs from the claimed integrand by half that derivative.
  have hpt (t : ℝ) : (1 / 2 : ℝ) * ω (γ t) (γ' t) + H t (γ t) -
      ((1 / 2 : ℝ) * ω (x t) (X t (x t)) + H t (x t)) =
      ((1 / 2 : ℝ) * ω (ξ t) (ξ' t) + (H t (γ t) - H t (x t) - ω (X t (x t)) (ξ t))) +
        (1 / 2 : ℝ) * (ω (X t (x t)) (ξ t) + ω (x t) (ξ' t)) := by
    have hγt : γ t = x t + ξ t := by simp [hξdef]
    have hγ't : γ' t = X t (x t) + ξ' t := by simp [hξ'def]
    have hskew : ω (ξ t) (X t (x t)) = -ω (X t (x t)) (ξ t) := (ω.neg_eq _ _).symm
    simp only [hγt, hγ't, map_add, LinearMap.add_apply] at hskew ⊢
    linear_combination (1 / 2 : ℝ) * hskew
  have hdγ : deriv γ = γ' := funext fun t ↦ (hγ t).deriv
  have hdx : deriv x = fun t ↦ X t (x t) := funext fun t ↦ (hx t).deriv
  have i₁ := (ω.continuous_apply_comp hγc hγ').intervalIntegrable (μ := volume) 0 1
  have i₂ := (hHcomp hγc).intervalIntegrable (μ := volume) 0 1
  have i₃ := (ω.continuous_apply_comp hxc (hXcomp hxc)).intervalIntegrable (μ := volume) 0 1
  have i₄ := (hHcomp hxc).intervalIntegrable (μ := volume) 0 1
  have i₅ : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ω (ξ t) (ξ' t) +
      (H t (γ t) - H t (x t) - ω (X t (x t)) (ξ t))) volume 0 1 :=
    ((continuous_const.mul (ω.continuous_apply_comp hξc hξ'c)).add
      (((hHcomp hγc).sub (hHcomp hxc)).sub
        (ω.continuous_apply_comp (hXcomp hxc) hξc))).intervalIntegrable _ _
  have h := integral_congr (μ := volume) (a := 0) (b := 1) fun t _ ↦ hpt t
  rw [integral_sub ((i₁.const_mul _).add i₂) ((i₃.const_mul _).add i₄), integral_add i₅
    (i₆.const_mul _), integral_add (i₁.const_mul _) i₂, integral_add (i₃.const_mul _) i₄,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hφ] at h
  rw [hamiltonianAction_def, hamiltonianAction_def, loopArea_def, loopArea_def, hdγ, hdx]
  linear_combination h

/-- **The action near a critical loop.** Let `x` be an orbit of the Hamiltonian vector field of a
`C¹` Hamiltonian `H` with `x 1 = x 0`, and let `γ` be a loop with continuous derivative `γ'` and
`γ 1 = γ 0`. Since `x` is a critical point of the action, the action difference has no term linear
in `ξ = γ - x`:
`A_H(γ) - A_H(x) = ∫₀¹ (½ ω(ξ, ξ') + H_t(γ) - H_t(x) - dH_t(x) ξ) dt`. -/
theorem hamiltonianAction_sub_hamiltonianAction_eq_integral (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    {γ γ' : ℝ → V} (hγ' : Continuous γ') (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ1 : γ 1 = γ 0) :
    ω.hamiltonianAction H γ - ω.hamiltonianAction H x =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) *
        ω (γ t - x t) (γ' t - ω.hamiltonianVectorField (H t) (x t)) +
        (H t (γ t) - H t (x t) - fderiv ℝ (H t) (x t) (γ t - x t))) :=
  ω.hamiltonianAction_sub_hamiltonianAction_eq_integral_of_apply_eq hH hx hγ' hγ (by
    rw [hx1, hγ1])

end Expansion

section Slices

variable [FiniteDimensional ℝ V] {H : ℝ → V → ℝ}

/-- **The action of the loops of a `C¹` map is continuous.** For a continuous time-dependent
Hamiltonian `H` and a `C¹` map `u`, the action `A_H(u(s, ·))` of the loop at `s` depends
continuously on `s`. -/
theorem continuous_hamiltonianAction_slice (ω : SymplecticForm V) (hH : Continuous (uncurry H))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) :
    Continuous fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t)) := by
  -- The derivative of the loop at `s` is the derivative of `u` in the direction `(0, 1)`.
  have hd (s t : ℝ) : deriv (fun t ↦ u (s, t)) t = fderiv ℝ u (s, t) (0, 1) :=
    (hasDerivAt_slice_right ((hu.differentiable one_ne_zero) (s, t))).deriv
  simp only [hamiltonianAction_def, loopArea_def, hd]
  refine (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ ω (u (s, t)) (fderiv ℝ u (s, t) (0, 1))) ?_ 0 1)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t ↦ H t (u (s, t))) ?_ 0 1)
  · exact ω.continuous_apply_comp hu.continuous
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  · exact hH.comp (continuous_snd.prodMk hu.continuous)

/-- **The action of the loops of a `C¹` map takes all intermediate values.** For a continuous
time-dependent Hamiltonian `H` and a map `u` that is `C¹` on `S × ℝ` for an interval `S`, the action
`A_H(u(σ, ·))` takes, at some `σ ∈ S`, every value between the actions of two loops at heights in
`S`. -/
theorem exists_hamiltonianAction_slice_eq (ω : SymplecticForm V) (hH : Continuous (uncurry H))
    {S : Set ℝ} [hSc : S.OrdConnected] {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (S ×ˢ univ))
    {s s' c : ℝ} (hs : s ∈ S) (hs' : s' ∈ S)
    (hsc : ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ c)
    (hcs' : c ≤ ω.hamiltonianAction H (fun t ↦ u (s', t))) :
    ∃ σ ∈ S, ω.hamiltonianAction H (fun t ↦ u (σ, t)) = c := by
  -- A smooth step from `s` to `s'` makes `u` a map on the plane.
  set γ : ℝ → ℝ := fun r ↦ s + Real.smoothTransition r * (s' - s)
  have hγS (r : ℝ) : γ r ∈ S := hSc.uIcc_subset hs hs' (by
    rw [← segment_eq_uIcc]
    exact ⟨1 - Real.smoothTransition r, Real.smoothTransition r,
      sub_nonneg.2 (Real.smoothTransition.le_one r), Real.smoothTransition.nonneg r, by ring,
      by simp only [γ, smul_eq_mul]; ring⟩)
  have hγ : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (γ z.1, z.2) :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).prodMk contDiff_snd
  have hcont : Continuous fun r ↦ ω.hamiltonianAction H (fun t ↦ u (γ r, t)) :=
    ω.continuous_hamiltonianAction_slice hH (u := fun z ↦ u (γ z.1, z.2))
      (contDiffOn_univ.1 (hu.comp hγ.contDiffOn fun z _ ↦ ⟨hγS z.1, mem_univ _⟩))
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨0, by simpa [γ] using hsc⟩ ⟨1, by simpa [γ] using hcs'⟩
  exact ⟨γ r, hγS r, hr⟩

/-- **A bound for the action of a loop.** Let `x` be a loop with `x 1 = x 0`, differentiable at
every point of `[0, 1]` with derivative continuous there. If `‖x t‖ ≤ R`, `‖x' t‖ ≤ L` and
`|H_t(x t)| ≤ B` for `t ∈ [0, 1]`, then `|A_H(x)| ≤ ‖ω‖ L R + B`. -/
theorem abs_hamiltonianAction_le (ω : SymplecticForm V) {x : ℝ → V} {R L B : ℝ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ x t) (hx' : ContinuousOn (deriv x) (Icc 0 1))
    (hx₁ : x 1 = x 0) (hxL : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv x t‖ ≤ L)
    (hxR : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ≤ R) (hB : ∀ t ∈ Icc (0 : ℝ) 1, |H t (x t)| ≤ B) :
    |ω.hamiltonianAction H x| ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * L * R + B := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hxL 0 ⟨le_rfl, zero_le_one⟩)
  -- The area is compared with that of the constant loop at `0`, which vanishes.
  have harea := ω.abs_loopArea_sub_loopArea_le (y := fun _ ↦ 0) hx
    (fun _ _ ↦ differentiableAt_const _) hx' (by simpa using continuousOn_const) hx₁ rfl hxL
    (fun _ _ ↦ by simpa using hL) fun t ht ↦ by simpa using hxR t ht
  rw [loopArea_const, sub_zero] at harea
  have hHint : |∫ t in (0 : ℝ)..1, H t (x t)| ≤ B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t ↦ H t (x t)) (C := B) fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact hB t (by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht)
    simpa using h
  rw [hamiltonianAction_def]
  exact (abs_add_le _ _).trans (add_le_add harea hHint)

/-- **A uniform bound for the actions of the loops of Lipschitz maps.** For a continuous
time-dependent Hamiltonian `H` and a compact set `K`, the actions of the loops of an `L`-Lipschitz
`C¹` map `u` with `1`-periodic loops in `K` are bounded, uniformly in `u`. -/
theorem exists_forall_abs_hamiltonianAction_le (ω : SymplecticForm V)
    (hH : Continuous (uncurry H)) {K : Set V} (hK : IsCompact K) (L : NNReal) :
    ∃ B, ∀ {u : ℝ × ℝ → V}, ContDiff ℝ 1 u → (∀ s, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z, u z ∈ K) → LipschitzWith L u →
        ∀ s, |ω.hamiltonianAction H (fun t ↦ u (s, t))| ≤ B := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨‖ω.toBilinForm.toContinuousBilinearMap‖ * L * R + C,
    fun {u} hu hper huK hL s ↦ ω.abs_hamiltonianAction_le ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun t _ ↦
      (hasDerivAt_slice_right ((hu.differentiable one_ne_zero) (s, t))).differentiableAt
  · exact hu.contDiffOn.continuousOn_deriv_slice_right isOpen_univ fun _ _ ↦ mem_univ _
  · simpa using hper s 0
  · exact fun t _ ↦ (norm_deriv_slice_right_le ((hu.differentiable one_ne_zero) (s, t))).trans
      (norm_fderiv_le_of_lipschitz ℝ hL)
  · exact fun t _ ↦ hR _ (huK _)
  · exact fun t ht ↦ by simpa [← Real.norm_eq_abs] using hC (t, u (s, t)) ⟨ht, huK _⟩

/-- On a compact set the integrand of the action is at most linear in the defect `x' - X_H(x)` of
the Hamilton equation. -/
private theorem exists_forall_abs_action_integrand_le (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {B : Set V} (hB : IsCompact B) :
    ∃ P Q : ℝ, 0 ≤ P ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, ∀ v : V,
      |1 / 2 * ω x v + H t x| ≤ P * ‖v - ω.hamiltonianVectorField (H t) x‖ + Q := by
  have hXc : Continuous fun w : ℝ × V ↦ ω.hamiltonianVectorField (H w.1) w.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hH).continuous
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨h, hh⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨X, hX⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn hXc.continuousOn
  set P := ‖ω.toBilinForm.toContinuousBilinearMap‖ * max R 0
  have hP : 0 ≤ P := by positivity
  refine ⟨P, P * X + h, hP, fun t ht x hx v ↦ ?_⟩
  have h1 : ‖v‖ ≤ ‖v - ω.hamiltonianVectorField (H t) x‖ + X := by
    linarith [norm_le_norm_sub_add v (ω.hamiltonianVectorField (H t) x), hX (t, x) ⟨ht, hx⟩]
  have h2 : |ω x v| ≤ P * ‖v‖ :=
    (ω.abs_apply_le_opNorm_mul_norm_mul_norm _ _).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hR _ hx).trans (le_max_left _ _)) (by positivity))
      (norm_nonneg _)
  have h3 : |H t x| ≤ h := hh (t, x) ⟨ht, hx⟩
  have h4 := mul_le_mul_of_nonneg_left h1 hP
  calc _ ≤ |1 / 2 * ω x v| + |H t x| := abs_add_le _ _
    _ = 1 / 2 * |ω x v| + |H t x| := by rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ _ := by nlinarith [abs_nonneg (ω x v)]

/-- **A quadratic isoperimetric inequality for the action.** Let `H` be a `C¹` time-dependent
Hamiltonian and `B` a compact set. There is a constant `C ≥ 0` such that every loop `x` in `B` with
continuous derivative `x'` satisfies `A_H(x) ^ 2 ≤ C (1 + ∫₀¹ ‖x' - X_{H_t}(x)‖ ^ 2 dt)`. No
condition is imposed at the endpoints of `[0, 1]`, or on the orbits of `H`. -/
theorem exists_forall_sq_hamiltonianAction_le (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {B : Set V} (hB : IsCompact B) :
    ∃ C, 0 ≤ C ∧ ∀ {x x' : ℝ → V}, Continuous x' → (∀ t, HasDerivAt x (x' t) t) →
      (∀ t, x t ∈ B) → ω.hamiltonianAction H x ^ 2 ≤
        C * (1 + ∫ t in (0 : ℝ)..1, ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ ^ 2) := by
  have hXc : Continuous fun w : ℝ × V ↦ ω.hamiltonianVectorField (H w.1) w.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hH).continuous
  obtain ⟨P, Q, hP, hPQ⟩ := ω.exists_forall_abs_action_integrand_le hH hB
  refine ⟨2 * P ^ 2 + 2 * Q ^ 2, by positivity, fun {x x'} hx' hx hxB ↦ ?_⟩
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hdc : Continuous fun t ↦ x' t - ω.hamiltonianVectorField (H t) (x t) :=
    hx'.sub (hXc.comp (continuous_id.prodMk hxc))
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |1 / 2 * ω (x t) (x' t) + H t (x t)| ≤
      P * ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ + Q := hPQ t ht _ (hxB t) _
  have hac : Continuous fun t ↦ 1 / 2 * ω (x t) (x' t) :=
    continuous_const.mul (ω.continuous_apply_comp hxc hx')
  have hHc : Continuous fun t ↦ H t (x t) := hH.continuous.comp (continuous_id.prodMk hxc)
  have hA : ω.hamiltonianAction H x =
      ∫ t in (0 : ℝ)..1, (1 / 2 * ω (x t) (x' t) + H t (x t)) := by
    rw [intervalIntegral.integral_add (hac.intervalIntegrable _ _)
      (hHc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hamiltonianAction_def,
      loopArea_def]
    simp only [(hx _).deriv]
  set I := ∫ t in (0 : ℝ)..1, ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ ^ 2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  have hdn : Continuous fun t ↦ P * ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ :=
    continuous_const.mul hdc.norm
  have hdq : Continuous fun t ↦ P * ‖x' t - ω.hamiltonianVectorField (H t) (x t)‖ + Q :=
    hdn.add continuous_const
  have hbound : |ω.hamiltonianAction H x| ≤ P * √I + Q := by
    rw [hA]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((hac.add hHc).abs.intervalIntegrable _ _)
      (hdq.intervalIntegrable _ _) hpt).trans ?_
    rw [intervalIntegral.integral_add (hdn.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_smul]
    gcongr
    simpa using integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
      ((hdc.norm.pow 2).intervalIntegrable 0 1)
  calc _ = |ω.hamiltonianAction H x| ^ 2 := (sq_abs _).symm
    _ ≤ (P * √I + Q) ^ 2 := by gcongr
    _ ≤ 2 * P ^ 2 * √I ^ 2 + 2 * Q ^ 2 := by nlinarith [sq_nonneg (P * √I - Q)]
    _ = 2 * P ^ 2 * I + 2 * Q ^ 2 := by rw [Real.sq_sqrt hI]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg Q) hI, sq_nonneg P]

end Slices

section Continuity

variable [FiniteDimensional ℝ V] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {H : ℝ → V → ℝ} {x : ι → ℝ → V} {x₀ : ℝ → V}

/-- **The action is continuous for uniform `C¹` convergence of loops.** Let `H` be a continuous
time-dependent Hamiltonian. If the loops `x i` and their derivatives are eventually continuous on
`[0, 1]` and converge uniformly there to `x₀` and to the derivative of `x₀`, then the actions of the
`x i` converge to the action of `x₀`. -/
theorem tendsto_hamiltonianAction (ω : SymplecticForm V) (hH : Continuous (uncurry H))
    (hx : ∀ᶠ i in l, ContinuousOn (x i) (Icc 0 1))
    (hdx : ∀ᶠ i in l, ContinuousOn (deriv (x i)) (Icc 0 1))
    (hlim : TendstoUniformlyOn x x₀ l (Icc 0 1))
    (hdlim : TendstoUniformlyOn (fun i ↦ deriv (x i)) (deriv x₀) l (Icc 0 1)) :
    Tendsto (fun i ↦ ω.hamiltonianAction H (x i)) l (𝓝 (ω.hamiltonianAction H x₀)) := by
  -- The pairs `(x(t), x'(t))` converge uniformly on `[0, 1]`, so the integrands of the symplectic
  -- area and of the Hamiltonian term, continuous functions of `t` and of the pair, converge.
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx hdx hlim hdlim
  have hP := hlim.prodMk_same hdlim
  have hPc : ∀ᶠ i in l, ContinuousOn (fun t ↦ (x i t, deriv (x i) t)) (uIcc 0 1) :=
    (hx.and hdx).mono fun i hi ↦ hi.1.prodMk hi.2
  have hg1 : Continuous (uncurry fun (_ : ℝ) (p : V × V) ↦ ω p.1 p.2) :=
    ω.continuous_apply_comp continuous_snd.fst continuous_snd.snd
  have hg2 : Continuous (uncurry fun t (p : V × V) ↦ H t p.1) :=
    hH.comp (continuous_fst.prodMk continuous_snd.fst)
  simpa only [hamiltonianAction_def, loopArea_def] using
    (tendsto_const_nhds.mul (hP.tendsto_intervalIntegral_comp hg1 hPc)).add
      (hP.tendsto_intervalIntegral_comp hg2 hPc)

/-- **The loops of a map converging in `C¹` to an orbit, for a map `C¹` on an open set.** Let `H`
be a continuous time-dependent Hamiltonian and `y` an orbit of `X_{H_t}`, and let `u` be `C¹` on an
open set `U` that eventually contains the segments `{s} × [0, 1]`. If the `C¹` distance on
`[0, 1]` between the loops of `u` and `y`, that is, the sum of `‖u(s, t) - y(t)‖` and of the
distance between `du(s, t)` and the derivative `(σ, τ) ↦ τ X_{H_t}(y(t))` of the stationary
cylinder over `y`, is eventually at most `f(s)` for a rate `f → 0`, then the loops converge at the
time `0` to `y(0)` and their actions converge to `A_H(y)`. The map need not be defined on the
whole plane, as for the reading of a map on a punctured surface in an end chart. -/
theorem tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn
    (ω : SymplecticForm V) {l : Filter ℝ} [l.IsCountablyGenerated] (hH : Continuous (uncurry H))
    {u : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hsU : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ U) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) {f : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0))
    (hb : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - y t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
          f s) :
    Tendsto (fun s ↦ u (s, 0)) l (𝓝 (y 0)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) l
        (𝓝 (ω.hamiltonianAction H y)) := by
  have hderiv {s t : ℝ} (hst : (s, t) ∈ U) :
      deriv (fun t ↦ u (s, t)) t = fderiv ℝ u (s, t) (0, 1) :=
    (hasDerivAt_slice_right ((hu.contDiffAt (hU.mem_nhds hst)).differentiableAt
      one_ne_zero)).deriv
  -- Both terms of the bound are at most `f s`, which is eventually below every `ε > 0`.
  have hsmall {g : ℝ → ℝ → V} {g₀ : ℝ → V}
      (hg : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖g s t - g₀ t‖ ≤ f s) :
      TendstoUniformlyOn g g₀ l (Icc 0 1) :=
    TauCeti.tendstoUniformlyOn_of_dist_le hf (hg.mono fun s hs t ht ↦ by
      rw [dist_eq_norm]; exact hs t ht)
  have hloop : TendstoUniformlyOn (fun s t ↦ u (s, t)) y l (Icc 0 1) :=
    hsmall (hb.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
  refine ⟨hloop.tendsto_at (left_mem_Icc.2 zero_le_one), ω.tendsto_hamiltonianAction hH
    (hsU.mono fun s hs ↦ hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      hs)
    (hsU.mono fun s hs ↦ hu.continuousOn_deriv_slice_right hU hs) hloop
    (hsmall ((hb.and hsU).mono fun s hs t ht ↦ ?_))⟩
  -- The derivative of the loop is `du(s, t)(0, 1)`, and that of `y` is `X_{H_t}(y(t))`.
  rw [hderiv (hs.2 t ht), (hy t).deriv]
  refine le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg _)).trans (hs.1 t ht))
  have h := (fderiv ℝ u (s, t) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))).le_opNorm
      ((0 : ℝ), (1 : ℝ))
  simpa using h

/-- **The loops of a map converging in `C¹` to an orbit.** Let `H` be a continuous time-dependent
Hamiltonian and `y` an orbit of `X_{H_t}`. If the `C¹` distance on `[0, 1]` between the loops of a
`C¹` map `u` and `y`, that is, the sum of `‖u(s, t) - y(t)‖` and of the distance between
`du(s, t)` and the derivative `(σ, τ) ↦ τ X_{H_t}(y(t))` of the stationary cylinder over `y`, is
eventually at most `f(s)` for a rate `f → 0`, then the loops converge at the time `0` to `y(0)`
and their actions converge to `A_H(y)`. -/
theorem tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    (ω : SymplecticForm V) {l : Filter ℝ} [l.IsCountablyGenerated] (hH : Continuous (uncurry H))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) {f : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0))
    (hb : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - y t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
          f s) :
    Tendsto (fun s ↦ u (s, 0)) l (𝓝 (y 0)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) l
        (𝓝 (ω.hamiltonianAction H y)) :=
  ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn hH
    isOpen_univ hu.contDiffOn (.of_forall fun _ _ _ ↦ mem_univ _) hy hf hb

/-- **The loops of a reading converging exponentially in `C¹` to an orbit.** Let `H` be a
continuous time-dependent Hamiltonian, `y` an orbit of `X_{H_t}`, `u` a map `C¹` on a set `U`, and
`φ` a `C¹` chart mapping the half-plane `s > 0` into `U`, such as the chart of an end of a punctured
surface. If for large `s` the sum of `‖u(φ(s, t)) - y(t)‖` and of the distance between
`d(u ∘ φ)(s, t)` and the derivative `(σ, τ) ↦ τ X_{H_t}(y(t))` of the stationary cylinder over `y`
is at most `C₀ e^{-κ₀ s}` for `t ∈ [0, 1]`, with `κ₀ > 0`, then the loops of `u ∘ φ` converge to
`y` at the time `0` and in action. -/
theorem tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    (ω : SymplecticForm V) (hH : Continuous (uncurry H)) {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ 1 φ) {U : Set (ℝ × ℝ)} (hφU : MapsTo φ (Ioi 0 ×ˢ univ) U) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u U) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ φ) (s, t) - y t‖ +
      ‖fderiv ℝ (u ∘ φ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (y t))‖ ≤ C₀ * Real.exp (-(κ₀ * s))) :
    Tendsto (fun s ↦ (u ∘ φ) (s, 0)) atTop (𝓝 (y 0)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ (u ∘ φ) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H y)) :=
  -- The reading is `C¹` beyond the height `0`, which eventually contains the loops.
  ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le_of_contDiffOn hH
    (isOpen_Ioi.prod isOpen_univ) (hu.comp hφ.contDiffOn hφU)
    ((eventually_gt_atTop 0).mono fun _ hs t _ ↦ ⟨hs, mem_univ t⟩) hy
    (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) huy

/-- **Actions of loops converge under uniform `C¹` convergence on a slice.** Let `H` be a
continuous time-dependent Hamiltonian, and `U` an open set containing the segment
`{s} × [0, 1]`. If maps `u_i`, eventually `C¹` on `U`, and a map `g`, `C¹` on `U`, are such that
`u_i(s, ·) → g(s, ·)` and `du_i(s, ·) → dg(s, ·)` uniformly on `[0, 1]`, then the actions of the
loops `u_i(s, ·)` converge to the action of the loop `g(s, ·)`. The maps need not be defined on the
whole plane, as for the readings of a map on a punctured surface in an end chart. -/
theorem tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn (ω : SymplecticForm V)
    (hH : Continuous (uncurry H)) {v : ι → ℝ × ℝ → V} {g : ℝ × ℝ → V} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {s : ℝ} (hsU : ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ U)
    (hv : ∀ᶠ i in l, ContDiffOn ℝ 1 (v i) U) (hg : ContDiffOn ℝ 1 g U)
    (hlim : TendstoUniformlyOn (fun i t ↦ v i (s, t)) (fun t ↦ g (s, t)) l (Icc 0 1))
    (hdlim : TendstoUniformlyOn (fun i t ↦ fderiv ℝ (v i) (s, t)) (fun t ↦ fderiv ℝ g (s, t)) l
      (Icc 0 1)) :
    Tendsto (fun i ↦ ω.hamiltonianAction H (fun t ↦ v i (s, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t)))) := by
  -- The derivative of the loop at `s` of a map `C¹` near the segment is its derivative in the
  -- direction `(0, 1)`.
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) :
      EqOn (fun t ↦ fderiv ℝ f (s, t) (0, 1)) (deriv fun t ↦ f (s, t)) (Icc 0 1) := fun t ht ↦
    (hasDerivAt_slice_right ((hf.contDiffAt (hU.mem_nhds (hsU t ht))).differentiableAt
      one_ne_zero)).deriv.symm
  have hdunif := (ContinuousLinearMap.apply ℝ V ((0 : ℝ), (1 : ℝ))).uniformContinuous
    |>.comp_tendstoUniformlyOn hdlim
  refine ω.tendsto_hamiltonianAction hH
    (hv.mono fun i hi ↦ hi.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      hsU)
    (hv.mono fun i hi ↦ hi.continuousOn_deriv_slice_right hU hsU) hlim
    ((hdunif.congr (hv.mono fun i hi ↦ hd hi)).congr_right (hd hg))

/-- **The loops of readings in a chart converge.** Let `H` be a continuous time-dependent
Hamiltonian, and let maps `w_k`, eventually `C¹` on an open set `U`, converge to a map `u`, `C¹` on
`U`, in `C¹`, locally uniformly on `U`. Let `φ` be a `C¹` map sending an open set `O` into `U`, such
as the chart of a cylindrical end of a punctured surface, on a half-plane, or the chart of a neck,
on a strip. Then for every `s` with `{s} × [0, 1] ⊆ O` the loops `t ↦ w_k(φ(s, t))` converge to
`t ↦ u(φ(s, t))`, at `t = 0` and in action. -/
theorem tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn
    (ω : SymplecticForm V) (hH : Continuous (uncurry H)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {w : ι → ℝ × ℝ → V} {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (hw : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k) U) (hwu : TendstoLocallyUniformlyOn w u l U)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l U)
    {φ : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hφ : ContDiffOn ℝ 1 φ O)
    (hφU : MapsTo φ O U) {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ O) :
    Tendsto (fun k ↦ (w k ∘ φ) (s, 0)) l (𝓝 ((u ∘ φ) (s, 0))) ∧
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ (w k ∘ φ) (s, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ (u ∘ φ) (s, t)))) := by
  obtain ⟨h₀, h₁⟩ := hwu.comp_and_fderiv_comp_of_contDiffOn hdwu hU hO hφU hφ
      (hu.differentiableOn one_ne_zero)
      ((hw.mono fun _ hk ↦ hk.differentiableOn one_ne_zero).eventually_prod_nhds_differentiableAt
        hU)
  have h := h₀.tendstoUniformlyOn_slice_right isCompact_Icc hs
  exact ⟨h.tendsto_at ⟨le_rfl, zero_le_one⟩,
    ω.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn hH hO hs
      (hw.mono fun _ hk ↦ hk.comp hφ hφU) (hu.comp hφ hφU) h
      (h₁.tendstoUniformlyOn_slice_right isCompact_Icc hs)⟩

/-- **Actions of loops converge under locally uniform `C¹` convergence.** Let `H` be a continuous
time-dependent Hamiltonian. If maps `u_i`, eventually `C¹`, converge locally uniformly to a `C¹`
map `g` together with their derivatives, then for every `s` the actions of the loops `u_i(s, ·)`
converge to the action of the loop `g(s, ·)`. -/
theorem tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly (ω : SymplecticForm V)
    (hH : Continuous (uncurry H)) {v : ι → ℝ × ℝ → V} {g : ℝ × ℝ → V}
    (hv : ∀ᶠ i in l, ContDiff ℝ 1 (v i)) (hg : ContDiff ℝ 1 g)
    (hlim : TendstoLocallyUniformly v g l)
    (hdlim : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (v i)) (fderiv ℝ g) l) (s : ℝ) :
    Tendsto (fun i ↦ ω.hamiltonianAction H (fun t ↦ v i (s, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t)))) :=
  ω.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn hH isOpen_univ (fun _ _ ↦ mem_univ _)
    (hv.mono fun _ hi ↦ hi.contDiffOn) hg.contDiffOn
    ((hlim.tendstoLocallyUniformlyOn (s := univ)).tendstoUniformlyOn_slice_right isCompact_Icc
      fun _ _ ↦ mem_univ _)
    ((hdlim.tendstoLocallyUniformlyOn (s := univ)).tendstoUniformlyOn_slice_right isCompact_Icc
      fun _ _ ↦ mem_univ _)

/-- **Actions of loops of translates converge under locally uniform `C¹` convergence.** Let `H` be
a continuous time-dependent Hamiltonian, and let maps `w_i`, translated in `s` by `c_i`, converge
locally uniformly to a `C¹` map `u` together with their derivatives. If the `w_i` are eventually
`C¹` on the strip `(s + c_i - 1, s + c_i + 1) × ℝ`, for instance `C¹` everywhere, or `C¹` on a fixed
half-plane `(a₀, ∞) × ℝ` with `c_i → ∞`, then the actions of the loops `w_i(s + c_i, ·)` converge to
the action of the loop `u(s, ·)`. This is
`SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn` for the translates. -/
theorem tendsto_hamiltonianAction_comp_add (ω : SymplecticForm V) (hH : Continuous (uncurry H))
    {w : ι → ℝ × ℝ → V} {c : ι → ℝ} {u : ℝ × ℝ → V} {s : ℝ}
    (hw : ∀ᶠ i in l, ContDiffOn ℝ 1 (w i) (Ioo (s + c i - 1) (s + c i + 1) ×ˢ univ))
    (hu : ContDiff ℝ 1 u) (hwu : TendstoLocallyUniformly (fun i z ↦ w i (z + (c i, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun i z ↦ fderiv ℝ (w i) (z + (c i, 0))) (fderiv ℝ u) l) :
    Tendsto (fun i ↦ ω.hamiltonianAction H (fun t ↦ w i (s + c i, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ u (s, t)))) := by
  have hd : (fun i ↦ fderiv ℝ (fun z ↦ w i (z + (c i, 0)))) =
      fun i z ↦ fderiv ℝ (w i) (z + (c i, 0)) :=
    funext fun i ↦ funext fun z ↦ fderiv_comp_add_right _
  -- The translates are `C¹` near the segment `{s} × [0, 1]`; the first coordinate of the
  -- translate of `z` is `z.1 + c_i`, by definition of the sum.
  have hC : ∀ᶠ i in l,
      ContDiffOn ℝ 1 (fun z ↦ w i (z + (c i, 0))) (Ioo (s - 1) (s + 1) ×ˢ univ) :=
    hw.mono fun i hi ↦ hi.comp (contDiff_id.add contDiff_const).contDiffOn
      fun z hz ↦ ⟨⟨show s + c i - 1 < z.1 + c i by linarith [hz.1.1],
        show z.1 + c i < s + c i + 1 by linarith [hz.1.2]⟩, mem_univ _⟩
  have h := ω.tendsto_hamiltonianAction_slice_of_tendstoUniformlyOn hH
    (isOpen_Ioo.prod isOpen_univ) (fun t _ ↦ ⟨⟨sub_one_lt s, lt_add_one s⟩, mem_univ t⟩) hC
    hu.contDiffOn
    ((hwu.tendstoLocallyUniformlyOn (s := univ)).tendstoUniformlyOn_slice_right isCompact_Icc
      fun _ _ ↦ mem_univ _)
    (((hd ▸ hdwu).tendstoLocallyUniformlyOn (s := univ)).tendstoUniformlyOn_slice_right
      isCompact_Icc fun _ _ ↦ mem_univ _)
  simpa only [Prod.mk_add_mk, add_zero] using h

/-- **Loops of bounded speed with a common uniform limit have asymptotically equal actions.** Let
`H` be a continuous time-dependent Hamiltonian, and let `x i` and `y i` be closed loops which are
eventually differentiable at every point of `[0, 1]`, with derivatives continuous there and of
norm at most `L`. If `x i` and `y i` converge uniformly on `[0, 1]` to the same `x₀`, then
`A_H(x i) - A_H(y i) → 0`. Unlike `TauCeti.SymplecticForm.tendsto_hamiltonianAction`, this needs
no convergence of the derivatives, and `x₀` need not be differentiable, so the actions themselves
need not converge to an action of `x₀`. The symplectic areas are compared by
`TauCeti.SymplecticForm.abs_loopArea_sub_loopArea_le`. -/
theorem tendsto_hamiltonianAction_sub_hamiltonianAction (ω : SymplecticForm V)
    (hH : Continuous (uncurry H)) {y : ι → ℝ → V} {L : ℝ}
    (hx : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (x i) t)
    (hy : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (y i) t)
    (hx' : ∀ᶠ i in l, ContinuousOn (deriv (x i)) (Icc 0 1))
    (hy' : ∀ᶠ i in l, ContinuousOn (deriv (y i)) (Icc 0 1))
    (hx₁ : ∀ᶠ i in l, x i 1 = x i 0) (hy₁ : ∀ᶠ i in l, y i 1 = y i 0)
    (hxL : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (x i) t‖ ≤ L)
    (hyL : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (y i) t‖ ≤ L)
    (hxlim : TendstoUniformlyOn x x₀ l (Icc 0 1)) (hylim : TendstoUniformlyOn y x₀ l (Icc 0 1)) :
    Tendsto (fun i ↦ ω.hamiltonianAction H (x i) - ω.hamiltonianAction H (y i)) l (𝓝 0) := by
  set C := ‖ω.toBilinForm.toContinuousBilinearMap‖ * L
  -- The Hamiltonian terms converge to the same limit.
  have hcont {z : ι → ℝ → V} (hz : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (z i) t) :
      ∀ᶠ i in l, ContinuousOn (z i) (uIcc 0 1) := hz.mono fun i hi ↦ by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ (hi t ht).continuousAt.continuousWithinAt
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hxlim hylim
  have hHx := hxlim.tendsto_intervalIntegral_comp (μ := volume) hH (hcont hx)
  have hHy := hylim.tendsto_intervalIntegral_comp (μ := volume) hH (hcont hy)
  -- The symplectic areas are eventually within `C (2 ε)` of each other, for every `ε > 0`.
  have harea : Tendsto (fun i ↦ ω.loopArea (x i) - ω.loopArea (y i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set ε := δ / (2 * (|C| + 1)) with hεdef
    have hε : 0 < ε := div_pos hδ (by positivity)
    rw [Metric.tendstoUniformlyOn_iff] at hxlim hylim
    filter_upwards [hx, hy, hx', hy', hx₁, hy₁, hxL, hyL, hxlim ε hε, hylim ε hε] with
      i hxi hyi hx'i hy'i hx₁i hy₁i hxLi hyLi hxεi hyεi
    have hxy : ∀ t ∈ Icc (0 : ℝ) 1, ‖x i t - y i t‖ ≤ 2 * ε := fun t ht ↦ by
      have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
      have h₁ := hxεi t ht'
      have h₂ := hyεi t ht'
      rw [← dist_eq_norm]
      linarith [dist_triangle_left (x i t) (y i t) (x₀ t)]
    have hle := ω.abs_loopArea_sub_loopArea_le hxi hyi hx'i hy'i hx₁i hy₁i hxLi hyLi hxy
    rw [Real.dist_eq, sub_zero]
    calc |ω.loopArea (x i) - ω.loopArea (y i)| ≤ C * (2 * ε) := hle.trans_eq (by ring)
      _ ≤ |C| * (2 * ε) := by gcongr; exact le_abs_self C
      _ < δ := by
        rw [show |C| * (2 * ε) = δ * (|C| / (|C| + 1)) by rw [hεdef]; field_simp]
        exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (lt_add_one _))
  have h := harea.add (hHx.sub hHy)
  rw [sub_self, add_zero] at h
  refine h.congr fun i ↦ ?_
  rw [hamiltonianAction_def, hamiltonianAction_def]
  ring

/-- **The actions of the loops of a Lipschitz map at its ends.** Let `H` be a continuous
time-dependent Hamiltonian and `g` a `C¹` map with closed loops `g(s, 1) = g(s, 0)` and
`‖dg‖ ≤ L`. If the loops `g(s, ·)` converge uniformly along a countably generated filter `l` to a
closed `C¹` loop `x`, then their actions converge to the action of `x`. -/
theorem tendsto_hamiltonianAction_slice_of_tendstoUniformly (ω : SymplecticForm V)
    (hH : Continuous (uncurry H)) {l : Filter ℝ} [l.IsCountablyGenerated] {g : ℝ × ℝ → V}
    (hg : ContDiff ℝ 1 g)
    (hgper : ∀ s, g (s, 1) = g (s, 0)) {L : ℝ} (hgL : ∀ z, ‖fderiv ℝ g z‖ ≤ L) {x : ℝ → V}
    (hx : ContDiff ℝ 1 x) (hxper : x 1 = x 0)
    (hlim : TendstoUniformly (fun s t ↦ g (s, t)) x l) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ g (s, t))) l
      (𝓝 (ω.hamiltonianAction H x)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  -- Both loops have speed at most `max L M`, so the difference of the actions tends to zero.
  have h := ω.tendsto_hamiltonianAction_sub_hamiltonianAction hH (L := max L M)
    (x := fun s t ↦ g (s, t)) (y := fun _ ↦ x) (x₀ := x)
    (.of_forall fun s t _ ↦
      (hasDerivAt_slice_right ((hg.differentiable one_ne_zero) (s, t))).differentiableAt)
    (.of_forall fun _ t _ ↦ (hx.differentiable one_ne_zero) t)
    (.of_forall fun _ ↦ hg.contDiffOn.continuousOn_deriv_slice_right isOpen_univ
      fun _ _ ↦ mem_univ _)
    (.of_forall fun _ ↦ (hx.continuous_deriv le_rfl).continuousOn) (.of_forall hgper)
    (.of_forall fun _ ↦ hxper)
    (.of_forall fun s t _ ↦ (norm_deriv_slice_right_le
      ((hg.differentiable one_ne_zero) (s, t))).trans ((hgL _).trans (le_max_left _ _)))
    (.of_forall fun _ t ht ↦ (hM t ht).trans (le_max_right _ _)) hlim.tendstoUniformlyOn
    fun _ hu ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hu
  simpa using h.add_const (ω.hamiltonianAction H x)

/-- **The energy over a window tends to zero when its two boundary loops converge to the same
loop.** Let `H` be a `C¹` time-dependent Hamiltonian, and let the maps `u i` be eventually `C²` on
an open neighbourhood `U` of `[a, b] × [0, 1]`, with `u i (s, 1) = u i (s, 0)` for `s ∈ [a, b]`,
and with derivatives bounded by `L` along the two boundary loops `s = a` and `s = b`. If the loops
`t ↦ u i (a, t)` and `t ↦ u i (b, t)` converge uniformly on `[0, 1]` to the same loop, then the
Floer energy of `u i` over `[a, b] × [0, 1]` for the cylindrical perturbation `K = H_t dt` tends to
zero.

The energy is the difference of the actions of the two boundary loops
(`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`), and these
differences tend to zero by
`TauCeti.SymplecticForm.tendsto_hamiltonianAction_sub_hamiltonianAction`.
Only uniform convergence of the loops and a bound on the derivatives along them are used, which is
what compactness off the bubbling points provides on the boundary loops of a window avoiding the
bubbling points. -/
theorem tendsto_integral_floerEnergyDensity_of_tendstoUniformlyOn (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {u : ι → ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b L : ℝ}
    (hU : IsOpen U) (hu : ∀ᶠ i in l, ContDiffOn ℝ 2 (u i) U) (hab : a ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ᶠ i in l, ∀ s ∈ Icc a b, u i (s, 1) = u i (s, 0))
    (hL : ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u i) (a, t)‖ ≤ L ∧ ‖fderiv ℝ (u i) (b, t)‖ ≤ L)
    (ha : TendstoUniformlyOn (fun i t ↦ u i (a, t)) x₀ l (Icc 0 1))
    (hb : TendstoUniformlyOn (fun i t ↦ u i (b, t)) x₀ l (Icc 0 1)) :
    Tendsto (fun i ↦ ∫ z in Icc a b ×ˢ Icc 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u i) z) l (𝓝 0) := by
  -- The boundary loops are differentiable, with continuous derivatives bounded by `L`.
  have hslice (s : ℝ) (hsU : ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ U) {f : ℝ × ℝ → V}
      (hf : ContDiffOn ℝ 2 f U) (hfL : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (s, t)‖ ≤ L) :
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun t ↦ f (s, t)) t) ∧
        ContinuousOn (deriv fun t ↦ f (s, t)) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (fun t ↦ f (s, t)) t‖ ≤ L := by
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ f (s, t) :=
      (hf.contDiffAt (hU.mem_nhds (hsU t ht))).differentiableAt two_ne_zero
    exact ⟨fun t ht ↦ (hasDerivAt_slice_right (hd t ht)).differentiableAt,
      (hf.of_le one_le_two).continuousOn_deriv_slice_right hU hsU,
      fun t ht ↦ (norm_deriv_slice_right_le (hd t ht)).trans (hfL t ht)⟩
  have hsa := hu.and hL |>.mono fun i hi ↦
    hslice a (fun t ht ↦ hRU ⟨⟨le_rfl, hab⟩, ht⟩) hi.1 fun t ht ↦ (hi.2 t ht).1
  have hsb := hu.and hL |>.mono fun i hi ↦
    hslice b (fun t ht ↦ hRU ⟨⟨hab, le_rfl⟩, ht⟩) hi.1 fun t ht ↦ (hi.2 t ht).2
  have h := ω.tendsto_hamiltonianAction_sub_hamiltonianAction hH.continuous
    (hsb.mono fun _ hi ↦ hi.1) (hsa.mono fun _ hi ↦ hi.1) (hsb.mono fun _ hi ↦ hi.2.1)
    (hsa.mono fun _ hi ↦ hi.2.1) (hper.mono fun _ hi ↦ hi b ⟨hab, le_rfl⟩)
    (hper.mono fun _ hi ↦ hi a ⟨le_rfl, hab⟩) (hsb.mono fun _ hi ↦ hi.2.2)
    (hsa.mono fun _ hi ↦ hi.2.2) hb ha
  refine h.congr' ?_
  filter_upwards [hu, hper] with i hui hperi
  exact (ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hH hU hui hab hRU hperi).symm

end Continuity

end TauCeti.SymplecticForm
