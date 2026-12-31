/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ConservationLaws.EntropyPair
public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.PDE.ConservationLaws.WeakForm

/-!
# Entropy admissibility of solutions of conservation laws

Weak solutions of a conservation law `∂ₜu + ∂ₓf(u) = 0` in one space dimension are not unique:
the Rankine–Hugoniot condition admits jumps that are not physical. An entropy pair `(η, q)` of
`f` (`TauCeti.IsEntropyPair`) selects among them: `u` with datum `u₀` is *admissible* for `(η, q)`
when the entropy inequality `∂ₜη(u) + ∂ₓq(u) ≤ 0` holds in the sense of distributions on
`[0, ∞) × ℝ`, with the initial term,

`∫₀^∞ ∫ (∂ₜφ η(u) + ∂ₓφ q(u)) dx dt + ∫ φ(0, x) η(u₀(x)) dx ≥ 0`

for every nonnegative `C¹` test function `φ` of compact support. An entropy solution is a weak
solution admissible for every convex entropy pair; for a strongly convex entropy, admissibility is
what makes a weak solution agree with a classical solution of the same data (weak–strong
uniqueness, by the relative entropy of `TauCeti.relativeEntropyFlux`).

Classical solutions satisfy the entropy inequality with equality, since along them
`∂ₜη(u) + ∂ₓq(u) = 0` (`TauCeti.IsEntropyPair.deriv_comp_add_deriv_comp_eq_zero`) and the weak form
of a `C¹` conservation law holds
(`TauCeti.integral_Ioi_integral_fderiv_smul_add_integral_smul_eq_zero`). A single jump from `a` to
`b` with speed `s` is admissible exactly when the entropy dissipated across it is nonnegative,
`q(b) - q(a) ≤ s (η(b) - η(a))`: the entropy residual of the jump is the integral of the test
function along the jump times `(q(a) - q(b)) - s (η(a) - η(b))` (`TauCeti.integral_singleJump_eq`).
For Burgers' equation the jump from `0` to `1` with speed `1 / 2` satisfies the Rankine–Hugoniot
condition but is not admissible for the entropy `u² / 2`, while the jump from `1` to `0` is.

## Main definitions

* `TauCeti.IsEntropyAdmissible η q u₀ u`: `u` with datum `u₀` satisfies the entropy inequality of
  `(η, q)`.

## Main results

* `TauCeti.isEntropyAdmissible_singleJump_iff`: a single jump is admissible exactly when
  `q(b) - q(a) ≤ s (η(b) - η(a))`.
* `TauCeti.IsEntropyPair.integral_Ioi_integral_fderiv_mul_add_integral_mul_eq_zero`: classical
  solutions satisfy the entropy identity in weak form, and so are admissible
  (`TauCeti.IsEntropyPair.isEntropyAdmissible`).

## References

* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016,
  Chapters IV and VIII.
* P. D. Lax, *Shock waves and entropy*, in *Contributions to Nonlinear Functional Analysis*,
  Academic Press, 1971, 603–634.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

section Def

variable {E : Type*}

/-- `u` with datum `u₀` is **admissible** for the entropy pair `(η, q)`: the entropy inequality
`∂ₜη(u) + ∂ₓq(u) ≤ 0` holds in the sense of distributions on `[0, ∞) × ℝ`, with the initial term,
that is `∫₀^∞ ∫ (∂ₜφ η(u) + ∂ₓφ q(u)) dx dt + ∫ φ(0, x) η(u₀(x)) dx ≥ 0` for every nonnegative `C¹`
function `φ` of compact support on `ℝ × ℝ` (time first, then space).

The integrals are Bochner integrals, which are `0` for a function that is not integrable. So the
definition is meant for `η(u)`, `q(u)` locally integrable on `[0, ∞) × ℝ` and `η(u₀)` locally
integrable; otherwise the inequality can hold without content. These conditions hold for measurable
`u` and `u₀` with values in a compact set on which `η` and `q` are continuous, the usual setting for
entropy solutions. -/
def IsEntropyAdmissible (η q : E → ℝ) (u₀ : ℝ → E) (u : ℝ → ℝ → E) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) →
    0 ≤ (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * η (u t x)
        + fderiv ℝ φ (t, x) (0, 1) * q (u t x))) + ∫ x, φ (0, x) * η (u₀ x)

/-- Unfolds `TauCeti.IsEntropyAdmissible`. -/
theorem isEntropyAdmissible_iff {η q : E → ℝ} {u₀ : ℝ → E} {u : ℝ → ℝ → E} :
    IsEntropyAdmissible η q u₀ u ↔
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) →
        0 ≤ (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * η (u t x)
            + fderiv ℝ φ (t, x) (0, 1) * q (u t x))) + ∫ x, φ (0, x) * η (u₀ x) :=
  Iff.rfl

/-- **The entropy condition at a jump.** The single jump from the state `a` to the state `b` with
speed `s`, equal to `a` on `x < s t` and to `b` on `x ≥ s t`, is admissible for `(η, q)` with the
Riemann datum `riemannData a b` exactly when `q(b) - q(a) ≤ s (η(b) - η(a))`. No relation between
`η`, `q` and a flux is needed; together with the Rankine–Hugoniot condition
`TauCeti.isWeakConservationLaw_singleJump_iff` this characterises the admissible single jumps. -/
theorem isEntropyAdmissible_singleJump_iff (η q : E → ℝ) (a b : E) (s : ℝ) :
    IsEntropyAdmissible η q (riemannData a b) (fun t x ↦ if x < s * t then a else b) ↔
      q b - q a ≤ s * (η b - η a) := by
  have hres (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
      (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * η (if x < s * t then a else b) +
        fderiv ℝ φ (t, x) (0, 1) * q (if x < s * t then a else b))) +
        ∫ x, φ (0, x) * η (riemannData a b x) =
        (∫ t in Ioi 0, φ (t, s * t)) * ((q a - q b) - s * (η a - η b)) := by
    simp_rw [riemannData_def, apply_ite η, apply_ite q]
    simpa only [smul_eq_mul] using integral_singleJump_eq hφ hφs (η a) (η b) (q a) (q b) s
  refine ⟨fun H ↦ ?_, fun H φ hφ hφs hφ0 ↦ ?_⟩
  · obtain ⟨φ, hφ, hφs, hφ0, hpos⟩ := exists_nonneg_integral_line_pos s
    have h := H φ hφ hφs hφ0
    rw [hres φ hφ hφs] at h
    linarith [(mul_nonneg_iff_of_pos_left hpos).1 h]
  · rw [hres φ hφ hφs]
    exact mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hφ0 _) (by linarith)

end Def

/-! ### Classical solutions -/

namespace IsEntropyPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {U : Set E}
  {η q : E → ℝ} {u : ℝ → ℝ → E}

/-- **The entropy identity for classical solutions, in weak form.** Let `(η, q)` be an entropy
pair of `f` on an open set `U`, with `η` and `f` of class `C¹` on `U`, and let `u` be of class `C¹`
at every point of the closed half-plane `t ≥ 0`, with values in `U` there, solving
`u_t + Df(u) u_x = 0` on `t > 0`. Then for every `C¹` test function `φ` of compact support,
`∫₀^∞ ∫ (∂ₜφ η(u) + ∂ₓφ q(u)) dx dt + ∫ φ(0, x) η(u(0, x)) dx = 0`. -/
theorem integral_Ioi_integral_fderiv_mul_add_integral_mul_eq_zero
    (h : IsEntropyPair (fun _ : Fin 1 ↦ f) U η fun _ ↦ q) (hU : IsOpen U)
    (hη : ContDiffOn ℝ 1 η U) (hf : ContDiffOn ℝ 1 f U)
    (hu : ∀ z : ℝ × ℝ, 0 ≤ z.1 → ContDiffAt ℝ 1 (uncurry u) z) (huU : ∀ t ≥ 0, ∀ x, u t x ∈ U)
    (hsol : ∀ t > 0, ∀ x,
      deriv (fun s ↦ u s x) t + fderiv ℝ f (u t x) (deriv (fun y ↦ u t y) x) = 0)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * η (u t x) +
      fderiv ℝ φ (t, x) (0, 1) * q (u t x))) + ∫ x, φ (0, x) * η (u 0 x) = 0 := by
  have hq : ContDiffOn ℝ 1 q U := by
    simpa using h.contDiffOn_entropyFlux hU (n := 0) (j := 0) (by simpa using hη)
      (by simpa using hf)
  have hηA (z : ℝ × ℝ) (hz : 0 ≤ z.1) : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ η (u z.1 z.2)) z :=
    (hη.contDiffAt (hU.mem_nhds (huU _ hz _))).comp z (hu z hz)
  have hqB (t : ℝ) (ht : 0 < t) : ContDiff ℝ 1 fun x ↦ q (u t x) :=
    contDiff_iff_contDiffAt.2 fun x ↦ (hq.contDiffAt (hU.mem_nhds (huU _ ht.le _))).comp x
      ((hu (t, x) ht.le).comp x (contDiffAt_const.prodMk contDiffAt_id))
  have hAB (t : ℝ) (ht : 0 < t) (x : ℝ) :
      deriv (fun s ↦ η (u s x)) t + deriv (fun y ↦ q (u t y)) x = 0 := by
    have hd := (hu (t, x) ht.le).differentiableAt one_ne_zero
    exact h.deriv_comp_add_deriv_comp_eq_zero (hasDerivAt_slice_left hd).differentiableAt
      (hasDerivAt_slice_right hd).differentiableAt (huU _ ht.le _) (hsol t ht x)
  simpa only [smul_eq_mul] using integral_Ioi_integral_fderiv_smul_add_integral_smul_eq_zero
    (A := fun t x ↦ η (u t x)) (B := fun t x ↦ q (u t x)) hηA hqB hAB hφ hφs

/-- **Classical solutions are entropy admissible.** Under the hypotheses of
`TauCeti.IsEntropyPair.integral_Ioi_integral_fderiv_mul_add_integral_mul_eq_zero`, a classical
solution `u` is admissible for `(η, q)` with its own trace `u 0` as datum. -/
theorem isEntropyAdmissible (h : IsEntropyPair (fun _ : Fin 1 ↦ f) U η fun _ ↦ q)
    (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U) (hf : ContDiffOn ℝ 1 f U)
    (hu : ∀ z : ℝ × ℝ, 0 ≤ z.1 → ContDiffAt ℝ 1 (uncurry u) z) (huU : ∀ t ≥ 0, ∀ x, u t x ∈ U)
    (hsol : ∀ t > 0, ∀ x,
      deriv (fun s ↦ u s x) t + fderiv ℝ f (u t x) (deriv (fun y ↦ u t y) x) = 0) :
    IsEntropyAdmissible η q (u 0) u := fun _ hφ hφs _ ↦
  (h.integral_Ioi_integral_fderiv_mul_add_integral_mul_eq_zero hU hη hf hu huU hsol hφ
    hφs).ge

end IsEntropyPair

/-! ### Burgers' equation -/

/-- Burgers' equation `∂ₜu + ∂ₓ(u² / 2) = 0` with the entropy pair `(u² / 2, u³ / 3)`: the jump
from `1` to `0` with speed `1 / 2` is admissible, since
`q(0) - q(1) = -1 / 3 ≤ -1 / 4 = (1 / 2) (η(0) - η(1))`. -/
example : IsEntropyAdmissible (fun u : ℝ ↦ u ^ 2 / 2) (fun u ↦ u ^ 3 / 3) (riemannData 1 0)
    (fun t x ↦ if x < 1 / 2 * t then 1 else 0) := by
  rw [isEntropyAdmissible_singleJump_iff]
  norm_num

/-- Burgers' equation `∂ₜu + ∂ₓ(u² / 2) = 0`: the jump from `0` to `1` with speed `1 / 2`
satisfies the Rankine–Hugoniot condition, so it is a weak solution, but it is not admissible for
the entropy pair `(u² / 2, u³ / 3)`, since `q(1) - q(0) = 1 / 3 > 1 / 4 = (1 / 2) (η(1) - η(0))`. -/
example : IsWeakConservationLaw (fun u : ℝ ↦ u ^ 2 / 2) (riemannData 0 1)
      (fun t x ↦ if x < 1 / 2 * t then 0 else 1) ∧
    ¬IsEntropyAdmissible (fun u : ℝ ↦ u ^ 2 / 2) (fun u ↦ u ^ 3 / 3) (riemannData 0 1)
      (fun t x ↦ if x < 1 / 2 * t then 0 else 1) := by
  rw [isWeakConservationLaw_singleJump_iff, isEntropyAdmissible_singleJump_iff]
  norm_num

end TauCeti
