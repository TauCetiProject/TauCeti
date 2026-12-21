/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Calculus.Jet.Higher
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# The Euler covector of a second jet

For a time-dependent Lagrangian `L`, let `p = ∂_v L` be the momentum. At a second jet
with position `q`, velocity `v` and acceleration `a`, `TauCeti.JetAt.eulerCovector` subtracts
`Dp(t, q, v)(1, v, a)` from the position derivative. The acceleration is the second
derivative evaluated on two unit vectors. The formula is independent of a
representative.

Time is the standard coordinate on `ℝ`, so the coefficient of the Euler term has sign
`∂_q L - d/dt ∂_v L`, as in the first variation of the action.
`TauCeti.JetAt.hasDerivAt_momentum_of_coordinates` gives the time derivative of momentum
when the curve and its velocity are differentiable at the time in question and the
momentum is jointly differentiable at the lifted point. Under this momentum hypothesis,
`TauCeti.JetAt.eulerCovector_mkOfContDiffAt` evaluates the jet of a `C²` curve, and
`TauCeti.JetAt.eulerCovector_mk` gives the same formula for the smooth constructor.
`TauCeti.contDiffAt_jointMomentum` gives joint regularity of momentum from one
additional derivative of the Lagrangian.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

/-- The Euler covector computed from position, velocity and acceleration. -/
def JetAt.eulerCovector
    (L : ℝ → E × E → ℝ)
    (j : JetAt ℝ E 2 t) : E →L[ℝ] ℝ :=
  let v := j.coordinates 1 (fun _ ↦ 1)
  let a := j.coordinates 2 (fun _ ↦ 1)
  let p := fun z : ℝ × E × E ↦
    fderiv ℝ (fun u ↦ L z.1 (z.2.1, u)) z.2.2
  fderiv ℝ (fun y ↦ L t (y, v)) j.value -
    fderiv ℝ p (t, j.value, v) (1, v, a)

/-- The coordinate formula at an arbitrary second jet, with no choice of representative. -/
theorem JetAt.eulerCovector_def (L : ℝ → E × E → ℝ) (j : JetAt ℝ E 2 t) :
    j.eulerCovector L =
      let v := j.coordinates 1 (fun _ ↦ 1)
      let a := j.coordinates 2 (fun _ ↦ 1)
      let p := fun z : ℝ × E × E ↦
        fderiv ℝ (fun u ↦ L z.1 (z.2.1, u)) z.2.2
      fderiv ℝ (fun y ↦ L t (y, v)) j.value -
        fderiv ℝ p (t, j.value, v) (1, v, a) :=
  (rfl)

variable {L : ℝ → E × E → ℝ} {q : ℝ → E}

/-- If the coordinates of `j` agree with the derivatives of `q` through order two,
the time derivative of momentum is the force minus the Euler covector of `j`.
This only uses differentiability of `q`, its velocity and the joint momentum at the
respective points. -/
theorem JetAt.hasDerivAt_momentum_of_coordinates (j : JetAt ℝ E 2 t)
    (hq : DifferentiableAt ℝ q t) (hv : DifferentiableAt ℝ (deriv q) t)
    (hp : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ fderiv ℝ (fun u ↦ L z.1 (z.2.1, u)) z.2.2)
      (t, q t, deriv q t))
    (hj : ∀ i : Fin 3, j.coordinates i = iteratedFDeriv ℝ i.val q t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s))
      (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) - j.eulerCovector L) t := by
  have hz := (hasDerivAt_id' t).prodMk (hq.hasDerivAt.prodMk hv.hasDerivAt)
  have h₀ : j.value = q t := by
    rw [← j.coordinates_zero_apply 0, hj]
    exact iteratedFDeriv_zero_apply _
  have h₂ : iteratedFDeriv ℝ 2 q t (fun _ ↦ 1) = deriv (deriv q) t := by
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  rw [JetAt.eulerCovector_def]
  simp only [h₀, hj, Fin.val_one, Fin.val_two, iteratedFDeriv_one_apply,
    fderiv_apply_one_eq_deriv, h₂, sub_sub_cancel]
  exact hp.hasFDerivAt.comp_hasDerivAt t hz

/-- If `L` is jointly `Cⁿ` at a point and `m + 1 ≤ n`, its momentum is `Cᵐ` there
in time, position and velocity together. -/
theorem contDiffAt_jointMomentum {x v : E} {m n : WithTop ℕ∞}
    (hL : ContDiffAt ℝ n (Function.uncurry L) (t, x, v)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun z : ℝ × E × E ↦ fderiv ℝ (fun u ↦ L z.1 (z.2.1, u)) z.2.2)
      (t, x, v) := by
  let F := fun (z : ℝ × E × E) (u : E) ↦ L z.1 (z.2.1, u)
  have hF : ContDiffAt ℝ n (Function.uncurry F) ((t, x, v), v) := by
    let g := fun z : (ℝ × E × E) × E ↦ (z.1.1, z.1.2.1, z.2)
    have hg : ContDiffAt ℝ n g ((t, x, v), v) := by unfold g; fun_prop
    exact hL.comp (f := g) _ hg
  exact hF.fderiv (f := F) (g := fun z ↦ z.2.2) (by fun_prop) hmn

/-- The Euler covector of the second jet of a `C²` curve when momentum is jointly
differentiable at the lifted point. -/
theorem JetAt.eulerCovector_mkOfContDiffAt
    (hp : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ fderiv ℝ (fun u ↦ L z.1 (z.2.1, u)) z.2.2)
      (t, q t, deriv q t))
    (hq : ContDiffAt ℝ 2 q t) :
    (JetAt.mkOfContDiffAt (r := 2) q hq).eulerCovector L =
      fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
        deriv (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s)) t := by
  have hd := (JetAt.mkOfContDiffAt (r := 2) q hq).hasDerivAt_momentum_of_coordinates
    (hq.differentiableAt two_ne_zero) hq.differentiableAt_deriv_two hp
    (JetAt.coordinates_mkOfContDiffAt q hq)
  rw [hd.deriv, sub_sub_cancel]

/-- The Euler covector of the second jet of a smooth curve when momentum is jointly
differentiable at the lifted point. -/
theorem JetAt.eulerCovector_mk
    (hp : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ fderiv ℝ (fun u ↦ L z.1 (z.2.1, u)) z.2.2)
      (t, q t, deriv q t))
    (hq : ContDiffAt ℝ ∞ q t) :
    (JetAt.mk (r := 2) q hq).eulerCovector L =
      fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
        deriv (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s)) t := by
  rw [← JetAt.mkOfContDiffAt_eq_mk q hq]
  exact JetAt.eulerCovector_mkOfContDiffAt hp _

end TauCeti
