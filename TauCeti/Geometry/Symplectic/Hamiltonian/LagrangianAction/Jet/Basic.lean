/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Calculus.Jet.Higher
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The Euler covector of a second jet

For a time-dependent Lagrangian `L`, let `p = ∂_v L` be the momentum. At a second jet
with position `q`, velocity `v` and acceleration `a`, `TauCeti.JetAt.eulerCovector` subtracts
`Dp(t, q, v)(1, v, a)` from the position derivative. The acceleration is the second
derivative evaluated on two unit vectors. The formula is independent of a
representative. On the jet of a curve, `TauCeti.JetAt.eulerCovector_mk` recovers the
Euler–Lagrange expression.

Time is the standard coordinate on `ℝ`, so the coefficient of the Euler term has sign
`∂_q L - d/dt ∂_v L`, as in the first variation of the action. The curve only needs to
be smooth at the evaluation time, as required by `TauCeti.JetAt.mk`. Joint `C²` regularity
of `L` at `(t, q, v)` suffices to differentiate the momentum in all three variables.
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

/-- The Euler covector of the second jet of a smooth curve. -/
theorem JetAt.eulerCovector_mk
    (hL : ContDiffAt ℝ 2 (Function.uncurry L) (t, q t, deriv q t))
    (hq : ContDiffAt ℝ ∞ q t) :
    (JetAt.mk (r := 2) q hq).eulerCovector L =
      fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) -
        deriv (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s)) t := by
  let F := fun (z : ℝ × E × E) (u : E) ↦ L z.1 (z.2.1, u)
  let p := fun z : ℝ × E × E ↦ fderiv ℝ (F z) z.2.2
  let z₀ := (t, q t, deriv q t)
  have hF : ContDiffAt ℝ 2 (Function.uncurry F) (z₀, z₀.2.2) := by
    let g := fun z : (ℝ × E × E) × E ↦ (z.1.1, z.1.2.1, z.2)
    have hg : ContDiffAt ℝ 2 g (z₀, z₀.2.2) := by unfold g; fun_prop
    exact hL.comp (f := g) _ hg
  have hp : ContDiffAt ℝ 1 p z₀ :=
    hF.fderiv (f := F) (g := fun z ↦ z.2.2) (by fun_prop) le_rfl
  have hv : ContDiffAt ℝ 1 (deriv q) t := hq.derivWithin (by simp)
  have hz := (hasDerivAt_id' t).prodMk ((hq.differentiableAt (by simp)).hasDerivAt.prodMk
    (hv.differentiableAt one_ne_zero).hasDerivAt)
  have hchain := ((hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hz).deriv
  dsimp only [JetAt.eulerCovector]
  rw [JetAt.value_mk, JetAt.coordinates_mk, JetAt.coordinates_mk]
  have h₁ : iteratedFDeriv ℝ 1 q t (fun _ ↦ 1) = deriv q t := by
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one]
  have h₂ : iteratedFDeriv ℝ 2 q t (fun _ ↦ 1) = deriv (deriv q) t := by
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Fin.val_one, Fin.val_two]
  rw [h₁, h₂]
  exact congrArg (fun u ↦ fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) - u) hchain.symm

end TauCeti
