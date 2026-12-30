/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Analysis.ODE.Gronwall.Uniqueness

/-!
# Regular Sturm–Liouville equations as first-order systems

The regular Sturm–Liouville equation `-(p u')' + q u = λ r u + r g` on a compact interval `[a, b]`
has real coefficients `p`, `q`, `r` continuous on `[a, b]`, with `p > 0` and `r > 0` there. With the
quasi-derivative `w = p u'` it is the first-order system

  `u' = w / p`, `w' = (q - λ r) u - r g`,

which makes sense for a leading coefficient `p` that is only continuous. This file sets up the
coefficients and the solutions, and proves that a nontrivial solution `(u, w)` of the homogeneous
equation has no common zero of `u` and `w`. This is what makes the polar coordinates of `(w, u)`,
the Prüfer variables, available.

The theorems of `TauCeti.Analysis.ODE.Sturm` treat the equation `p y'' + p' y' + q y = 0`, where
`p` is differentiable.

## Main definitions

* `TauCeti.SLCoeffs a b`: the coefficients `p`, `q`, `r` of a regular Sturm–Liouville equation on
  `[a, b]`.
* `TauCeti.SLCoeffs.IsSolution`: the pair `(u, w)` solves the equation, with derivatives taken
  within `[a, b]`.

## Main results

* `TauCeti.SLCoeffs.IsSolution.eq_zero_of_eq_zero`: a solution of the homogeneous equation that
  vanishes at one point of `[a, b]`, together with its quasi-derivative, vanishes on `[a, b]`.
* `TauCeti.SLCoeffs.IsSolution.sq_add_sq_pos`: `u² + w² > 0` on `[a, b]` for a nontrivial solution
  of the homogeneous equation.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §5.3 and §5.5.
-/

public section

open Set

namespace TauCeti

/-- The coefficients of a **regular Sturm–Liouville equation** `-(p u')' + q u = λ r u` on `[a, b]`,
`a < b`: real functions `p`, `q`, `r` continuous on `[a, b]`, with `p > 0` and `r > 0` there. Their
values outside `[a, b]` play no role. -/
structure SLCoeffs (a b : ℝ) where
  /-- The leading coefficient. -/
  p : ℝ → ℝ
  /-- The potential. -/
  q : ℝ → ℝ
  /-- The weight. -/
  r : ℝ → ℝ
  lt : a < b
  continuousOn_p : ContinuousOn p (Icc a b)
  continuousOn_q : ContinuousOn q (Icc a b)
  continuousOn_r : ContinuousOn r (Icc a b)
  pos_p : ∀ x ∈ Icc a b, 0 < p x
  pos_r : ∀ x ∈ Icc a b, 0 < r x

namespace SLCoeffs

variable {a b : ℝ} {C : SLCoeffs a b} {lam : ℝ} {g u w : ℝ → ℝ}

/-- `C.IsSolution lam g u w` says that `u` solves `-(p u')' + q u = lam r u + r g` on `[a, b]` with
quasi-derivative `w = p u'`: at every point of `[a, b]`, `u' = w / p` and
`w' = (q - lam r) u - r g`, where the derivatives are taken within `[a, b]`. The homogeneous
equation is the case `g = 0`. -/
def IsSolution (C : SLCoeffs a b) (lam : ℝ) (g u w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, HasDerivWithinAt u (w x / C.p x) (Icc a b) x ∧
    HasDerivWithinAt w ((C.q x - lam * C.r x) * u x - C.r x * g x) (Icc a b) x

theorem isSolution_iff :
    C.IsSolution lam g u w ↔ ∀ x ∈ Icc a b, HasDerivWithinAt u (w x / C.p x) (Icc a b) x ∧
      HasDerivWithinAt w ((C.q x - lam * C.r x) * u x - C.r x * g x) (Icc a b) x := Iff.rfl

namespace IsSolution

/-- The first equation of the system: `u' = w / p`. -/
theorem hasDerivWithinAt_u (h : C.IsSolution lam g u w) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt u (w x / C.p x) (Icc a b) x := (h x hx).1

/-- The second equation of the system: `w' = (q - lam r) u - r g`. -/
theorem hasDerivWithinAt_w (h : C.IsSolution lam g u w) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt w ((C.q x - lam * C.r x) * u x - C.r x * g x) (Icc a b) x := (h x hx).2

theorem continuousOn_u (h : C.IsSolution lam g u w) : ContinuousOn u (Icc a b) :=
  fun _ hx ↦ (h.hasDerivWithinAt_u hx).continuousWithinAt

theorem continuousOn_w (h : C.IsSolution lam g u w) : ContinuousOn w (Icc a b) :=
  fun _ hx ↦ (h.hasDerivWithinAt_w hx).continuousWithinAt

/-- **Uniqueness for the homogeneous equation.** A solution of the homogeneous equation with
`u(c) = w(c) = 0` at one point `c ∈ [a, b]` vanishes on `[a, b]`, and so does its
quasi-derivative. -/
theorem eq_zero_of_eq_zero (h : C.IsSolution lam 0 u w) {c : ℝ} (hc : c ∈ Icc a b)
    (huc : u c = 0) (hwc : w c = 0) {x : ℝ} (hx : x ∈ Icc a b) : u x = 0 ∧ w x = 0 := by
  -- `(u, w)` and `0` solve the same linear system, whose matrix is continuous on `[a, b]`.
  have hzero := (convex_Icc a b).eqOn_of_hasDerivWithinAt_mulVec
    (M := fun y ↦ !![0, (C.p y)⁻¹; C.q y - lam * C.r y, 0])
    (v := fun y ↦ ![u y, w y]) (w := fun _ ↦ 0)
    (fun i j ↦ ?_) (fun y hy ↦ hasDerivWithinAt_pi.2 fun i ↦ ?_)
    (fun y _ ↦ by simpa only [Matrix.mulVec_zero] using hasDerivWithinAt_const y (Icc a b) 0) hc
    (by simp [huc, hwc]) hx
  · simpa using hzero
  · have hp : ContinuousOn (fun y ↦ (C.p y)⁻¹) (Icc a b) :=
      C.continuousOn_p.inv₀ fun y hy ↦ (C.pos_p y hy).ne'
    have hq : ContinuousOn (fun y ↦ C.q y - lam * C.r y) (Icc a b) :=
      C.continuousOn_q.sub (C.continuousOn_r.const_mul lam)
    fin_cases i <;> fin_cases j <;> simp [continuousOn_const, hp, hq]
  · fin_cases i
    · simpa [Matrix.mulVec, dotProduct, div_eq_inv_mul] using h.hasDerivWithinAt_u hy
    · simpa [Matrix.mulVec, dotProduct] using h.hasDerivWithinAt_w hy

/-- **A nontrivial solution and its quasi-derivative have no common zero.** If `(u, w)` solves the
homogeneous equation and does not vanish identically on `[a, b]`, then `u² + w² > 0` on
`[a, b]`. -/
theorem sq_add_sq_pos (h : C.IsSolution lam 0 u w) (hne : ∃ x ∈ Icc a b, u x ≠ 0 ∨ w x ≠ 0)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 < u x ^ 2 + w x ^ 2 := by
  obtain ⟨y, hy, huw⟩ := hne
  by_contra! hle
  obtain ⟨hux, hwx⟩ := sq_add_sq_eq_zero.1 (hle.antisymm (by positivity))
  have := h.eq_zero_of_eq_zero hx hux hwx hy
  tauto

end IsSolution

end SLCoeffs

end TauCeti
