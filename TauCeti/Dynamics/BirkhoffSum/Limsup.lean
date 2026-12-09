/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
import TauCeti.Topology.Instances.EReal

/-!
# Orbit invariance of extended-real `limsup` and `liminf` of Birkhoff averages

For any self-map `T : Ω → Ω` and any real-valued function `g : Ω → ℝ` (requiring no measure theory
or boundedness), shifting the starting point along an orbit from `x` to `T x` leaves both the
extended-real `limsup` and `liminf` of `birkhoffAverage ℝ T g n` unchanged.

## Main results

* `TauCeti.coe_birkhoffAverage_eq_neg_neg` — coercing the Birkhoff averages of `g` to `EReal`
  negates the coerced Birkhoff averages of `-g`.
* `TauCeti.limsup_birkhoffAverage_apply_eq_limsup_birkhoffAverage` — orbit invariance of the
  extended-real `limsup` of Birkhoff averages.
* `TauCeti.liminf_birkhoffAverage_apply_eq_liminf_birkhoffAverage` — orbit invariance of the
  extended-real `liminf` of Birkhoff averages.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- Coercing the Birkhoff averages of `g` to `EReal` negates the coerced Birkhoff averages of
`-g`. -/
theorem coe_birkhoffAverage_eq_neg_neg {Ω : Type*} (T : Ω → Ω) (g : Ω → ℝ) (x : Ω) :
    (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) =
      -(fun n ↦ ((birkhoffAverage ℝ T (-g) n x : ℝ) : EReal)) := by
  ext n
  simp [birkhoffAverage_neg_apply]

/-- The extended-real `limsup` of the Birkhoff averages of a real-valued function along a forward
orbit is invariant under shifting the starting point from `x` to `T x`. -/
theorem limsup_birkhoffAverage_apply_eq_limsup_birkhoffAverage {Ω : Type*} (T : Ω → Ω)
    (g : Ω → ℝ) (x : Ω) :
    limsup (fun n ↦ ((birkhoffAverage ℝ T g n (T x) : ℝ) : EReal)) atTop =
      limsup (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) atTop := by
  -- Re-index `A_n(x)` to `A_{n+1}(x) = (S_n(T x) + g x) / (n + 1)`.
  rw [← limsup_nat_add (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) 1]
  have heq : (fun n ↦ ((birkhoffAverage ℝ T g (n + 1) x : ℝ) : EReal)) =
      fun n ↦ (((birkhoffSum T g n (T x) + g x) / ((n : ℝ) + 1) : ℝ) : EReal) := by
    ext n
    congr 1
    simp only [birkhoffAverage, birkhoffSum_succ_apply', smul_eq_mul, inv_mul_eq_div]
    push_cast
    ring
  have heq' : (fun n ↦ ((birkhoffAverage ℝ T g n (T x) : ℝ) : EReal)) =
      fun n ↦ ((birkhoffSum T g n (T x) / n : ℝ) : EReal) := by
    ext n
    simp only [birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
  rw [heq, heq', EReal.limsup_add_div_natCast_add]

/-- The extended-real `liminf` of the Birkhoff averages of a real-valued function along a forward
orbit is invariant under shifting the starting point from `x` to `T x`. -/
theorem liminf_birkhoffAverage_apply_eq_liminf_birkhoffAverage {Ω : Type*} (T : Ω → Ω)
    (g : Ω → ℝ) (x : Ω) :
    liminf (fun n ↦ ((birkhoffAverage ℝ T g n (T x) : ℝ) : EReal)) atTop =
      liminf (fun n ↦ ((birkhoffAverage ℝ T g n x : ℝ) : EReal)) atTop := by
  rw [coe_birkhoffAverage_eq_neg_neg T g (T x), coe_birkhoffAverage_eq_neg_neg T g x,
    EReal.liminf_neg, EReal.liminf_neg, limsup_birkhoffAverage_apply_eq_limsup_birkhoffAverage]

end TauCeti
