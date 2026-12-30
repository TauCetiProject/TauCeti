/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Iterates of a weighted derivative

For a weight `w : 𝕜 → 𝕜`, this file treats the iterates of the first-order operator
`g ↦ (x ↦ w x • (d/dx)(w x • g(x)))`. Classical derivative formulas for hypergeometric functions
are stated with the weights `w x = x` and `w x = 1 - x`. The iterates of the simpler operator
`g ↦ (x ↦ w x • g′(x))` also commute with multiplication by constants; with `w x = x⁻¹` this is the
operator `x⁻¹ d/dx` of the ladder relations of the Bessel functions.

## Main results

* `Set.EqOn.iterate_smul_deriv_smul_of_isOpen`: the iterates of
  `g ↦ (x ↦ w x • (d/dx)(w x • g(x)))` respect agreement on an open set.
* `TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower`: if the operator sends each member of a
  sequence of functions to the next one on an open set, then its `n`-th iterate sends the zeroth
  member to the `n`-th one there.
* `TauCeti.weight_smul_deriv_smul_const_smul`: one step of the operator on a constant multiple.
* `TauCeti.iterate_weight_smul_deriv_smul_const_smul`: the iterates commute with multiplication by
  a constant.
* `TauCeti.iterate_weight_mul_deriv_mul_const_mul` gives the pointwise field-valued formula.
* `TauCeti.iterate_weight_smul_deriv_const_smul`: the iterates of `g ↦ (x ↦ w x • g′(x))` commute
  with multiplication by a constant.
* `TauCeti.iterate_weight_mul_deriv_const_mul` gives the field-valued formula.
-/

-- The agreement and tower proofs generalize the identity-weight proofs from
-- TauCeti.Analysis.Calculus.IteratedDeriv.Basic at revision 5d07c806703.
public section

open scoped Topology

/-- The iterates of the operator `g ↦ (x ↦ w x • (d/dx)(w x • g(x)))` applied to two functions that
agree on an open set `U` agree on `U`. -/
theorem Set.EqOn.iterate_smul_deriv_smul_of_isOpen {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : 𝕜 → E} {U : Set 𝕜} (hfg : Set.EqOn f g U)
    (hU : IsOpen U) (w : 𝕜 → 𝕜) (n : ℕ) :
    -- `_root_.deriv`: inside this declaration `deriv` would resolve to `Set.EqOn.deriv`.
    Set.EqOn ((fun g x ↦ w x • _root_.deriv (fun t ↦ w t • g t) x)^[n] f)
      ((fun g x ↦ w x • _root_.deriv (fun t ↦ w t • g t) x)^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU.mem_nhds hx] with t ht
    rw [ih ht]

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In a sequence of functions linked on an open set `U` by the operator
`g ↦ (x ↦ w x • (d/dx)(w x • g(x)))`, so that it sends each of the first `n` members to the next
one on `U`, the `n`-th iterate of the operator applied to the zeroth function agrees with the
`n`-th function on `U`. -/
theorem iterate_weight_smul_deriv_smul_eqOn_of_tower (w : 𝕜 → 𝕜) {F : ℕ → 𝕜 → E} {U : Set 𝕜}
    (hU : IsOpen U) {n : ℕ}
    (hF : ∀ k < n, ∀ x ∈ U, w x • deriv (fun t ↦ w t • F k t) x = F (k + 1) x) :
    Set.EqOn ((fun g x ↦ w x • deriv (fun t ↦ w t • g t) x)^[n] (F 0)) (F n) U := by
  induction n with
  | zero => exact Set.eqOn_refl _ _
  | succ n ih =>
    intro x hx
    have h : (fun t ↦ w t • ((fun g x ↦ w x • deriv (fun t ↦ w t • g t) x)^[n] (F 0)) t) =ᶠ[𝓝 x]
        fun t ↦ w t • F n t :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun t ht ↦
        congrArg (w t • ·) (ih (fun k hk ↦ hF k (Nat.lt_succ_of_lt hk)) ht)
    rw [Function.iterate_succ_apply', h.deriv_eq]
    exact hF n n.lt_succ_self x hx

/-- One step of the operator `g ↦ (x ↦ w x • (d/dx)(w x • g(x)))` on a constant multiple: if
`w • g` has derivative `g'` at `z`, the operator sends `C • g` to `C • w z • g'` at `z`. -/
theorem weight_smul_deriv_smul_const_smul (w : 𝕜 → 𝕜) (C : 𝕜) {g : 𝕜 → E} {g' : E} {z : 𝕜}
    (h : HasDerivAt (fun t ↦ w t • g t) g' z) :
    w z • deriv (fun t ↦ w t • C • g t) z = C • w z • g' := by
  simp only [smul_comm _ C, deriv_fun_const_smul_field, h.deriv]

/-- The iterates of the operator `g ↦ (x ↦ w x • (d/dx)(w x • g(x)))` commute with multiplication
by a constant; no differentiability is needed. -/
theorem iterate_weight_smul_deriv_smul_const_smul (w : 𝕜 → 𝕜) (c : 𝕜) (g : 𝕜 → E) (n : ℕ) :
    (fun g x ↦ w x • deriv (fun t ↦ w t • g t) x)^[n] (c • g) =
      c • (fun g x ↦ w x • deriv (fun t ↦ w t • g t) x)^[n] g := by
  have h : Function.Commute (fun g : 𝕜 → E ↦ fun x ↦ w x • deriv (fun t ↦ w t • g t) x)
      (fun g ↦ c • g) := fun g ↦ by
    funext x
    simp only [Pi.smul_apply, smul_comm _ c, deriv_fun_const_smul_field]
  exact (h.iterate_left n) g

/-- The iterates of `g ↦ (z ↦ w(z) (d/dz)(w(z) g(z)))` commute with multiplication by a
constant. -/
theorem iterate_weight_mul_deriv_mul_const_mul (w : 𝕜 → 𝕜) (C : 𝕜) (g : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    (fun g : 𝕜 → 𝕜 ↦ fun z ↦ w z * deriv (fun t ↦ w t * g t) z)^[n] (fun t ↦ C * g t) z =
      C * (fun g : 𝕜 → 𝕜 ↦ fun z ↦ w z * deriv (fun t ↦ w t * g t) z)^[n] g z := by
  simpa only [Pi.smul_def, smul_eq_mul] using
    congrFun (iterate_weight_smul_deriv_smul_const_smul w C g n) z

/-- The iterates of the operator `g ↦ (x ↦ w x • g′(x))` commute with multiplication by a constant;
no differentiability is needed. -/
theorem iterate_weight_smul_deriv_const_smul (w : 𝕜 → 𝕜) (c : 𝕜) (g : 𝕜 → E) (n : ℕ) :
    (fun g x ↦ w x • deriv g x)^[n] (c • g) = c • (fun g x ↦ w x • deriv g x)^[n] g := by
  have h : Function.Commute (fun g : 𝕜 → E ↦ fun x ↦ w x • deriv g x) (fun g ↦ c • g) :=
    fun g ↦ by
      funext x
      simp only [Pi.smul_apply, smul_comm _ c, deriv_const_smul_field]
  exact (h.iterate_left n) g

/-- The iterates of the operator `g ↦ (z ↦ w(z) g′(z))` commute with multiplication by a constant;
no differentiability is needed. -/
theorem iterate_weight_mul_deriv_const_mul (w : 𝕜 → 𝕜) (C : 𝕜) (g : 𝕜 → 𝕜) (n : ℕ) :
    (fun (g : 𝕜 → 𝕜) (z : 𝕜) ↦ w z * deriv g z)^[n] (fun z ↦ C * g z) =
      fun z ↦ C * (fun (g : 𝕜 → 𝕜) (z : 𝕜) ↦ w z * deriv g z)^[n] g z := by
  simpa only [Pi.smul_def, smul_eq_mul] using iterate_weight_smul_deriv_const_smul w C g n

end TauCeti
