/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# The Artin–Mazur zeta function of a self-map

For a self-map `f` of a type, write `Nₙ = #Fix(fⁿ)` for the number of fixed points of its `n`-th
iterate, as a `Nat.card`, so `Nₙ = 0` when there are infinitely many. The Artin–Mazur (dynamical)
zeta function of `f` is the formal power series

`ζ_f(t) = exp (∑_{n ≥ 1} Nₙ tⁿ / n)`

over `ℚ` (`Function.artinMazurZeta`). The coefficient at `n = 0` of the series in the exponential
is `N₀ / 0 = 0` in `ℚ`, so the exponential is the substitution of a series without constant term
into `PowerSeries.exp ℚ`. Thus `ζ_f` has constant coefficient one
(`Function.constantCoeff_artinMazurZeta`), and it is characterized by its formal logarithm
`∑ₙ Nₙ tⁿ / n` (`Function.logOf_artinMazurZeta`, together with `PowerSeries.logOf_inj`): the
numbers `Nₙ` are recovered from `ζ_f`, and identities of zeta functions are proved by comparing
logarithms.

In equation (9) of Baake, Roberts and Weiss only the isolated fixed points of the iterates are
counted. That series is equal to `ζ_f` if, for every `n ≥ 1`, the set of fixed points of `fⁿ` is
finite and all its points are isolated in it. If the `Nₙ` grow at most exponentially, `ζ_f` has over
`ℂ` a positive radius of convergence.

## Main definitions

* `Function.artinMazurZeta`: the Artin–Mazur zeta function `exp (∑ #Fix(fⁿ) tⁿ / n)` of a
  self-map `f`.

## Main results

* `Function.constantCoeff_artinMazurZeta`: `ζ_f` has constant coefficient one.
* `Function.logOf_artinMazurZeta`: the formal logarithm of `ζ_f` is `∑ₙ #Fix(fⁿ) tⁿ / n`.

## References

* M. Artin and B. Mazur, *On periodic points*, Ann. of Math. (2) 81 (1965), 82–99.
* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, equation (9).
-/

public section

open PowerSeries

namespace Function

variable {α : Type*}

/-- The **Artin–Mazur zeta function** `exp (∑ₙ #Fix(fⁿ) tⁿ / n)` of a self-map `f`, a formal power
series over `ℚ`. Here `#Fix(fⁿ)` is the `Nat.card` of the set of fixed points of the `n`-th
iterate, which is `0` when this set is infinite, and the term at `n = 0` is `#Fix(f⁰) / 0 = 0`. -/
noncomputable def artinMazurZeta (f : α → α) : ℚ⟦X⟧ :=
  (exp ℚ).subst (mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ))

theorem artinMazurZeta_def (f : α → α) :
    artinMazurZeta f = (exp ℚ).subst (mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ)) :=
  (rfl)

/-- The series `∑ₙ #Fix(fⁿ) tⁿ / n` in the exponential has no constant term. -/
private theorem constantCoeff_mk_inv_smul_natCard (f : α → α) :
    constantCoeff (mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ)) = 0 := by
  simp

/-- The Artin–Mazur zeta function has constant coefficient one. -/
@[simp]
theorem constantCoeff_artinMazurZeta (f : α → α) : constantCoeff (artinMazurZeta f) = 1 :=
  constantCoeff_subst_exp (constantCoeff_mk_inv_smul_natCard f)

/-- The formal logarithm of the Artin–Mazur zeta function of `f` is `∑ₙ #Fix(fⁿ) tⁿ / n`. Since
`PowerSeries.logOf` is injective on series with constant coefficient one
(`PowerSeries.logOf_inj`), this characterizes `artinMazurZeta f`. -/
@[simp]
theorem logOf_artinMazurZeta (f : α → α) :
    logOf (artinMazurZeta f) = mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ) :=
  logOf_subst_exp (constantCoeff_mk_inv_smul_natCard f)

end Function
