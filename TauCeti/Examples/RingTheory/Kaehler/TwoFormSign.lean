/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.RingTheory.Derivation.PPow

/-!
# The sign in Katz's congruence for a two-form

Let `k` be a commutative ring of characteristic `3`, and let `P = ∂/∂x` on `k[x, y]`. The form
`x ^ 2 y ^ 2 dx ∧ dy` is the Frobenius lift of `τ = dx ∧ dy`, and `y ^ 2 dy` is the Frobenius lift
of the contraction `ι_P τ = dy`.

In the specialization `D = Q = 0` of the congruence for a two-form in characteristic `p = 3`, the
sum over `k + ℓ = 2` reduces to the single term `L_P ^ 2 (ι_P (x ^ 2 y ^ 2 dx ∧ dy))`, where `L_P`
is the Lie derivative. Moreover `P ^ 3 = 0` (`iterate_three_P`) and `Q ^ 3 = 0`, so the term
`- ι_{P^p - Q^p}(ℱ(τ))` vanishes and only the two displayed terms remain. We check that
`L_P ^ 2 (ι_P (x ^ 2 y ^ 2 dx ∧ dy)) + y ^ 2 dy = 0`, while with the other sign the form
`L_P ^ 2 (ι_P (x ^ 2 y ^ 2 dx ∧ dy)) - y ^ 2 dy` is not exact.

## Main declarations

* `TauCeti.Examples.CartierLiftSign.contractLeft_form`: the contraction of `x ^ 2 y ^ 2 dx ∧ dy`
  with `P` is `x ^ 2 y ^ 2 dy`.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP`: two Lie derivatives of `x ^ 2 y ^ 2 dy` along `P`
  give `2 y ^ 2 dy`.
* `TauCeti.Examples.CartierLiftSign.iterate_three_P`: in characteristic `3`, `(P k)^[3] f = 0`.
* `TauCeti.Examples.CartierLiftSign.add_eq_zero`:
  `L_P ^ 2 (x ^ 2 y ^ 2 dy) + y ^ 2 dy = 0` in characteristic `3`.
* `TauCeti.Examples.CartierLiftSign.sub_notMem_range`: for nontrivial `k` of characteristic `3`,
  `L_P ^ 2 (x ^ 2 y ^ 2 dy) - y ^ 2 dy` is not exact.
-/

namespace TauCeti.Examples.CartierLiftSign

open _root_.KaehlerDifferential MvPolynomial KaehlerDeRham CliffordAlgebra

section Semiring

variable (k : Type*) [CommSemiring k]

/-- The polynomial ring `k[x, y]`, with `x = X 0` and `y = X 1`. -/
public abbrev Poly : Type _ := MvPolynomial (Fin 2) k

/-- The derivation `P = ∂/∂x`. -/
public noncomputable abbrev P : Derivation k (Poly k) (Poly k) := pderiv 0

/-- In characteristic `3`, the third iterate of `P = ∂/∂x` vanishes. -/
public theorem iterate_three_P [CharP k 3] (f : Poly k) : (P k)^[3] f = 0 := by
  have : ExpChar (Poly k) 3 := ExpChar.prime Nat.prime_three
  have h0 : (P k).pPow 3 = 0 := MvPolynomial.derivation_ext fun i ↦ by
    rw [zero_apply]
    exact (P k).pPow_apply_eq_zero_of_apply_apply_eq_zero 3 (by decide)
      (by simp [P, pderiv_X, Pi.single_apply, apply_ite])
  rw [← (P k).pPow_apply 3, h0, zero_apply]

end Semiring

variable (k : Type*) [CommRing k]

/-- The exact form `df` in the de Rham algebra. -/
public noncomputable abbrev form (f : Poly k) : ExteriorAlgebra (Poly k) Ω[Poly k⁄k] :=
  ExteriorAlgebra.ι (Poly k) (D k (Poly k) f)

/-- The Lie derivative along `P` on the de Rham algebra. -/
public noncomputable abbrev lieP : Module.End k (ExteriorAlgebra (Poly k) Ω[Poly k⁄k]) :=
  (P k).deRhamLieDeriv (P k).D_apply_algebraMap_eq_zero

/-- The contraction of `x ^ 2 y ^ 2 dx ∧ dy` with `P` is `x ^ 2 y ^ 2 dy`. -/
public theorem contractLeft_form :
    contractLeft (Q := (0 : QuadraticForm (Poly k) Ω[Poly k⁄k])) (P k).liftKaehlerDifferential
      ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • (form k (X 0) * form k (X 1))) =
      (X 0 ^ 2 * X 1 ^ 2 : Poly k) • form k (X 1) := by
  rw [_root_.map_smul, form, form, ExteriorAlgebra.ι, contractLeft_ι_mul, contractLeft_ι]
  simp

/-- Two Lie derivatives of `x ^ 2 y ^ 2 dy` along `P` give `2 y ^ 2 dy`. -/
public theorem lieP_lieP :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • form k (X 1))) =
      (2 * X 1 ^ 2 : Poly k) • form k (X 1) := by
  simp [Derivation.deRhamLieDeriv_smul, mul_comm]

variable [CharP k 3]

/-- The congruence with the correct sign (with `D = Q = 0` and `P ^ 3 = 0`, see `iterate_three_P`):
the sum is zero. -/
public theorem add_eq_zero :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • form k (X 1))) +
      (X 1 ^ 2 : Poly k) • form k (X 1) = 0 := by
  have h3 : (3 : Poly k) = 0 := by exact_mod_cast CharP.cast_eq_zero (Poly k) 3
  rw [lieP_lieP, ← add_smul, show (2 * X 1 ^ 2 + X 1 ^ 2 : Poly k) = 3 * X 1 ^ 2 by ring, h3,
    zero_mul, zero_smul]

/-- With the other sign the difference is not exact. -/
public theorem sub_notMem_range [Nontrivial k] :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • form k (X 1))) -
      (X 1 ^ 2 : Poly k) • form k (X 1) ∉ LinearMap.range (extDeriv k (Poly k)) := by
  rw [lieP_lieP, ← sub_smul, show (2 * X 1 ^ 2 - X 1 ^ 2 : Poly k) = X 1 ^ 2 by ring, form,
    ← _root_.map_smul, ι_mem_range_extDeriv_iff]
  rintro ⟨f, hf⟩
  have h : pderiv 1 f = (X 1 ^ 2 : Poly k) := by
    simpa using congrArg (pderiv (R := k) (1 : Fin 2)).liftKaehlerDifferential hf
  -- the coefficient of `y ^ 2` in `∂f/∂y` is a multiple of `3`, and in `y ^ 2` it is `1`
  have h1 := congrArg (fun g : Poly k ↦ g.coeff (Finsupp.single 1 2)) h
  have h3 : (2 + 1 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  simp only [coeff_pderiv, Finsupp.single_eq_same, Nat.cast_ofNat, h3, mul_zero, coeff_X_pow,
    ↓reduceIte] at h1
  exact zero_ne_one h1

end TauCeti.Examples.CartierLiftSign
