/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.RingTheory.Derivation.PPow

/-!
# The sign in Katz's congruence for a two-form

Let `P` and `Q` be derivations of a polynomial ring in characteristic `p` that extend the same
derivation `D` of the base ring, where `Q` kills the coordinates `x_i`. Write `L_P` and `L_Q` for
the Lie derivatives and `ι` for the contraction. Let `ℱ` be the ring endomorphism of the algebra
of differential forms that is the `p`-th power map on the base ring and satisfies
`ℱ(x_i) = x_i ^ p` and `ℱ(dx_i) = x_i ^ (p - 1) dx_i`. For a two-form `τ`, Katz's congruence says
that
`∑_{i + j = p - 1} L_P ^ i (ι_{P - Q} (L_Q ^ j (ℱ τ))) - ι_{P ^ p - Q ^ p} (ℱ τ) + ℱ(ι_{P - Q} τ)`
is exact.

This file checks the last sign in the case `p = 3`, `τ = dx ∧ dy`, `D = Q = 0` and `P = ∂/∂x` on
`k[x, y]`, where `k` is a commutative ring of characteristic `3`. The values of `ℱ` are written out
by hand: `ℱ τ = x ^ 2 y ^ 2 dx ∧ dy` and `ℱ(ι_P τ) = ℱ(dy) = y ^ 2 dy`. Since `Q = 0`, the sum
reduces to the term `L_P ^ 2 (ι_P (ℱ τ))`. Since `P ^ 3 = 0` (`Derivation.pPow_pderiv`) and
`Q ^ 3 = 0`, the term `ι_{P ^ 3 - Q ^ 3} (ℱ τ)` vanishes. The remaining sum
`L_P ^ 2 (x ^ 2 y ^ 2 dy) + y ^ 2 dy` is zero, while with the other sign the form
`L_P ^ 2 (x ^ 2 y ^ 2 dy) - y ^ 2 dy` is not exact.

## Main declarations

* `TauCeti.Examples.CartierLiftSign.contractLeft_smul_dForm_mul_dForm`: the contraction of
  `x ^ 2 y ^ 2 dx ∧ dy` with `P` is `x ^ 2 y ^ 2 dy`.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP`: two Lie derivatives of `x ^ 2 y ^ 2 dy` along `P`
  give `2 y ^ 2 dy`.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP_add_eq_zero`:
  `L_P ^ 2 (x ^ 2 y ^ 2 dy) + y ^ 2 dy = 0` in characteristic `3`.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP_sub_notMem_range_extDeriv`: in characteristic `3`,
  `L_P ^ 2 (x ^ 2 y ^ 2 dy) - y ^ 2 dy` is not exact.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 3.5.0 and Calculation 3.5.5.
-/

namespace TauCeti.Examples.CartierLiftSign

open _root_.KaehlerDifferential MvPolynomial KaehlerDeRham CliffordAlgebra

section Semiring

variable (k : Type*) [CommSemiring k]

/-- The polynomial ring `k[x, y]`, with `x = X 0` and `y = X 1`. -/
public abbrev Poly : Type _ := MvPolynomial (Fin 2) k

/-- The derivation `P = ∂/∂x`. -/
public noncomputable abbrev P : Derivation k (Poly k) (Poly k) := pderiv 0

/-- In characteristic `3`, the third power of `P = ∂/∂x` vanishes, so the congruence has no term
`ι_{P ^ 3 - Q ^ 3} (ℱ τ)` here. -/
example [CharP k 3] : (P k).pPow 3 = 0 :=
  Derivation.pPow_pderiv 3 0

end Semiring

variable (k : Type*) [CommRing k]

/-- The exact form `df` in the de Rham algebra. -/
public noncomputable abbrev dForm (f : Poly k) : ExteriorAlgebra (Poly k) Ω[Poly k⁄k] :=
  ExteriorAlgebra.ι (Poly k) (D k (Poly k) f)

/-- The Lie derivative along `P` on the de Rham algebra. -/
public noncomputable abbrev lieP : Module.End k (ExteriorAlgebra (Poly k) Ω[Poly k⁄k]) :=
  (P k).deRhamLieDeriv (P k).D_apply_algebraMap_eq_zero

/-- The contraction of `x ^ 2 y ^ 2 dx ∧ dy` with `P` is `x ^ 2 y ^ 2 dy`. -/
public theorem contractLeft_smul_dForm_mul_dForm :
    contractLeft (Q := (0 : QuadraticForm (Poly k) Ω[Poly k⁄k])) (P k).liftKaehlerDifferential
      ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • (dForm k (X 0) * dForm k (X 1))) =
      (X 0 ^ 2 * X 1 ^ 2 : Poly k) • dForm k (X 1) := by
  rw [_root_.map_smul, dForm, dForm, ExteriorAlgebra.ι, contractLeft_ι_mul, contractLeft_ι]
  simp

/-- Two Lie derivatives of `x ^ 2 y ^ 2 dy` along `P` give `2 y ^ 2 dy`. -/
public theorem lieP_lieP :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • dForm k (X 1))) =
      (2 * X 1 ^ 2 : Poly k) • dForm k (X 1) := by
  simp [Derivation.deRhamLieDeriv_smul, mul_comm]

variable [CharP k 3]

/-- In characteristic `3`, `L_P ^ 2 (x ^ 2 y ^ 2 dy) + y ^ 2 dy = 0`. This is the specialized
congruence with its correct sign. -/
public theorem lieP_lieP_add_eq_zero :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • dForm k (X 1))) +
      (X 1 ^ 2 : Poly k) • dForm k (X 1) = 0 := by
  have h3 : (3 : Poly k) = 0 := by exact_mod_cast CharP.cast_eq_zero (Poly k) 3
  rw [lieP_lieP, ← add_smul, show (2 * X 1 ^ 2 + X 1 ^ 2 : Poly k) = 3 * X 1 ^ 2 by ring, h3,
    zero_mul, zero_smul]

/-- In characteristic `3`, `L_P ^ 2 (x ^ 2 y ^ 2 dy) - y ^ 2 dy` is not exact, so the opposite sign
fails. -/
public theorem lieP_lieP_sub_notMem_range_extDeriv :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • dForm k (X 1))) -
      (X 1 ^ 2 : Poly k) • dForm k (X 1) ∉ LinearMap.range (extDeriv k (Poly k)) := by
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (v := 3) (by decide)
  rw [lieP_lieP, ← sub_smul, show (2 * X 1 ^ 2 - X 1 ^ 2 : Poly k) = X 1 ^ 2 by ring, dForm,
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
