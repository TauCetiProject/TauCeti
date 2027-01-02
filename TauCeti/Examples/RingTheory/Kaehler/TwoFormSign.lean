/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Lift
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Isomorphism
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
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
`k[x, y]`, where `k` is a commutative ring of characteristic `3`. We use `KaehlerDeRham.cartierLift`
to compute `ℱ τ = x ^ 2 y ^ 2 dx ∧ dy` and `ℱ(ι_P τ) = ℱ(dy) = y ^ 2 dy`. Since `Q = 0`, the sum
reduces to the term `L_P ^ 2 (ι_P (ℱ τ))`. Since `P ^ 3 = 0` (`Derivation.pPow_pderiv`) and
`Q ^ 3 = 0`, the term `ι_{P ^ 3 - Q ^ 3} (ℱ τ)` vanishes. The remaining sum
`L_P²(ι_P(ℱ τ)) + ℱ(ι_P τ)` is zero, while with the other sign the form
`L_P²(ι_P(ℱ τ)) - ℱ(ι_P τ)` is not exact.

## Main declarations

* `TauCeti.Examples.CartierLiftSign.contractLeft_smul_dForm_mul_dForm`: the contraction of
  `a dx ∧ dy` with `P` is `a dy`.
* `TauCeti.Examples.CartierLiftSign.cartierLift_dForm_mul_dForm`: the Cartier lift of `dx ∧ dy`.
* `TauCeti.Examples.CartierLiftSign.contractLeft_cartierLift_dForm_mul_dForm`,
  `TauCeti.Examples.CartierLiftSign.cartierLift_contractLeft_dForm_mul_dForm` and
  `TauCeti.Examples.CartierLiftSign.lieP_lieP_contractLeft_cartierLift_dForm_mul_dForm`: the
  component computations.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP`: two Lie derivatives of `x ^ 2 y ^ 2 dy` along `P`
  give `2 y ^ 2 dy`.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP_add_eq_zero`:
  `L_P²(ι_P(ℱ τ)) + ℱ(ι_P τ) = 0` in characteristic `3`.
* `TauCeti.Examples.CartierLiftSign.lieP_lieP_sub_notMem_range_extDeriv`: in characteristic `3`,
  `L_P²(ι_P(ℱ τ)) - ℱ(ι_P τ)` is not exact.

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

/-- The contraction of `a dx ∧ dy` with `P` is `a dy`. -/
public theorem contractLeft_smul_dForm_mul_dForm (a : Poly k) :
    contractLeft (Q := (0 : QuadraticForm (Poly k) Ω[Poly k⁄k])) (P k).liftKaehlerDifferential
      (a • (dForm k (X 0) * dForm k (X 1))) =
      a • dForm k (X 1) := by
  rw [_root_.map_smul, dForm, dForm, ExteriorAlgebra.ι, contractLeft_ι_mul, contractLeft_ι]
  simp

/-- Two Lie derivatives of `x ^ 2 y ^ 2 dy` along `P` give `2 y ^ 2 dy`. -/
public theorem lieP_lieP :
    lieP k (lieP k ((X 0 ^ 2 * X 1 ^ 2 : Poly k) • dForm k (X 1))) =
      (2 * X 1 ^ 2 : Poly k) • dForm k (X 1) := by
  simp [Derivation.deRhamLieDeriv_smul, mul_comm]

variable [CharP k 3]

local notation "ℱ" => cartierLift 3 (mvPolynomialBasis k (Fin 2)) X
local notation "τ" => dForm k (X 0) * dForm k (X 1)
local notation "ιP" => contractLeft (Q := (0 : QuadraticForm (Poly k) Ω[Poly k⁄k]))
  (Derivation.liftKaehlerDifferential (P k))

private theorem lift_dForm (i : Fin 2) :
    ℱ (dForm k (X i)) = (X i ^ 2 : Poly k) • dForm k (X i) := by
  simpa only [mvPolynomialBasis_apply, dForm] using
    cartierLift_ι_basis 3 (mvPolynomialBasis k (Fin 2)) X i

/-- The Cartier lift of `dx ∧ dy` is `x² y² dx ∧ dy`. -/
public theorem cartierLift_dForm_mul_dForm :
    ℱ τ = (X 0 ^ 2 * X 1 ^ 2 : Poly k) • τ := by
  rw [map_mul, lift_dForm, lift_dForm, smul_mul_smul_comm]

/-- Contraction of the lifted two-form gives `x² y² dy`. -/
public theorem contractLeft_cartierLift_dForm_mul_dForm :
    ιP (ℱ τ) = (X 0 ^ 2 * X 1 ^ 2 : Poly k) • dForm k (X 1) := by
  rw [cartierLift_dForm_mul_dForm, contractLeft_smul_dForm_mul_dForm]

/-- The Cartier lift of the contraction of `dx ∧ dy` is `y² dy`. -/
public theorem cartierLift_contractLeft_dForm_mul_dForm :
    ℱ (ιP τ) = (X 1 ^ 2 : Poly k) • dForm k (X 1) := by
  have h : ιP τ = dForm k (X 1) := by
    simpa only [one_smul] using contractLeft_smul_dForm_mul_dForm k 1
  rw [h, lift_dForm]

/-- Two Lie derivatives of the contracted Cartier lift give `2 y² dy`. -/
public theorem lieP_lieP_contractLeft_cartierLift_dForm_mul_dForm :
    lieP k (lieP k (ιP (ℱ τ))) = (2 * X 1 ^ 2 : Poly k) • dForm k (X 1) := by
  rw [contractLeft_cartierLift_dForm_mul_dForm, lieP_lieP]

/-- For `τ = dx ∧ dy`, Katz’s identity `L_P²(ι_P(ℱ τ)) + ℱ(ι_P τ) = 0` holds in characteristic 3. -/
public theorem lieP_lieP_add_eq_zero :
    lieP k (lieP k (ιP (ℱ τ))) + ℱ (ιP τ) = 0 := by
  have h3 : (3 : Poly k) = 0 := by exact_mod_cast CharP.cast_eq_zero (Poly k) 3
  rw [lieP_lieP_contractLeft_cartierLift_dForm_mul_dForm, cartierLift_contractLeft_dForm_mul_dForm,
    ← add_smul,
    show (2 * X 1 ^ 2 + X 1 ^ 2 : Poly k) = 3 * X 1 ^ 2 by ring, h3, zero_mul, zero_smul]

/-- For `τ = dx ∧ dy`, the form `L_P²(ι_P(ℱ τ)) - ℱ(ι_P τ)` is not exact in characteristic 3. -/
public theorem lieP_lieP_sub_notMem_range_extDeriv :
    lieP k (lieP k (ιP (ℱ τ))) - ℱ (ιP τ) ∉ LinearMap.range (extDeriv k (Poly k)) := by
  have : Nontrivial k := CharP.nontrivial_of_char_ne_one (v := 3) (by decide)
  rw [contractLeft_cartierLift_dForm_mul_dForm, cartierLift_contractLeft_dForm_mul_dForm, lieP_lieP,
    ← sub_smul,
    show (2 * X 1 ^ 2 - X 1 ^ 2 : Poly k) = X 1 ^ 2 by ring]
  have h := (mvPolynomialCohomologyBasis 3 k (Fin 2)).ne_zero (0, {1})
  rw [mvPolynomialCohomologyBasis_eq_mk, ne_eq, IsDGAlgebra.quotientMk_eq_zero_iff,
    IsDGAlgebra.mem_boundaries] at h
  simpa [TauCeti.ExteriorAlgebra.basis_singleton, mvPolynomialBasis_apply, dForm,
    X_pow_eq_monomial] using h

end TauCeti.Examples.CartierLiftSign
