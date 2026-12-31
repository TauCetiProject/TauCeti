/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Differential.Independence

/-!
# Regular vector fields on a function field

Let `F / k` be a function field with exact constants over a perfect field `k`. A `k`-derivation `D`
of `F` is a rational vector field on the regular projective model. It is regular at a place `P` if
it preserves the valuation ring `𝒪_P`.

In genus at least two the only derivation regular at every place is zero. Suppose `D ≠ 0`, and let
`x` be a separating element, so `D x ≠ 0`. At a place `P` with uniformizer `t` the chain rule
`D x = (dx/dt) D t` gives `ord_P (D x) = ord_P (dx) + ord_P (D t) ≥ ord_P (dx)`. Summing over all
places, `0 = deg (D x) ≥ deg (dx) = 2g - 2`.

## Main results

* `TauCeti.derivation_eq_zero_of_two_le_genus`: **a function field of genus at least two over a
  perfect exact constant field has no nonzero regular vector fields.**

## References

* The Stacks Project Authors, *The Stacks Project*, Lemma 53.26.3 (tag 0E69; a stable curve has no
  nonzero vector fields).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section IV.1 (the canonical divisor
  has degree `2g - 2`).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Corollary 1.5.16 and Section IV.3.
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [PerfectField k]

/-- **A function field of genus at least two over a perfect exact constant field has no nonzero
regular vector fields**: a derivation that preserves the valuation ring of every place is zero. In
genus zero and one the derivation `d/dx` of `k(x)` and the invariant vector field of an elliptic
curve show that the bound on the genus is needed. -/
theorem derivation_eq_zero_of_two_le_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) {D : Derivation k F F}
    (hD : ∀ (P : Place k F), ∀ z ∈ P.integers, D z ∈ P.integers) : D = 0 := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  by_contra hD0
  have hDx : D x ≠ 0 := fun h0 ↦ hD0 <| Derivation.ext fun z ↦ by
    rw [D.apply_eq_derivativeOfSeparating_smul hx z, h0, smul_zero, zero_apply]
  -- the divisor of `D x` is at least the canonical divisor `(dx)`
  have hle : weilDifferentialDivisor hF hex (weilDifferentialOfSeparating hF hx).property
      (coe_weilDifferentialOfSeparating_ne_zero hF hx) ≤
        Divisor.principal hF (Units.mk0 (D x) hDx) := by
    refine AlgebraicGeometry.WeilDivisor.le_iff.mpr fun P ↦ ?_
    obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    obtain ⟨htr, _⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
    have := P.isSeparable_residueField_of_perfectField hF
    have hDt : 0 ≤ P.ord (D t) := P.mem_integers_iff_ord_nonneg.mp
      (hD P t (P.mem_integers_iff_ord_nonneg.mpr (by omega)))
    have hmul := D.apply_eq_derivativeOfSeparating_smul htr x
    have hord := P.ord_derivativeOfSeparating_eq_sub hF hex htr hx
    rw [weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex htr ht, sub_zero] at hord
    rw [smul_eq_mul] at hmul
    have hne := mul_ne_zero_iff.mp (hmul ▸ hDx)
    rw [Divisor.coeff_principal, coeff_weilDifferentialDivisor, Units.val_mk0, hmul,
      P.ord_mul hne.1 hne.2, hord]
    omega
  have hdeg := Divisor.degree_le_of_le hle
  rw [degree_weilDifferentialDivisor, Divisor.degree_principal] at hdeg
  omega

end TauCeti
