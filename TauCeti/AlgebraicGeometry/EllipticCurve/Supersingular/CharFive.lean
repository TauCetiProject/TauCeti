/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.JInvariant
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Supersingular

/-!
# Supersingular reduction of the j-invariant above five

In characteristic five the Legendre Hasse polynomial is `X² - X + 1`, the factor
whose cube occurs in the numerator of the Legendre j-invariant. Hence the only
supersingular j-invariant is zero.

Over a valued field of residue characteristic five, the integral j-invariants
with supersingular residue therefore form the open unit ball. This gives the local
condition for potentially good supersingular reduction in the 3–5 switch.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, III.1.7 and V.4.1(b).
-/

public section

open TauCeti WeierstrassCurve

variable {K : Type*} [Field K]

private theorem legendre_char_five [CharP K 5] (l : K) [(legendre l).IsElliptic] :
    (legendre l).IsSupersingular 5 ↔ (legendre l).j = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (by norm_num [ringChar.eq K 5])
  obtain ⟨h₀, h₁⟩ := (isElliptic_legendre_iff_ne_zero l h₂).mp inferInstance
  have h₂₅₆ : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2 ^ 8 by norm_num]
    exact pow_ne_zero _ h₂
  have heval : (legendreHassePolynomial K 2).eval l = l ^ 2 - l + 1 := by
    norm_num [eval_legendreHassePolynomial, Finset.sum_range_succ]
    linear_combination l * CharP.ofNat_eq_zero K 5
  rw [isSupersingular_legendre_iff_eval_legendreHassePolynomial_eq_zero (p := 5) l (by decide),
    show (5 - 1) / 2 = (2 : ℕ) by decide, heval, legendre_j, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁.symm))),
    mul_eq_zero, or_iff_right h₂₅₆, pow_eq_zero_iff (by decide : 3 ≠ 0)]

/-- In characteristic five an elliptic curve is supersingular exactly when its
j-invariant vanishes. -/
theorem WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_five [CharP K 5]
    {W : WeierstrassCurve K} [W.IsElliptic] : W.IsSupersingular 5 ↔ W.j = 0 := by
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (by norm_num [ringChar.eq K 5])
  obtain ⟨L, _, _, _, _, C, B, hC⟩ :=
    W.exists_variableChange_smul_baseChange_eq_freyCurve_one h₂
  have : CharP L 5 := charP_of_injective_algebraMap (algebraMap K L).injective 5
  have : (W.baseChange L).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  rw [← neg_neg B, ← legendre_eq_freyCurve] at hC
  have : (legendre (-B)).IsElliptic := hC ▸ inferInstance
  have hj : (C • W.baseChange L).j = (legendre (-B)).j := by simp only [hC]
  have hmap : (W.baseChange L).j = algebraMap K L W.j := W.map_j _
  rw [← isSupersingular_baseChange_iff L, ← isSupersingular_variableChange_iff C,
    hC, legendre_char_five, ← hj, variableChange_j, hmap, FaithfulSMul.algebraMap_eq_zero_iff]

/-- In characteristic five the supersingular j-locus is the singleton `{0}`. -/
theorem TauCeti.supersingularJInvariants_eq_singleton_of_char_five (K : Type*) [Field K]
    [CharP K 5] : supersingularJInvariants K 5 = {0} :=
  supersingularJInvariants_eq_singleton_of_criterion K
    fun W _ ↦ W.isSupersingular_iff_j_eq_zero_of_char_five

open IsLocalRing

/-- Above five, the integral j-invariants with supersingular residue form the open unit ball.
In the valuative topology this ball is clopen by `Valuation.isClopen_ball` and
`Valuation.restrict_lt_one_iff`. -/
theorem Valuation.image_preimage_supersingularJInvariants_of_char_five
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    [CharP (ResidueField v.valuationSubring) 5] :
    ((↑) : v.valuationSubring → K) ''
        (residue v.valuationSubring ⁻¹'
          supersingularJInvariants (ResidueField v.valuationSubring) 5) =
      {j | v j < 1} := by
  rw [supersingularJInvariants_eq_singleton_of_char_five]
  ext j
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, residue_eq_zero_iff,
    v.mem_maximalIdeal_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · exact fun hj ↦ ⟨⟨j, hj.le⟩, hj, rfl⟩
