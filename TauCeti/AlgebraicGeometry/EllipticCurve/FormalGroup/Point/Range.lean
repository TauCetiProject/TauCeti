/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.AdicCompletion

/-!
# The range of the formal parametrisation

`Point/AdicCompletion.lean` maps the formal-group parameters of the maximal ideal of `𝒪_v`
injectively into the points of the curve over the completion `K_v`. This file computes the image
of that map: a point is parametrised exactly when it is the point at infinity, or its
`x`-coordinate has a pole. Together with the injectivity already proved, this identifies the
formal group `Ê(𝔪)` with the points that reduce to infinity on the given integral equation `C`.
The equation need not be minimal. When it is, these points form the kernel of reduction `E₁(K_v)`
of Silverman AEC VII.2.2, whose statement assumes a minimal equation; on another integral equation
of the same curve the set can be different.

The image is described by the valuation of the `x`-coordinate, which is the condition that cuts
out that set: an affine point of `E(K_v)` reduces to the point at infinity exactly when its
`x`-coordinate has a pole. The point at infinity itself is listed separately, since its `xCoord` is
`0` by convention. Neither reduction nor `E₁` is named below, no reduction map on points entering
the statements.

## Main results

* `WeierstrassCurve.valuation_xCoord_formalPoint_mul_sq`: a parameter `t ≠ 0` determines the
  valuation of the `x`-coordinate of its point, `v(x) · v(t) ^ 2 = 1`.
* `WeierstrassCurve.one_lt_valuation_xCoord_formalPoint` and
  `WeierstrassCurve.exists_formalPoint_eq_of_one_lt_valuation_xCoord`: the two inclusions over an
  adic completion.
* `WeierstrassCurve.range_formalPointHomAdicCompletion`: the range itself. Since the left-hand
  side is the range of an additive homomorphism, this exhibits the set of points on the right as
  a subgroup.
* `WeierstrassCurve.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_notMem_range`: outside
  the range both coordinates are integral.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1 and VII.2.2.

## Provenance

The parametrisation whose image is computed here, and its injectivity, come from the Stoll
development pinned in `Point/Basic.lean`'s provenance.
-/

public section

namespace WeierstrassCurve

section AdicCompletion

open IsDedekindDomain

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A)

local notation "O_u" => u.adicCompletionIntegers F
local notation "F_u" => u.adicCompletion F
local notation "m_u" => IsLocalRing.maximalIdeal O_u

variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [(C.baseChange (u.adicCompletion F)).IsElliptic]

open scoped Classical in
/-- **The valuation of the `x`-coordinate of a parametrised point**: for a nonzero parameter `t`
in the maximal ideal, `v(x) · v(t) ^ 2 = 1`. -/
theorem valuation_xCoord_formalPoint_mul_sq {t : O_u} (ht : t ∈ m_u) (ht0 : t ≠ 0) :
    Valued.v ((C.formalPoint (K := F_u)
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht).xCoord) *
        Valued.v (t : F_u) ^ 2 = 1 := by
  have hkey := congrArg (Valued.v (R := F_u)) (C.xCoord_formalPoint_mul_eq_one (K := F_u)
    (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht ht0)
  have hU : Valued.v ((C.formalUEval t : O_u) : F_u) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
      (C.isUnit_formalUEval
        (u.isAdic_maximalIdeal_adicCompletionIntegers.isTopologicallyNilpotent_of_mem ht))
  rw [Algebra.algebraMap_ofSubsemiring_apply] at hkey
  push_cast [map_mul, map_pow, map_one] at hkey
  rwa [hU, mul_one] at hkey

open scoped Classical in
/-- **A nonzero parameter in the maximal ideal has a pole in the `x`-coordinate of its point**:
`1 < v(x)`. -/
theorem one_lt_valuation_xCoord_formalPoint {t : O_u} (ht : t ∈ m_u) (ht0 : t ≠ 0) :
    1 < Valued.v ((C.formalPoint (K := F_u)
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht).xCoord) := by
  have hkey := C.valuation_xCoord_formalPoint_mul_sq u ht ht0
  have hsmall : Valued.v (t : F_u) ^ 2 < 1 :=
    pow_lt_one₀ zero_le ((Valuation.mem_maximalIdeal_iff _ Valued.v).mp ht) two_ne_zero
  by_contra hle
  push Not at hle
  exact (hkey ▸ mul_le_of_le_one_left' hle).not_gt hsmall

open scoped Classical in
/-- **A point with a pole in its `x`-coordinate is parametrised**, by the parameter `-x / y`.
This is the converse of `one_lt_valuation_xCoord_formalPoint`, and the substantial half of
Silverman AEC VII.2.2.

The pole of `x` is what puts both `-x / y` and `-1 / y` in the maximal ideal: `v x < v y` at such
a point, so `v (x / y) < 1`, and `1 < v y` gives `v (1 / y) < 1`. -/
theorem exists_formalPoint_eq_of_one_lt_valuation_xCoord
    {P : (C.baseChange F_u).toAffine.Point} (hP : 1 < Valued.v (Affine.Point.xCoord P)) :
    ∃ t : O_u, ∃ ht : t ∈ m_u, C.formalPoint (K := F_u)
      (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)) ht = P := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [Affine.Point.xCoord_some] at hP
  -- `u.adicCompletionIntegers F` is by definition the valuation subring of `Valued.v`, which is
  -- what lets `C` serve as an integral model of `C⁄K_v` for the valuation estimates, and lets
  -- `Valuation.mem_maximalIdeal_iff` read membership in `m_u` below.
  have : WeierstrassCurve.IsIntegral (Valued.v : Valuation F_u (WithZero
    (Multiplicative ℤ))).valuationSubring (C.baseChange F_u) := ⟨C, rfl⟩
  have hlt : Valued.v x < Valued.v y := Affine.valuation_x_lt_valuation_y Valued.v hns.left hP
  have hy1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v y := hP.trans hlt
  have hyv0 : (0 : WithZero (Multiplicative ℤ)) < Valued.v y := zero_lt_one.trans hy1
  have htv : Valued.v (-(x / y)) < 1 := by
    rw [Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ hyv0).mpr hlt
  have hsv : Valued.v (-y⁻¹) < 1 := by
    rw [Valuation.map_neg, map_inv₀]
    exact (inv_lt_one₀ hyv0).mpr hy1
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy1
  obtain ⟨t, htm, hct⟩ : ∃ t : O_u, t ∈ m_u ∧ algebraMap O_u F_u t = -(x / y) :=
    ⟨⟨-(x / y), (HeightOneSpectrum.mem_adicCompletionIntegers A F u).mpr htv.le⟩,
      (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr htv,
      Algebra.algebraMap_ofSubsemiring_apply _ _⟩
  obtain ⟨s, hsm, hcs⟩ : ∃ s : O_u, s ∈ m_u ∧ algebraMap O_u F_u s = -y⁻¹ :=
    ⟨⟨-y⁻¹, (HeightOneSpectrum.mem_adicCompletionIntegers A F u).mpr hsv.le⟩,
      (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr hsv,
      Algebra.algebraMap_ofSubsemiring_apply _ _⟩
  refine ⟨t, htm, C.formalPoint_eq_some (K := F_u) _ htm hsm hns ?_ ?_⟩
  · rw [hct]
    field_simp
  · rw [hcs]
    field_simp

open scoped Classical in
/-- **The range of the formal parametrisation of an adic completion**: the point at infinity
together with the points whose `x`-coordinate has a pole. Since the left-hand side is the range of
an additive homomorphism, this exhibits that set of points as a subgroup. When the integral
equation `C` is minimal, it is classically the kernel of reduction `E₁(K_v)`. -/
@[simp]
theorem range_formalPointHomAdicCompletion :
    Set.range (C.formalPointHomAdicCompletion u) =
      {P | P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P)} := by
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    rw [formalPointHomAdicCompletion_apply]
    rcases eq_or_ne Q.val 0 with h | h
    · exact Or.inl (C.formalPoint_of_param_eq_zero _ Q.property h)
    · exact Or.inr (C.one_lt_valuation_xCoord_formalPoint u Q.property h)
  · rintro (rfl | hP)
    · exact ⟨0, map_zero _⟩
    · obtain ⟨t, ht, hteq⟩ := C.exists_formalPoint_eq_of_one_lt_valuation_xCoord u hP
      exact ⟨⟨t, ht⟩, by rw [formalPointHomAdicCompletion_apply]; exact hteq⟩

open scoped Classical in
/-- **A point outside the range has integral coordinates.** The parametrised points are the point
at infinity and the points whose `x`-coordinate has a pole, so a point of the complement has
`v x ≤ 1`, and then the Weierstrass equation forces `v y ≤ 1` as well. This is the other half of the
dichotomy of
`Affine/ValuationIntegrality.lean`, read against the range. -/
theorem valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_notMem_range
    {P : (C.baseChange F_u).toAffine.Point}
    (hP : P ∉ (C.formalPointHomAdicCompletion u).range) :
    Valued.v (Affine.Point.xCoord P) ≤ 1 ∧ Valued.v (Affine.Point.yCoord P) ≤ 1 := by
  have hmem : P ∈ (C.formalPointHomAdicCompletion u).range ↔
      P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P) :=
    Set.ext_iff.mp (C.range_formalPointHomAdicCompletion u) P
  rw [hmem] at hP
  push Not at hP
  obtain ⟨hP0, hx⟩ := hP
  -- as above, `u.adicCompletionIntegers F` is the valuation subring of `Valued.v`
  have : WeierstrassCurve.IsIntegral (Valued.v : Valuation F_u (WithZero
    (Multiplicative ℤ))).valuationSubring (C.baseChange F_u) := ⟨C, rfl⟩
  exact Affine.valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two Valued.v
    (Affine.Point.nonsingular_coords hP0).left (hx.trans_lt (by simp))

end AdicCompletion

end WeierstrassCurve
