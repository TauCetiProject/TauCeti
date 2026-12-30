/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The Frobenius trace of a reduction, and the local polynomial

Over the fraction field of a discrete valuation ring with finite residue field, the reduction of a
minimal Weierstrass equation is a Weierstrass model over a finite field, so it has a Frobenius
trace `a = q + 1 − #W(k)`, counted with its singular point. This file evaluates that trace at bad
reduction: it is `1` at split multiplicative, `-1` at nonsplit multiplicative, and `0` at additive
reduction. At good reduction it is the classical trace `q + 1 − #E(k)` of the smooth reduction.

The trace is minus the coefficient of `T` in Mathlib's `WeierstrassCurve.localPolynomial`, which
is defined by cases on the reduction type. Read through the trace, the case split collapses: the
local polynomial is `1 − a T + q T²` at good reduction and `1 − a T` otherwise.

## Main results

* `WeierstrassCurve.reduction_Δ_eq_zero_iff`,
  `WeierstrassCurve.HasMultiplicativeReduction.reduction_c₄_ne_zero`,
  `WeierstrassCurve.HasMultiplicativeReduction.reduction_c₆_ne_zero` and
  `WeierstrassCurve.HasAdditiveReduction.reduction_c₄_eq_zero`: the reduction types read on the
  invariants of the reduced model.
* `WeierstrassCurve.HasMultiplicativeReduction.c₄_ne_zero` and
  `WeierstrassCurve.HasMultiplicativeReduction.c₆_ne_zero`: hence `c₄` and `c₆` of a curve with
  multiplicative reduction are nonzero, and so `j ∉ {0, 1728}` for an elliptic curve
  (`WeierstrassCurve.HasMultiplicativeReduction.j_ne_zero`,
  `WeierstrassCurve.HasMultiplicativeReduction.j_ne_1728`).
* `WeierstrassCurve.HasMultiplicativeReduction.splits_nodePolynomial_reduction_iff`: a
  multiplicative reduction is split exactly when the reduced model's node polynomial splits.
* `WeierstrassCurve.false_of_isRoot_nodeQuadratic`: at nonsplit multiplicative reduction the monic
  node quadratic has no root in `K`.
* `WeierstrassCurve.HasSplitMultiplicativeReduction.frobeniusTrace_reduction_eq_one`,
  `WeierstrassCurve.HasMultiplicativeReduction.frobeniusTrace_reduction_eq_neg_one` and
  `WeierstrassCurve.HasAdditiveReduction.frobeniusTrace_reduction_eq_zero`: the trace of the
  reduction is `1`, `-1` and `0` at split multiplicative, nonsplit multiplicative and additive
  reduction.
* `WeierstrassCurve.localPolynomial_eq_of_hasGoodReduction` and
  `WeierstrassCurve.localPolynomial_eq_of_not_hasGoodReduction`: the local polynomial is
  `1 − a T + q T²` at good reduction and `1 − a T` at bad reduction, with `a` the trace of the
  reduction.
* `WeierstrassCurve.exists_map_localPolynomial_eq_mul`: the local polynomial factors over `ℂ`
  as `(1 - α T)(1 - β T)` with both inverse roots of modulus at most `√q`.
* `WeierstrassCurve.localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction`:
  at bad reduction that is potentially good, the local polynomial is `1`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009],
  V.1.1, VII.5 and Appendix C.16.
-/

public section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum Polynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {W : WeierstrassCurve K}

/-- An element of `R` dies in the residue field exactly when its image in `K` has valuation
below `1`. -/
private theorem residue_eq_zero_iff_valuation_lt_one (r : R) :
    IsLocalRing.residue R r = 0 ↔ valuation K (maximalIdeal R) (algebraMap R K r) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,
    TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem]

/-- **The reduction of a minimal equation is singular exactly when it is bad.** -/
theorem reduction_Δ_eq_zero_iff [IsMinimal R W] :
    (W.reduction R).Δ = 0 ↔ ¬ W.HasGoodReduction R := by
  rw [hasGoodReduction_iff_isElliptic_reduction, isElliptic_iff, isUnit_iff_ne_zero, not_not]

/-- **A multiplicative reduction has `c₄ ≠ 0`**: its singular point is a node. -/
theorem HasMultiplicativeReduction.reduction_c₄_ne_zero (h : W.HasMultiplicativeReduction R) :
    (W.reduction R).c₄ ≠ 0 := by
  rw [reduction, map_c₄, Ne, residue_eq_zero_iff_valuation_lt_one R (K := K),
    integralModel_c₄_eq R W, h.multiplicativeReduction]
  exact lt_irrefl 1

/-- **A multiplicative reduction has `c₆ ≠ 0`.** By `1728 Δ = c₄³ - c₆²` on the reduced model, the
vanishing of `Δ` and the nonvanishing of `c₄` there force that of `c₆`. -/
theorem HasMultiplicativeReduction.reduction_c₆_ne_zero (h : W.HasMultiplicativeReduction R) :
    (W.reduction R).c₆ ≠ 0 := by
  have hΔ : (W.reduction R).Δ = 0 := (reduction_Δ_eq_zero_iff R).mpr h.not_hasGoodReduction
  intro hc₆
  have hrel := (W.reduction R).c_relation
  rw [hΔ, hc₆] at hrel
  exact h.reduction_c₄_ne_zero R (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
    (by linear_combination -hrel))

/-- **A multiplicative reduction has `c₄ ≠ 0`** on the curve itself, since `c₄` reduces to the
nonzero `c₄` of the reduced model. -/
theorem HasMultiplicativeReduction.c₄_ne_zero (h : W.HasMultiplicativeReduction R) : W.c₄ ≠ 0 := by
  rw [← integralModel_c₄_eq R W, map_ne_zero_iff _ (IsFractionRing.injective R K)]
  intro h0
  exact h.reduction_c₄_ne_zero R (by rw [reduction, map_c₄, h0, map_zero])

/-- **A multiplicative reduction has `c₆ ≠ 0`** on the curve itself, since `c₆` reduces to the
nonzero `c₆` of the reduced model. -/
theorem HasMultiplicativeReduction.c₆_ne_zero (h : W.HasMultiplicativeReduction R) : W.c₆ ≠ 0 := by
  rw [← integralModel_c₆_eq R W, map_ne_zero_iff _ (IsFractionRing.injective R K)]
  intro h0
  exact h.reduction_c₆_ne_zero R (by rw [reduction, map_c₆, h0, map_zero])

/-- **A multiplicative reduction has `j ≠ 0`**, since `c₄ ≠ 0`. -/
theorem HasMultiplicativeReduction.j_ne_zero [W.IsElliptic] (h : W.HasMultiplicativeReduction R) :
    W.j ≠ 0 := by
  rw [Ne, j_eq_zero_iff]
  exact h.c₄_ne_zero R

/-- **A multiplicative reduction has `j ≠ 1728`**, since `c₆ ≠ 0`. -/
theorem HasMultiplicativeReduction.j_ne_1728 [W.IsElliptic]
    (h : W.HasMultiplicativeReduction R) : W.j ≠ 1728 := by
  rw [Ne, j_eq_1728_iff]
  exact h.c₆_ne_zero R

/-- **An additive reduction has `c₄ = 0`**: its singular point is a cusp. -/
theorem HasAdditiveReduction.reduction_c₄_eq_zero (h : W.HasAdditiveReduction R) :
    (W.reduction R).c₄ = 0 := by
  rw [reduction, map_c₄, residue_eq_zero_iff_valuation_lt_one R (K := K), integralModel_c₄_eq R W]
  exact h.additiveReduction

/-- **A multiplicative reduction is split exactly when the node polynomial of the reduced model
splits**, which is `HasSplitMultiplicativeReduction` read on the reduced model. -/
theorem HasMultiplicativeReduction.splits_nodePolynomial_reduction_iff
    (h : W.HasMultiplicativeReduction R) :
    (W.reduction R).nodePolynomial.Splits ↔ W.HasSplitMultiplicativeReduction R := by
  rw [hasSplitMultiplicativeReduction_iff, reduction, map_nodePolynomial, nodePolynomial_def,
    IsLocalRing.ResidueField.algebraMap_eq]
  exact ⟨fun hs ↦ ⟨h, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩

/-- The node quadratic `T² + a₁ T + n` of a curve with multiplicative but nonsplit reduction has no
root `x` in `K`: such a root is integral over `R`, hence in `R`, and would split the reduced node
polynomial. Here `n₀ : R` is the integral model of the constant term `n`. -/
theorem false_of_isRoot_nodeQuadratic [W.HasMultiplicativeReduction R]
    (h : ¬ W.HasSplitMultiplicativeReduction R) {n₀ : R}
    (hn₀ : (W.integralModel R).c₄ * n₀ = (W.integralModel R).nodePolynomial.coeff 0)
    (hn₀K : algebraMap R K n₀ = W.nodePolynomial.coeff 0 / W.c₄) {x : K}
    (hx' : x ^ 2 + W.a₁ * x + W.nodePolynomial.coeff 0 / W.c₄ = 0) : False := by
  set I := W.integralModel R
  have hxint : _root_.IsIntegral R x := by
    refine ⟨X ^ 2 + C I.a₁ * X + C n₀, by monicity!, ?_⟩
    simp [eval₂_add, ← hx', hn₀K, I, integralModel_a₁_eq]
  obtain ⟨x₀, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxint
  have hx₀ : x₀ ^ 2 + I.a₁ * x₀ + n₀ = 0 := IsFractionRing.injective R K (by
    rw [map_zero, ← hx']; simp [I, integralModel_a₁_eq, hn₀K])
  -- A root of the reduced monic quadratic splits it, hence the reduced node polynomial.
  refine h ((HasMultiplicativeReduction.splits_nodePolynomial_reduction_iff R
    inferInstance).mp ?_)
  rw [reduction, map_nodePolynomial, nodePolynomial_eq_C_mul I hn₀, Polynomial.map_mul,
    Polynomial.map_C]
  refine Splits.C_mul ?_ _
  have hs := (splits_quadratic_iff_exists_root (one_ne_zero (α := IsLocalRing.ResidueField R))).2
    ⟨IsLocalRing.residue R x₀, by simpa using congrArg (IsLocalRing.residue R) hx₀⟩
  simpa using hs

variable [Finite (IsLocalRing.ResidueField R)]

/-- **The Frobenius trace of a split multiplicative reduction is `1`.** -/
theorem HasSplitMultiplicativeReduction.frobeniusTrace_reduction_eq_one
    (h : W.HasSplitMultiplicativeReduction R) : (W.reduction R).frobeniusTrace = 1 :=
  frobeniusTrace_eq_one_of_splits _
    ((reduction_Δ_eq_zero_iff R).2 (h.not_hasGoodReduction R))
    (h.reduction_c₄_ne_zero R)
    ((h.splits_nodePolynomial_reduction_iff R).2 h)

/-- **The Frobenius trace of a nonsplit multiplicative reduction is `-1`.** -/
theorem HasMultiplicativeReduction.frobeniusTrace_reduction_eq_neg_one
    (h : W.HasMultiplicativeReduction R) (hs : ¬ W.HasSplitMultiplicativeReduction R) :
    (W.reduction R).frobeniusTrace = -1 :=
  frobeniusTrace_eq_neg_one_of_not_splits _
    ((reduction_Δ_eq_zero_iff R).2 (h.not_hasGoodReduction R))
    (mt (h.splits_nodePolynomial_reduction_iff R).1 hs)

/-- **The Frobenius trace of an additive reduction is `0`.** -/
theorem HasAdditiveReduction.frobeniusTrace_reduction_eq_zero (h : W.HasAdditiveReduction R) :
    (W.reduction R).frobeniusTrace = 0 :=
  frobeniusTrace_eq_zero_of_c₄_eq_zero _
    ((reduction_Δ_eq_zero_iff R).2 (h.not_hasGoodReduction R))
    (h.reduction_c₄_eq_zero R)

/-- **At good reduction the local polynomial is `1 − a T + q T²`**, with `a` the Frobenius trace
of the reduction and `q` the size of the residue field. -/
theorem localPolynomial_eq_of_hasGoodReduction (W : WeierstrassCurve K)
    (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R = 1 - C ((W.minimal R).reduction R).frobeniusTrace * X +
      C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  have : ((W.minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 h
  rw [localPolynomial, ite_eq_left h, frobeniusTrace_eq_card_point]

/-- **At bad reduction the local polynomial is `1 − a T`**, with `a` the Frobenius trace of the
reduction. This one formula covers the split multiplicative, nonsplit multiplicative and additive
cases of the definition. -/
theorem localPolynomial_eq_of_not_hasGoodReduction (W : WeierstrassCurve K)
    (h : ¬ (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R = 1 - C ((W.minimal R).reduction R).frobeniusTrace * X := by
  rw [localPolynomial, ite_eq_right h]
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
    (W := W.minimal R) with hg | hm | ha
  · exact absurd hg h
  · by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
    · rw [ite_eq_left hs, hs.frobeniusTrace_reduction_eq_one R, C_1, one_mul]
    · rw [ite_eq_right hs, ite_eq_left hm, hm.frobeniusTrace_reduction_eq_neg_one R hs, C_neg,
        C_1, neg_one_mul, sub_neg_eq_add]
  · rw [ite_eq_right fun hs ↦ ha.not_hasMultiplicativeReduction R hs.toHasMultiplicativeReduction,
      ite_eq_right (ha.not_hasMultiplicativeReduction R), ha.frobeniusTrace_reduction_eq_zero R,
      C_0, zero_mul, sub_zero]

omit [Finite (IsLocalRing.ResidueField R)] in
/-- **The local factor at potentially good bad reduction is trivial**: if a curve has potential
good reduction (so is elliptic) while its minimal equation has bad reduction, then its local
polynomial (`WeierstrassCurve.localPolynomial`) is `1`, multiplicative reduction never being
potentially good. Unlike `localPolynomial_eq_of_not_hasGoodReduction`, this needs no finite
residue field. -/
theorem localPolynomial_eq_one_of_hasPotentialGoodReduction_of_not_hasGoodReduction
    (h : W.HasPotentialGoodReduction R) (hb : ¬ (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R = 1 := by
  have := h.isElliptic
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  -- multiplicative reduction is never potentially good
  have hm : ¬ (W.minimal R).HasMultiplicativeReduction R := fun hm ↦
    hm.not_hasPotentialGoodReduction R (hC ▸ (hasPotentialGoodReduction_smul R C W).2 h)
  rw [localPolynomial, ite_eq_right hb,
    ite_eq_right fun hs ↦ hm hs.toHasMultiplicativeReduction, ite_eq_right hm]

/-- **The inverse roots of the local polynomial have modulus at most `√q`.** Over a discrete
valuation ring whose residue field is finite of order `q`, the local polynomial of a Weierstrass
curve factors over `ℂ` as `(1 - α T)(1 - β T)` with `|α|, |β| ≤ √q`. At good reduction this is
the Hasse bound; at bad reduction the polynomial is `1 - T`, `1 + T` or `1`. -/
theorem exists_map_localPolynomial_eq_mul (W : WeierstrassCurve K) :
    ∃ α β : ℂ, ‖α‖ ≤ √(Nat.card (IsLocalRing.ResidueField R)) ∧
      ‖β‖ ≤ √(Nat.card (IsLocalRing.ResidueField R)) ∧
      (W.localPolynomial R).map (Int.castRingHom ℂ) = (1 - C α * X) * (1 - C β * X) := by
  set q := Nat.card (IsLocalRing.ResidueField R)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.card_pos
  have h1 : (1 : ℝ) ≤ √q := Real.one_le_sqrt.mpr hq
  by_cases hg : (W.minimal R).HasGoodReduction R
  · rw [localPolynomial_eq_of_hasGoodReduction R W hg]
    set a := ((W.minimal R).reduction R).frobeniusTrace
    have ha : (a : ℝ) ^ 2 ≤ 4 * q := by
      exact_mod_cast ((W.minimal R).reduction R).frobeniusTrace_sq_le_four_mul_card
    -- the roots `a / 2 ± i √(q - a² / 4)` of `T² - a T + q`, of modulus `√q`
    set t := √(q - a ^ 2 / 4)
    have ht : t ^ 2 = q - a ^ 2 / 4 := Real.sq_sqrt (by linarith)
    have hnorm (y : ℝ) (hy : y ^ 2 = t ^ 2) : ‖(⟨a / 2, y⟩ : ℂ)‖ ≤ √q := by
      rw [Complex.norm_def, Complex.normSq_mk]
      exact Real.sqrt_le_sqrt (by nlinarith)
    refine ⟨⟨a / 2, t⟩, ⟨a / 2, -t⟩, hnorm t rfl, hnorm (-t) (neg_sq t), ?_⟩
    have hsum : (⟨a / 2, t⟩ : ℂ) + ⟨a / 2, -t⟩ = a := by
      apply Complex.ext <;> simp
    have hprod : (⟨a / 2, t⟩ : ℂ) * ⟨a / 2, -t⟩ = q := by
      apply Complex.ext <;> simp <;> nlinarith
    calc _ = 1 - C (a : ℂ) * X + C (q : ℂ) * X ^ 2 := by simp [q]
      _ = _ := by
        rw [← hsum, ← hprod, C_add, C_mul]
        ring
  · rw [localPolynomial]
    simp only [ite_eq_right hg]
    split_ifs
    · exact ⟨1, 0, by simp [h1], by simp, by simp⟩
    · exact ⟨-1, 0, by simp [h1], by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp, by simp⟩

end WeierstrassCurve
