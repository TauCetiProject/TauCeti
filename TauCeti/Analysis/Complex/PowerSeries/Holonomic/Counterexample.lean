/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.RankBound
public import TauCeti.FieldTheory.RatFunc.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The rank bound over `ℚ(p)` does not hold for the span over `ℚ(X)`

Let `H(U, χ, ℤ)` be the ring of power series over `ℚ` that are holonomic on `U` and have integral
pullback along `χ = X + O(X²)` (`TauCeti.integralHolonomicSeries`). Corollary 2.0.5 of Calegari,
Dimitrov and Tang bounds the dimension over `ℚ(p)` of its span `V(U, χ, ℤ)` over `ℚ(X)` by
`B = e J / log |φ'(0)|`, where `J` is the mean of `log⁺ |p ∘ φ|` over the unit circle. The proof
applies to the smaller span `W(U, χ, p)` over `ℚ(p)`, and the bound holds for it
(`TauCeti.finrank_integralHolonomicSpan_adjoin_le`). This file shows that the bound fails for `V`.

Take `U = ℂ`, the polynomial `p = X + X⁴ / 32` (`TauCeti.HolonomicSpanCounterexample.quartic`), its
inverse `χ` for composition (`TauCeti.HolonomicSpanCounterexample.quarticInv`), so that
`p ∘ χ = χ + χ⁴ / 32 = X` is integral, and `φ z = 2 z`. On the unit circle `|p (2 z)| ≤ 5 / 2`, so
`J ≤ log (5 / 2)` and `B ≤ e log (5 / 2) / log 2 < 4`, as `e < 3` and `(5 / 2)³ < 2⁴`. But `V`
contains `ℚ(X)`, in which `1, X, X², X³` are linearly independent over `ℚ(p)`, because `p` has
degree `4` (`RatFunc.linearIndependent_algebraMap_X_pow`).

* `TauCeti.HolonomicSpanCounterexample.not_forall_card_le_of_mem_integralHolonomicSpan_ratFunc`:
  the bound `B` for families in `V` that are independent over `ℚ(p)` fails.
* `TauCeti.HolonomicSpanCounterexample.finrank_integralHolonomicSpan_adjoin_le_three`: the bound
  for `W` applies, and gives `dim W ≤ 3`.
* `TauCeti.HolonomicSpanCounterexample.coe_X_notMem_integralHolonomicSpan_adjoin`: hence
  `X ∉ W`, so `W ≠ V`. Consequently `χ` does not have integral coefficients
  (`TauCeti.HolonomicSpanCounterexample.not_integralSeries_quarticInv`): for integral `χ` the spans
  agree (`TauCeti.toSubring_integralHolonomicSpan_adjoin_eq`). Explicitly, the coefficient of
  `X⁴` in `χ` is `-1 / 32` (`TauCeti.HolonomicSpanCounterexample.coeff_four_quarticInv`).

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4 and Corollary 2.0.5, (2.0.7), pp. 635–636.
-/

public section

open Metric PowerSeries Set
open scoped IntermediateField LaurentSeries Polynomial RatFunc

namespace TauCeti.HolonomicSpanCounterexample

/-- The polynomial `X + X⁴ / 32` over `ℚ`. -/
noncomputable def quartic : ℚ[X] := Polynomial.X + Polynomial.C (32⁻¹ : ℚ) * Polynomial.X ^ 4

/-- The polynomial `TauCeti.HolonomicSpanCounterexample.quartic` is `X + X⁴ / 32`. -/
theorem quartic_def : quartic = Polynomial.X + Polynomial.C (32⁻¹ : ℚ) * Polynomial.X ^ 4 :=
  (rfl)

/-- `X + X⁴ / 32` has degree `4`. -/
@[simp]
theorem natDegree_quartic : quartic.natDegree = 4 := by
  unfold quartic
  compute_degree!

/-- `X + X⁴ / 32` has zero constant term. -/
theorem constantCoeff_quartic : constantCoeff (quartic : ℚ⟦X⟧) = 0 := by
  simp [quartic]

/-- `X + X⁴ / 32` has linear coefficient `1`. -/
theorem coeff_one_quartic : coeff 1 (quartic : ℚ⟦X⟧) = 1 := by
  simp [quartic]

/-- The inverse `χ` of `X + X⁴ / 32` for composition, the power series with `χ + χ⁴ / 32 = X`
(`TauCeti.HolonomicSpanCounterexample.subst_quarticInv`). It has zero constant term and linear
coefficient `1`. -/
noncomputable def quarticInv : ℚ⟦X⟧ :=
  (quartic : ℚ⟦X⟧).substInvOfIsUnit (by rw [coeff_one_quartic]; exact isUnit_one)

/-- The inverse of `X + X⁴ / 32` for composition has zero constant term. -/
@[simp]
theorem constantCoeff_quarticInv : constantCoeff quarticInv = 0 :=
  constantCoeff_substInvOfIsUnit _ _

/-- The inverse of `X + X⁴ / 32` for composition can be substituted into power series. -/
theorem hasSubst_quarticInv : HasSubst quarticInv :=
  HasSubst.substInvOfIsUnit _ _

/-- The inverse of `X + X⁴ / 32` for composition has linear coefficient `1`. -/
@[simp]
theorem coeff_one_quarticInv : coeff 1 quarticInv = 1 := by
  rw [quarticInv, coeff_one_substInvOfIsUnit]
  simp [quartic]

/-- `p ∘ χ = X`, for `p = X + X⁴ / 32` and its inverse `χ` for composition. -/
theorem subst_quarticInv : (quartic : ℚ⟦X⟧).subst quarticInv = X :=
  subst_substInvOfIsUnit_right _ constantCoeff_quartic _

/-- `χ ∘ p = X`, for `p = X + X⁴ / 32` and its inverse `χ` for composition. -/
theorem subst_quartic_quarticInv : quarticInv.subst (quartic : ℚ⟦X⟧) = X :=
  subst_substInvOfIsUnit_left _ constantCoeff_quartic _

/-- The inverse `χ` of `p = X + X⁴ / 32` for composition is the only power series `Q` with
`p ∘ Q = X`. -/
theorem eq_quarticInv_of_subst_eq_X {Q : ℚ⟦X⟧} (h : (quartic : ℚ⟦X⟧).subst Q = X) :
    Q = quarticInv := by
  -- `Q` can be substituted: its constant term `c` satisfies `c + c⁴ / 32 = 0`, and `c ≠ 0` would
  -- give `c³ = -32`, which has no rational solution, as `3` does not divide the `2`-adic
  -- valuation `5` of `-32`.
  have hQ : HasSubst Q := by
    refine HasSubst.of_constantCoeff_zero' ?_
    have hq : (quartic : ℚ⟦X⟧) = ((MvPolynomial.X () + MvPolynomial.C (32⁻¹ : ℚ) *
        MvPolynomial.X () ^ 4 : MvPolynomial Unit ℚ) : MvPowerSeries Unit ℚ) := by
      simp [quartic_def]
      rfl
    have h0 := congrArg constantCoeff h
    rw [hq, subst, MvPowerSeries.subst_coe] at h0
    simp only [map_add, MvPolynomial.aeval_X, map_mul, MvPolynomial.algHom_C, algebraMap_eq,
      map_pow, constantCoeff_C, constantCoeff_X] at h0
    by_contra hc
    have h3 : constantCoeff Q ^ 3 = -32 := by
      have : constantCoeff Q * (constantCoeff Q ^ 3 + 32) = 0 := by
        linear_combination 32 * h0
      linear_combination (mul_eq_zero.1 this).resolve_left hc
    have := congrArg (padicValRat 2) h3
    have h2 : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
    rw [padicValRat.pow, padicValRat.neg, show (32 : ℚ) = 2 ^ 5 by norm_num, padicValRat.pow,
      h2] at this
    omega
  exact eq_substInvOfIsUnit_of_subst_eq_X _ constantCoeff_quartic _ hQ h

/-- The pullback of `p = X + X⁴ / 32` along its inverse `χ` for composition is integral. -/
theorem integralSeries_subst_quarticInv :
    IntegralSeries ℤ ((quartic : ℚ⟦X⟧).subst quarticInv) := by
  rw [subst_quarticInv]
  exact integralSeries_int_iff.2 fun n ↦ ⟨if n = 1 then 1 else 0, by simp [coeff_X]⟩

/-- The inverse `χ` of `X + X⁴ / 32` for composition has coefficient `-1 / 32` in degree `4`. -/
theorem coeff_four_quarticInv : coeff 4 quarticInv = -32⁻¹ := by
  have h := subst_quarticInv
  rw [subst_coe hasSubst_quarticInv] at h
  obtain ⟨χ', hχ'⟩ : X ∣ quarticInv := X_dvd_iff.2 constantCoeff_quarticInv
  have h1 : constantCoeff χ' = 1 := by
    have := coeff_one_quarticInv
    rwa [hχ', coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at this
  -- The coefficient of `X⁴` in `χ + χ⁴ / 32 = X`.
  have h4 := congrArg (coeff 4) h
  simp only [quartic, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow] at h4
  rw [hχ', mul_pow, ← Algebra.smul_def, LinearMap.map_smul_of_tower, coeff_X_pow_mul'] at h4
  simp [coeff_X, h1] at h4
  rw [hχ', coeff_succ_X_mul]
  linear_combination h4

/-- The map `ℙ¹ → ℙ¹` defined by `X + X⁴ / 32` has degree `4`. -/
theorem mapDegree_quartic : (quartic : RatFunc ℚ).mapDegree = 4 := by
  rw [RatFunc.coePolynomial_eq_algebraMap, RatFunc.mapDegree_algebraMap, natDegree_quartic]

/-- The rational function `X + X⁴ / 32` is not constant. -/
theorem not_exists_quartic_eq_C : ¬∃ c, (quartic : RatFunc ℚ) = RatFunc.C c := by
  rw [← RatFunc.mapDegree_eq_zero_iff, mapDegree_quartic]
  norm_num

/-- The value of `X + X⁴ / 32` at a complex number `z` is `z + z⁴ / 32`. -/
theorem eval_quartic (z : ℂ) :
    (quartic : RatFunc ℚ).eval (algebraMap ℚ ℂ) z = z + 32⁻¹ * z ^ 4 := by
  rw [RatFunc.coePolynomial_eq_algebraMap, RatFunc.eval_algebraMap]
  simp [quartic]

/-- The mean `J` of `log⁺ |p (2 z)|` over the unit circle is at most `log (5 / 2)`. -/
theorem proximity_le_log :
    ValueDistribution.proximity (fun z ↦ (quartic : RatFunc ℚ).eval (algebraMap ℚ ℂ) (2 * z)) ⊤ 1
      ≤ Real.log (5 / 2) := by
  simp only [eval_quartic, ValueDistribution.proximity_top]
  refine Real.circleAverage_mono_on_of_le_circle
    (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun z hz ↦ ?_
  have hz : ‖z‖ = 1 := by simpa using hz
  rw [← Real.posLog_eq_log (by rw [abs_of_pos (by norm_num)]; norm_num)]
  refine Real.posLog_le_posLog (by linarith [norm_nonneg (2 * z + 32⁻¹ * (2 * z) ^ 4)]) ?_
  calc ‖2 * z + 32⁻¹ * (2 * z) ^ 4‖ ≤ ‖2 * z‖ + ‖32⁻¹ * (2 * z) ^ 4‖ := norm_add_le _ _
    _ = 5 / 2 := by simp [norm_pow, hz]; norm_num

/-- The bound `e J / log 2` of Corollary 2.0.5 for `p = X + X⁴ / 32` and `φ z = 2 z` is less than
`4`. -/
theorem exp_one_mul_proximity_div_log_lt_four :
    Real.exp 1 * ValueDistribution.proximity
        (fun z ↦ (quartic : RatFunc ℚ).eval (algebraMap ℚ ℂ) (2 * z)) ⊤ 1 / Real.log 2 < 4 := by
  have hJ := proximity_le_log
  -- `3 log (5 / 2) = log (125 / 8) < log 16 = 4 log 2`
  have h3 : 3 * Real.log (5 / 2) < 4 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) (by norm_num : ((5 : ℝ) / 2) ^ 3 < 2 ^ 4)
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [div_lt_iff₀ (Real.log_pos one_lt_two)]
  calc Real.exp 1 * _ ≤ Real.exp 1 * Real.log (5 / 2) := by gcongr
    _ < 3 * Real.log (5 / 2) := by gcongr; exact Real.exp_one_lt_three
    _ < 4 * Real.log 2 := h3

/-- The powers `1, X, X², X³` are linearly independent over `ℚ(p)`, for `p = X + X⁴ / 32`. -/
theorem linearIndependent_coe_X_pow :
    LinearIndependent ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯
      fun i : Fin 4 ↦ ((RatFunc.X : RatFunc ℚ) : ℚ⸨X⸩) ^ (i : ℕ) := by
  have h := RatFunc.linearIndependent_algebraMap_X_pow (L := ℚ⸨X⸩) (quartic : RatFunc ℚ)
  -- `rw [mapDegree_quartic] at h` has to rewrite the index type `Fin (mapDegree _)` of `h`.
  have hd := mapDegree_quartic
  revert h
  generalize (quartic : RatFunc ℚ).mapDegree = n at hd
  subst hd
  exact id

/-- **The rank bound fails for `V`.** For `U = ℂ`, `p = X + X⁴ / 32`, its inverse `χ` for
composition and `φ z = 2 z`, the span `V(ℂ, χ, ℤ)` of `H(ℂ, χ, ℤ)` over `ℚ(X)` contains more
elements linearly independent over `ℚ(p)` than `e J / log 2`, where `J` is the mean of
`log⁺ |p (2 z)|` over the unit circle. All the hypotheses of the rank bound for `W(ℂ, χ, p)` hold,
see `TauCeti.HolonomicSpanCounterexample.finrank_integralHolonomicSpan_adjoin_le_three`. -/
theorem not_forall_card_le_of_mem_integralHolonomicSpan_ratFunc :
    ¬∀ (ι : Type) [Fintype ι] (v : ι → ℚ⸨X⸩),
      (∀ i, v i ∈ integralHolonomicSpan (RatFunc ℚ) univ hasSubst_quarticInv) →
      LinearIndependent ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯ v →
      (Fintype.card ι : ℝ) ≤ Real.exp 1 * ValueDistribution.proximity
        (fun z ↦ (quartic : RatFunc ℚ).eval (algebraMap ℚ ℂ) (2 * z)) ⊤ 1 / Real.log 2 := by
  intro h
  have := h (Fin 4) (fun i ↦ ((RatFunc.X : RatFunc ℚ) : ℚ⸨X⸩) ^ (i : ℕ))
    (fun i ↦ Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _) linearIndependent_coe_X_pow
  rw [Fintype.card_fin, Nat.cast_ofNat] at this
  exact this.not_gt exp_one_mul_proximity_div_log_lt_four

/-- The rank bound for `W(ℂ, χ, p)`, for `p = X + X⁴ / 32`, its inverse `χ` for composition and
`φ z = 2 z`: the span of `H(ℂ, χ, ℤ)` over `ℚ(p)` has dimension at most `3`. -/
theorem finrank_integralHolonomicSpan_adjoin_le_three :
    Module.finrank ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯
      (integralHolonomicSpan ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯ univ hasSubst_quarticInv) ≤ 3 := by
  have h := finrank_integralHolonomicSpan_adjoin_le (U := univ) (hχ := hasSubst_quarticInv)
    (φ := fun z ↦ 2 * z) (R := 1) not_exists_quartic_eq_C (RatFunc.coe_coe quartic)
    (by simp [RatFunc.denom_algebraMap]) integralSeries_subst_quarticInv coeff_one_quarticInv
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ 2 * z).diffContOnCl (mapsTo_univ _ _)
    (by simp) (by simp)
  have hd : deriv (fun z : ℂ ↦ 2 * z) 0 = 2 := by simp
  rw [hd, Complex.norm_ofNat, one_mul] at h
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h.trans_lt exp_one_mul_proximity_div_log_lt_four)

/-- **`W ≠ V`.** For `p = X + X⁴ / 32` and its inverse `χ` for composition, the variable `X` does
not lie in the span `W(ℂ, χ, p)` of `H(ℂ, χ, ℤ)` over `ℚ(p)`, although it lies in the span
`V(ℂ, χ, ℤ)` over `ℚ(X)`. -/
theorem coe_X_notMem_integralHolonomicSpan_adjoin :
    ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ∉
      integralHolonomicSpan ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯ univ hasSubst_quarticInv := by
  intro hX
  set W := integralHolonomicSpan ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯ univ hasSubst_quarticInv
  rw [PowerSeries.coe_X, ← RatFunc.coe_X] at hX
  have : Module.Finite ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯ W :=
    finite_integralHolonomicSpan_adjoin (φ := fun z ↦ 2 * z) (R := 1) not_exists_quartic_eq_C
      (RatFunc.coe_coe quartic) (by simp [RatFunc.denom_algebraMap])
      integralSeries_subst_quarticInv coeff_one_quarticInv
      (by fun_prop : Differentiable ℂ fun z : ℂ ↦ 2 * z).differentiableOn (mapsTo_univ _ _)
      (by simp) (by simp)
  have hli : LinearIndependent ℚ⟮((quartic : RatFunc ℚ) : ℚ⸨X⸩)⟯
      fun i : Fin 4 ↦ (⟨_, W.pow_mem hX i⟩ : W) :=
    .of_comp W.val.toLinearMap linearIndependent_coe_X_pow
  have h4 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h4
  exact absurd (h4.trans finrank_integralHolonomicSpan_adjoin_le_three) (by norm_num)

/-- The inverse `χ` of `X + X⁴ / 32` for composition does not have integral coefficients. -/
theorem not_integralSeries_quarticInv : ¬IntegralSeries ℤ quarticInv := fun h ↦
  coe_X_notMem_integralHolonomicSpan_adjoin (coe_X_mem_integralHolonomicSpan h)

end TauCeti.HolonomicSpanCounterexample
