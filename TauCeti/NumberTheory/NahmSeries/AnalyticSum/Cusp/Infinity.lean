/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Order.LeadingCoefficient
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import TauCeti.NumberTheory.NahmSeries.AnalyticSum.ResidueMajorant

/-!
# The order of a Nahm sum at infinity

Let `D = (A, B, C)` be a real analytic Nahm datum with quadratic exponent `Q`. The terms of its Nahm
sum `f_{A,B,C}(τ) = ∑_{n ∈ ℕ^ι} e(Q(n) τ) / ∏ i, (q; q)_{n i}` have the exponents `Q(n)` and leading
coefficients `1`. As `A` is positive definite, `Q` has a least value `v` on `ℕ^ι`, taken at finitely
many points. This file shows that `f_{A,B,C}(τ) = e(v τ) (c + o(1))` as `Im τ → ∞`, where `c` is the
number of these points. So the Nahm sum has order `v` and leading coefficient `c` at `i∞`. In
general `v` is smaller than `C = Q(0)`: for `A = 2`, `B = -3`, `C = 5` in rank one the expansion
starts with `2 q³`.

For rational data, a denominator `d` of `Q` gives a period and a convergent Laurent
expansion in `exp(2πiτ/d)`. The order in this parameter is `d v`. The expansion uses
`TauCeti.UpperHalfPlane.laurentQExpansion` so that it can also be read in the cusp
coordinate of a modular Nahm sum.

## Main definitions

* `TauCeti.NahmDatum.minExponent`: the least value of `Q` on `ℕ^ι`.

## Main results

* `TauCeti.NahmDatum.isLeast_minExponent`: the least value is attained.
* `TauCeti.NahmDatum.minExponent_eq_C_iff`: it is `C` exactly when `Q(n) ≥ C` for all `n`.
* `TauCeti.tendsto_cexp_mul_analyticNahmSum_atImInfty`: the leading term at `i∞`.
* `TauCeti.orderAtInfty_analyticNahmSum`, `TauCeti.leadingCoeffAtInfty_analyticNahmSum`: the order
  and the leading coefficient at `i∞`.
* `TauCeti.order_laurentQExpansion_analyticNahmSum`: for any positive period `h`, the Laurent
  order in the parameter of width `h` is `h v`.
* `TauCeti.hasSum_laurentQExpansion_analyticNahmSum`: the Laurent–Puiseux expansion of a rational
  Nahm sum converges throughout the upper half-plane.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  §§3 and 7; arXiv:1812.07690.
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units,
  and Nahm's conjecture*, arXiv:1712.04887v3, §7.
-/

public section

open Complex Filter Matrix UpperHalfPlane
open scoped Real Topology

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The least exponent -/

namespace NahmDatum

/-- The least value `min_{n ∈ ℕ^ι} Q(n)` of the quadratic exponent of a Nahm datum. The infimum is
attained (`TauCeti.NahmDatum.isLeast_minExponent`), and it is the order at `i∞` of the Nahm sum
(`TauCeti.orderAtInfty_analyticNahmSum`). -/
noncomputable def minExponent (D : NahmDatum ℝ ι) : ℝ :=
  ⨅ n : ι → ℕ, quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)

theorem minExponent_def (D : NahmDatum ℝ ι) :
    D.minExponent = ⨅ n : ι → ℕ, quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) :=
  (rfl)

/-- The least exponent is attained: `Q(n)` tends to infinity on `ℕ^ι`, so it has a minimum. -/
theorem isLeast_minExponent (D : NahmDatum ℝ ι) :
    IsLeast (Set.range fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ))
      D.minExponent := by
  obtain ⟨n, hn⟩ := (tendsto_quadraticExponent_cofinite_atTop D.posDef D.B D.C).exists_forall_le
  have h : IsLeast (Set.range fun n : ι → ℕ ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ))
      _ := ⟨⟨n, rfl⟩, Set.forall_mem_range.2 hn⟩
  rwa [minExponent_def, iInf, h.csInf_eq]

/-- The least exponent is a lower bound for `Q` on `ℕ^ι`. -/
theorem minExponent_le (D : NahmDatum ℝ ι) (n : ι → ℕ) :
    D.minExponent ≤ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) :=
  D.isLeast_minExponent.2 ⟨n, rfl⟩

/-- Some `n ∈ ℕ^ι` has the least exponent. -/
theorem exists_quadraticExponent_eq_minExponent (D : NahmDatum ℝ ι) :
    ∃ n : ι → ℕ, (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = D.minExponent :=
  D.isLeast_minExponent.1

/-- The least exponent is the greatest lower bound of `Q` on `ℕ^ι`. -/
theorem le_minExponent_iff (D : NahmDatum ℝ ι) {c : ℝ} :
    c ≤ D.minExponent ↔ ∀ n : ι → ℕ, c ≤ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) := by
  rw [le_isGLB_iff D.isLeast_minExponent.isGLB, mem_lowerBounds, Set.forall_mem_range]

/-- The least exponent is at most the constant `C = Q(0)`. -/
theorem minExponent_le_C (D : NahmDatum ℝ ι) : D.minExponent ≤ D.C := by
  simpa [← Pi.zero_def] using D.minExponent_le 0

/-- The least exponent is `C` exactly when `Q(n) ≥ C` for every `n ∈ ℕ^ι`. -/
theorem minExponent_eq_C_iff (D : NahmDatum ℝ ι) :
    D.minExponent = D.C ↔ ∀ n : ι → ℕ, D.C ≤ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ) := by
  rw [← le_minExponent_iff, D.minExponent_le_C.ge_iff_eq]

/-- The quadratic exponent takes each value at only finitely many `n ∈ ℕ^ι`. -/
theorem finite_setOf_quadraticExponent_eq (D : NahmDatum ℝ ι) (c : ℝ) :
    {n : ι → ℕ | (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = c}.Finite := by
  have h := (tendsto_quadraticExponent_cofinite_atTop D.posDef D.B D.C).eventually_gt_atTop c
  exact (eventually_cofinite.mp h).subset fun n hn ↦ hn.le.not_gt

/-- In rank zero the least exponent is `C`. -/
@[simp]
theorem minExponent_of_isEmpty [IsEmpty ι] (D : NahmDatum ℝ ι) : D.minExponent = D.C := by
  simp [minExponent_def]

/-- Permuting the coordinates does not change the least exponent. -/
@[simp]
theorem minExponent_reindex (e : ι ≃ κ) (D : NahmDatum ℝ ι) :
    (D.reindex e).minExponent = D.minExponent := by
  rw [minExponent_def, minExponent_def]
  refine ((e.arrowCongr (.refl ℕ)).iInf_congr fun n ↦ ?_).symm
  simpa [Function.comp_def] using D.quadraticExponent_reindex e fun i ↦ (n i : ℝ)

/-- The least exponent of a block diagonal datum is the sum of the least exponents of the blocks. -/
@[simp]
theorem minExponent_blockSum (D : NahmDatum ℝ ι) (D' : NahmDatum ℝ κ) :
    (D.blockSum D').minExponent = D.minExponent + D'.minExponent := by
  have h (n : ι → ℕ) (n' : κ → ℕ) := D.quadraticExponent_blockSum D' (fun i ↦ (n i : ℝ))
    fun i ↦ (n' i : ℝ)
  have hx (n : ι ⊕ κ → ℕ) : (fun i ↦ (n i : ℝ)) =
      Sum.elim (fun i ↦ (n (.inl i) : ℝ)) fun i ↦ (n (.inr i) : ℝ) := by
    ext (i | i) <;> rfl
  refine le_antisymm ?_ ((D.blockSum D').le_minExponent_iff.2 fun n ↦ ?_)
  · obtain ⟨n, hn⟩ := D.exists_quadraticExponent_eq_minExponent
    obtain ⟨n', hn'⟩ := D'.exists_quadraticExponent_eq_minExponent
    have := (D.blockSum D').minExponent_le (Sum.elim n n')
    rw [hx] at this
    simpa only [Sum.elim_inl, Sum.elim_inr, h, hn, hn'] using this
  · rw [hx, h]
    exact add_le_add (D.minExponent_le _) (D'.minExponent_le _)

end NahmDatum

/-! ### The leading term at infinity -/

/-- If `Q(n) ≥ 0`, then the term of index `n` of the Nahm sum tends at `i∞` to `1` if `Q(n) = 0`,
and to `0` otherwise. -/
private theorem tendsto_nahmSummand_atImInfty (D : NahmDatum ℝ ι) {n : ι → ℕ}
    (hn : 0 ≤ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) :
    Tendsto (fun τ : ℍ ↦ nahmSummand D n τ) atImInfty
      (𝓝 (if (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = 0 then 1 else 0)) := by
  set Q := quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  -- the denominators tend to `1`, since `q` tends to `0`
  have hq : Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * τ)) atImInfty (𝓝 0) := by
    simpa [Function.Periodic.qParam] using qParam_tendsto_atImInfty one_pos
  have hden : Tendsto (fun τ : ℍ ↦ ∏ i, qPochhammer (cexp (2 * π * I * τ))
      (cexp (2 * π * I * τ)) (n i)) atImInfty (𝓝 1) := by
    have hc : Continuous fun q : ℂ ↦ ∏ i, qPochhammer q q (n i) := by
      simp only [qPochhammer_def]
      fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hq
  have hnum : Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (Q : ℂ) * τ)) atImInfty
      (𝓝 (if Q = 0 then 1 else 0)) := by
    split_ifs with h
    · simp [h]
    · have hlt : ((-Q : ℝ) : EReal) < orderAtInfty fun _ : ℍ ↦ (1 : ℂ) := by
        rw [UpperHalfPlane.orderAtInfty_const one_ne_zero]
        exact_mod_cast neg_neg_of_pos (hn.lt_of_ne' h)
      refine (UpperHalfPlane.tendsto_cexp_mul_zero_of_lt_orderAtInfty hlt).congr fun τ ↦ ?_
      rw [mul_one, ofReal_neg, mul_neg, neg_mul, neg_neg]
  simp only [nahmSummand_def]
  simpa only [div_one, Pi.div_def] using hnum.div hden one_ne_zero

/-- **The leading term of a Nahm sum at `i∞`.** Let `v = min Q(n)`. As `Im τ → ∞`, uniformly in
`Re τ`, the product `exp (-2 π i v τ) f_{A,B,C}(τ)` tends to the number of `n ∈ ℕ^ι` with
`Q(n) = v`. -/
theorem tendsto_cexp_mul_analyticNahmSum_atImInfty (D : NahmDatum ℝ ι) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * D.minExponent * τ)) * analyticNahmSum D τ) atImInfty
      (𝓝 {n : ι → ℕ |
        (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = D.minExponent}.ncard) := by
  classical
  set v := D.minExponent
  set Q : (ι → ℕ) → ℝ := fun n ↦ quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)
  have hQ (n : ι → ℕ) : v ≤ Q n := D.minExponent_le n
  have hfin : {n | Q n = v}.Finite := D.finite_setOf_quadraticExponent_eq v
  -- subtracting `v` from the constant makes the exponents nonnegative
  let D' : NahmDatum ℝ ι := ⟨D.A, D.B, D.C - v, D.posDef⟩
  have hQ' (n : ι → ℕ) : (quadraticExponent D'.A D'.B D'.C fun i ↦ (n i : ℝ)) = Q n - v := by
    simp only [D', Q, quadraticExponent_def]
    ring
  have hD' (τ : ℂ) : cexp (-(2 * π * I * v * τ)) * analyticNahmSum D τ = analyticNahmSum D' τ := by
    rw [analyticNahmSum_mk_eq_cexp_mul D.A D.B D.C,
      analyticNahmSum_mk_eq_cexp_mul D.A D.B (D.C - v), ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hsum : ∑' n, (if Q n = v then (1 : ℂ) else 0) = {n | Q n = v}.ncard := by
    rw [tsum_eq_sum (s := hfin.toFinset) fun n hn ↦ by simpa using hn,
      Set.ncard_eq_toFinset_card _ hfin, Finset.sum_congr rfl fun n hn ↦
        ite_eq_left (by simpa using hn)]
    simp
  rw [← hsum]
  simp only [hD']
  simp only [analyticNahmSum_def]
  refine tendsto_tsum_of_dominated_convergence
    (summable_residueMajorantSummand D' 1 Real.two_pi_pos) (fun n ↦ ?_) ?_
  · simpa only [hQ', sub_eq_zero] using
      tendsto_nahmSummand_atImInfty D' ((hQ' n).symm ▸ sub_nonneg.2 (hQ n))
  · filter_upwards [(atImInfty_mem {τ : ℍ | 1 ≤ τ.im}).2 ⟨1, fun _ hτ ↦ hτ⟩] with τ hτ n
    exact norm_nahmSummand_le_residueMajorantSummand D' ((hQ' n).symm ▸ sub_nonneg.2 (hQ n))
      Real.two_pi_pos (le_mul_of_one_le_right Real.two_pi_pos.le hτ)

private theorem ncard_setOf_quadraticExponent_eq_minExponent_ne_zero (D : NahmDatum ℝ ι) :
    {n : ι → ℕ |
      (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = D.minExponent}.ncard ≠ 0 :=
  ((Set.ncard_pos (D.finite_setOf_quadraticExponent_eq _)).2
    D.exists_quadraticExponent_eq_minExponent).ne'

/-- **The order of a Nahm sum at `i∞`** is the least value `min_{n ∈ ℕ^ι} Q(n)` of its exponents.
Leading terms do not cancel, as their coefficients are positive. No modularity is assumed. -/
theorem orderAtInfty_analyticNahmSum (D : NahmDatum ℝ ι) :
    orderAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = D.minExponent :=
  UpperHalfPlane.orderAtInfty_eq_of_tendsto_cexp_mul
    (Nat.cast_ne_zero.2 (ncard_setOf_quadraticExponent_eq_minExponent_ne_zero D))
    (tendsto_cexp_mul_analyticNahmSum_atImInfty D)

/-- The leading coefficient of a Nahm sum at `i∞` is the number of `n ∈ ℕ^ι` at which `Q` is
least. -/
theorem leadingCoeffAtInfty_analyticNahmSum (D : NahmDatum ℝ ι) :
    UpperHalfPlane.leadingCoeffAtInfty (fun τ : ℍ ↦ analyticNahmSum D τ) = {n : ι → ℕ |
      (quadraticExponent D.A D.B D.C fun i ↦ (n i : ℝ)) = D.minExponent}.ncard :=
  UpperHalfPlane.leadingCoeffAtInfty_eq_of_tendsto_cexp_mul
    (Nat.cast_ne_zero.2 (ncard_setOf_quadraticExponent_eq_minExponent_ne_zero D))
    (tendsto_cexp_mul_analyticNahmSum_atImInfty D)

/-! ### The cusp of a periodic Nahm sum -/

variable (D : NahmDatum ℝ ι)

/-- Whenever a real Nahm sum has a positive period, it is meromorphic in that
cusp coordinate at zero. -/
theorem meromorphicAt_cuspFunction_analyticNahmSum {h : ℝ} (hh : 0 < h)
    (hper : Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum D τ) ∘ ofComplex) h) :
    MeromorphicAt (cuspFunction h fun τ : ℍ ↦ analyticNahmSum D τ) 0 := by
  have hθ := UpperHalfPlane.isTheta_exp_of_tendsto_cexp_mul
    (Nat.cast_ne_zero.mpr (ncard_setOf_quadraticExponent_eq_minExponent_ne_zero D))
    (tendsto_cexp_mul_analyticNahmSum_atImInfty D)
  refine UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp hh hper
    (.of_forall (mdifferentiable_analyticNahmSum D)) (C := -(2 * π * D.minExponent)) ?_
  exact hθ.isBigO.congr_right (fun τ ↦ by rw [neg_mul, mul_right_comm])

/-- The Laurent order scales with the period. In particular `h * min Q` is an
integer whenever the sum has period `h > 0`. -/
theorem order_laurentQExpansion_analyticNahmSum {h : ℝ} (hh : 0 < h)
    (hper : Function.Periodic ((fun τ : ℍ ↦ analyticNahmSum D τ) ∘ ofComplex) h) :
    ((UpperHalfPlane.laurentQExpansion h fun τ : ℍ ↦ analyticNahmSum D τ).order : ℝ) =
      h * D.minExponent := by
  have hmer := meromorphicAt_cuspFunction_analyticNahmSum D hh hper
  have hne : (UpperHalfPlane.laurentQExpansion h fun τ : ℍ ↦ analyticNahmSum D τ) ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_ne_zero,
      ← UpperHalfPlane.leadingCoeffAtInfty_eq_leadingCoeff_laurentQExpansion hh hper hmer,
      leadingCoeffAtInfty_analyticNahmSum]
    exact Nat.cast_ne_zero.mpr (ncard_setOf_quadraticExponent_eq_minExponent_ne_zero D)
  have hord := (UpperHalfPlane.orderAtInfty_eq_coe_div_iff hh hper hmer).mpr
    ((UpperHalfPlane.orderTop_laurentQExpansion hmer).symm.trans
      (HahnSeries.order_eq_orderTop_of_ne_zero hne).symm)
  rw [orderAtInfty_analyticNahmSum, EReal.coe_eq_coe_iff, eq_div_iff hh.ne'] at hord
  exact hord.symm.trans (mul_comm _ _)

/-! ### The finite cover for rational data -/

variable (R : NahmDatum ℚ ι) {d : ℕ}

/-- **Laurent–Puiseux expansion of a rational Nahm sum.** For every denominator
`d` of `Q`, the Laurent expansion in `q_d = exp(2πiτ/d)` converges to the analytic sum
on the entire upper half-plane. The exponent of `q` indexed by `j` is `j / d`, with
the branch fixed by `τ`. -/
theorem hasSum_laurentQExpansion_analyticNahmSum
    (hd : IsQuadraticDenominator R.A R.B R.C d) (τ : ℍ) :
    HasSum (fun j : ℤ ↦
      (UpperHalfPlane.laurentQExpansion d fun z : ℍ ↦ analyticNahmSum R.toReal z).coeff j *
        cexp (2 * π * I * j * τ / d)) (analyticNahmSum R.toReal τ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hper := periodic_analyticNahmSum_comp_ofComplex R hd
  simpa only [Periodic.qParam_zpow, ofReal_natCast] using
    UpperHalfPlane.hasSum_laurentQExpansion_of_mdifferentiable hd' hper
      (mdifferentiable_analyticNahmSum R.toReal)
      (meromorphicAt_cuspFunction_analyticNahmSum R.toReal hd' hper) τ

end TauCeti
