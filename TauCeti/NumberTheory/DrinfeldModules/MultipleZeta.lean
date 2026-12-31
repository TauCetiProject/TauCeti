/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DrinfeldModules.MultiplePowerSum
public import TauCeti.FieldTheory.RatFunc.CompletionAtInfty
import TauCeti.FieldTheory.RatFunc.Valuation
import TauCeti.Topology.Algebra.Valued.Nonarchimedean
import TauCeti.Topology.Algebra.Valued.Tendsto
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Thakur's multiple zeta values and their alternating versions

Let `F` be a finite field with `q` elements, `A = F[θ]`, `K = F(θ)` and `K∞ = F((1/θ))` the
completion of `K` at infinity, `RatFunc.CompletionAtInfty F`. For an array `(ε; s)` of depth `r`,
made of exponents `s = (s₁, …, s_r)` and characters `ε = (ε₁, …, ε_r)`, the (alternating) multiple
zeta value of Thakur and Harada is
`ζ_A(ε; s) = ∑ ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r) ∈ K∞`,
summed over the monic `a₁, …, a_r` in `A` with `deg a₁ > ⋯ > deg a_r`. Trivial characters give
Thakur's multiple zeta value `ζ_A(s)`, and in depth one the Carlitz zeta values
`ζ_A(n) = ∑_{a monic} a⁻ⁿ`. Unlike real multiple zeta values, no condition `s₁ ≥ 2` is needed.

We define `TauCeti.DrinfeldModules.multipleZeta F ε s` as the sum over `d ≥ 0` of the multiple
power sums `S_d(ε; s)` of `TauCeti.DrinfeldModules.multiplePowerSum`, which group the terms by the
degree `d = deg a₁`. Since `|S_d(ε; s)|∞ ≤ q ^ (-d)` for every array, the series converges in the
complete nonarchimedean field `K∞`; the empty array has value `1`. When `s₁ ≥ 1`, the terms of
the sum over monic tuples themselves tend to zero, and that sum converges unconditionally to the
same value.

## Main statements

* `TauCeti.DrinfeldModules.hasSum_multipleZeta`: `ζ_A(ε; s) = ∑_{d ≥ 0} S_d(ε; s)` in `K∞`, a
  convergent series for every array.
* `TauCeti.DrinfeldModules.multipleZeta_fin_zero`: the empty array has `ζ_A(∅) = 1`.
* `TauCeti.DrinfeldModules.hasSum_multipleZeta_fin_one`: in depth one,
  `ζ_A(ε; n) = ∑_{d ≥ 0} ε ^ d S_d(n)`.
* `TauCeti.DrinfeldModules.hasSum_multipleZeta_monic`: for `s₁ ≥ 1`, `ζ_A(ε; s)` is the
  unconditional sum over monic tuples with strictly decreasing degrees.
* `TauCeti.DrinfeldModules.hasSum_multipleZeta_fin_one_monic`: in depth one this is the sum
  `∑_{a monic} ε ^ deg a / a ^ n`, Carlitz's zeta value for `ε = 1`.

## References

* D. S. Thakur, *Function field arithmetic*, World Scientific (2004).
* R. Harada, *Alternating multiple zeta values in positive characteristic*, Math. Z. 298 (2021).
* T. Ngo Dac, *On Zagier–Hoffman's conjectures in positive characteristic*, Ann. of Math. 194
  (2021), §§1.2 and 2.
* B.-H. Im, H. Kim, K. N. Le, T. Ngo Dac, L. H. Pham, *Zagier–Hoffman's conjectures in positive
  characteristic*, arXiv:2205.07165, §§0.2 and 1.1.3.
-/

public section

noncomputable section

namespace TauCeti.DrinfeldModules

open _root_.Polynomial Filter Topology

variable (F : Type*) [Field F] [Finite F] [DecidableEq (RatFunc F)] {r : ℕ}

/-- The alternating multiple zeta value `ζ_A(ε; s) = ∑_{d ≥ 0} S_d(ε; s)` in the completion
`K∞ = F((1/θ))` at infinity: the sum of `ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r)` over
the monic `a₁, …, a_r` in `F[θ]` with `deg a₁ > ⋯ > deg a_r`, grouped by `deg a₁`. The series
converges for every array (`TauCeti.DrinfeldModules.hasSum_multipleZeta`). Trivial characters
`ε = 1` give Thakur's multiple zeta value `ζ_A(s)`, and the empty array has value `1`. -/
def multipleZeta (ε : Fin r → F) (s : Fin r → ℕ) : RatFunc.CompletionAtInfty F :=
  ∑' d : ℕ, algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) (multiplePowerSum F ε s d)

theorem multipleZeta_def (ε : Fin r → F) (s : Fin r → ℕ) :
    multipleZeta F ε s =
      ∑' d : ℕ, algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) (multiplePowerSum F ε s d) :=
  (rfl)

/-- The terms `S_d(ε; s)` of the zeta series tend to zero in `K∞`. -/
theorem tendsto_algebraMap_multiplePowerSum (ε : Fin r → F) (s : Fin r → ℕ) :
    Tendsto (fun d : ℕ ↦
      algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) (multiplePowerSum F ε s d))
      atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_valued_lt fun γ hγ ↦ ?_
  filter_upwards [eventually_ge_atTop (1 - WithZero.log γ).toNat] with d hd
  rw [RatFunc.CompletionAtInfty.valued_algebraMap]
  exact (inftyValuation_multiplePowerSum_le_exp_neg F ε s d).trans_lt
    ((WithZero.lt_log_iff_exp_lt hγ).mp (by omega))

/-- **Convergence of the zeta series**: `ζ_A(ε; s) = ∑_{d ≥ 0} S_d(ε; s)` converges in `K∞` for
every array, with no condition on `s₁`. -/
theorem hasSum_multipleZeta (ε : Fin r → F) (s : Fin r → ℕ) :
    HasSum (fun d : ℕ ↦
      algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) (multiplePowerSum F ε s d))
      (multipleZeta F ε s) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ tendsto_algebraMap_multiplePowerSum F ε s)).hasSum

/-- The empty array has `ζ_A(∅) = 1`: its only degree tuple is the empty one. -/
@[simp]
theorem multipleZeta_fin_zero (ε : Fin 0 → F) (s : Fin 0 → ℕ) : multipleZeta F ε s = 1 := by
  simp [multipleZeta_def, apply_ite (algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F))]

/-- In depth one, `ζ_A(ε; n) = ∑_{d ≥ 0} ε ^ d S_d(n)`. -/
theorem hasSum_multipleZeta_fin_one (ε : Fin 1 → F) (s : Fin 1 → ℕ) :
    HasSum (fun d : ℕ ↦ algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F)
      (RatFunc.C (ε 0) ^ d * powerSum F d (s 0))) (multipleZeta F ε s) := by
  simpa only [multiplePowerSum_fin_one] using hasSum_multipleZeta F ε s

/-! ### The sum over monic tuples -/

omit [Finite F] in
/-- A summand `ε ^ deg a / a ^ k`, for monic `a`, has `|ε ^ deg a / a ^ k|∞ ≤ q ^ (-k deg a)`. -/
private theorem inftyValuation_C_mul_inv_pow_le (e : F) {a : F[X]} (ha : a.Monic) (k : ℕ) :
    RatFunc.inftyValuation F (RatFunc.C e * (algebraMap F[X] (RatFunc F) a)⁻¹ ^ k) ≤
      WithZero.exp (-(k * (a.natDegree : ℤ))) := by
  have ha' : RatFunc.inftyValuation F (algebraMap F[X] (RatFunc F) a) =
      WithZero.exp (a.natDegree : ℤ) := by
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial F ha.ne_zero]
  rw [map_mul, map_pow, map_inv₀, ha', ← WithZero.exp_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
    mul_neg]
  exact mul_le_of_le_one_left' (RatFunc.inftyValuation_C_le_one e)

omit [Finite F] in
/-- The summand of `ζ_A(ε; s)` at a tuple of monic polynomials `a` has
`|∏ ε_i ^ deg a_i / a_i ^ s_i|∞ ≤ q ^ (-s₁ deg a₁)`. -/
private theorem inftyValuation_prod_C_mul_inv_pow_le (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ)
    {a : Fin (r + 1) → F[X]} (ha : ∀ i, (a i).Monic) :
    RatFunc.inftyValuation F (∏ i, RatFunc.C (ε i ^ (a i).natDegree) *
      (algebraMap F[X] (RatFunc F) (a i))⁻¹ ^ s i) ≤
        WithZero.exp (-(s 0 * ((a 0).natDegree : ℤ))) := by
  rw [map_prod, Fin.prod_univ_succ]
  refine (mul_le_of_le_one_right' (Finset.prod_le_one fun i _ ↦ ?_)).trans
    (inftyValuation_C_mul_inv_pow_le F _ (ha 0) _)
  exact (inftyValuation_C_mul_inv_pow_le F _ (ha i.succ) _).trans
    (WithZero.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-- The family of terms of `ζ_A(ε; s)` indexed by all tuples of polynomials: the summand
`ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r)` on monic tuples with strictly decreasing
degrees, and zero elsewhere. -/
private def monicTupleTerm (ε : Fin r → F) (s : Fin r → ℕ) :
    (Fin r → F[X]) → RatFunc.CompletionAtInfty F :=
  {a | (∀ i, (a i).Monic) ∧ StrictAnti (fun i ↦ (a i).natDegree)}.indicator fun a ↦
    algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F)
      (∏ i, RatFunc.C (ε i ^ (a i).natDegree) * (algebraMap F[X] (RatFunc F) (a i))⁻¹ ^ s i)

/-- If `s₁ ≥ 1`, the terms tend to zero: outside the finitely many monic tuples with
`deg a₁ < N`, they are zero or bounded by `q ^ (-N)`. -/
private theorem tendsto_monicTupleTerm (ε : Fin (r + 1) → F) {s : Fin (r + 1) → ℕ}
    (hs : 0 < s 0) : Tendsto (monicTupleTerm F ε s) cofinite (𝓝 0) := by
  classical
  refine tendsto_zero_of_forall_valued_lt fun γ hγ ↦ ?_
  refine ((Finset.range (1 - WithZero.log γ).toNat).biUnion
    fun d ↦ monicTuples F (r + 1) d).finite_toSet.subset fun a ha ↦ ?_
  replace ha : ¬ Valued.v (monicTupleTerm F ε s a) < γ := ha
  by_cases haT : (∀ i, (a i).Monic) ∧ StrictAnti (fun i ↦ (a i).natDegree)
  · have hdeg : (a 0).natDegree < (1 - WithZero.log γ).toNat := by
      by_contra! hN
      refine ha ?_
      rw [monicTupleTerm, Set.indicator_of_mem haT, RatFunc.CompletionAtInfty.valued_algebraMap]
      refine (inftyValuation_prod_C_mul_inv_pow_le F ε s haT.1).trans_lt
        ((WithZero.lt_log_iff_exp_lt hγ).mp ?_)
      have : ((a 0).natDegree : ℤ) ≤ s 0 * (a 0).natDegree :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs)
      omega
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hdeg,
      (mem_monicTuples_succ F).mpr ⟨haT.1, haT.2, rfl⟩⟩)
  · rw [monicTupleTerm, Set.indicator_of_notMem haT, map_zero] at ha
    exact absurd (pos_iff_ne_zero.mpr hγ) ha

/-- Summing the terms over the tuples whose first entry has degree `d` gives `S_d(ε; s)`. -/
private theorem tsum_monicTupleTerm_preimage (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ)
    (d : ℕ) : ∑' b : (fun a : Fin (r + 1) → F[X] ↦ (a 0).natDegree) ⁻¹' {d},
      monicTupleTerm F ε s b =
        algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F) (multiplePowerSum F ε s d) := by
  rw [tsum_subtype, tsum_eq_sum (s := monicTuples F (r + 1) d),
    multiplePowerSum_eq_sum_monicTuples, map_sum]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨hm, hanti, hd⟩ := (mem_monicTuples_succ F).mp ha
    rw [Set.indicator_of_mem (by simpa using hd), monicTupleTerm,
      Set.indicator_of_mem (⟨hm, hanti⟩ : (∀ i, (a i).Monic) ∧ StrictAnti _)]
  · refine fun a ha ↦ Set.indicator_apply_eq_zero.mpr fun hd ↦ ?_
    refine Set.indicator_of_notMem (fun haT ↦ ?_) _
    exact ha ((mem_monicTuples_succ F).mpr ⟨haT.1, haT.2, by simpa using hd⟩)

/-- **`ζ_A(ε; s)` as a sum over monic tuples**: if `s₁ ≥ 1`, the family of the terms
`ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r)` on the monic tuples with strictly
decreasing degrees, extended by zero, is summable in `K∞` with sum `ζ_A(ε; s)`. -/
theorem hasSum_multipleZeta_monic (ε : Fin (r + 1) → F) {s : Fin (r + 1) → ℕ} (hs : 0 < s 0) :
    HasSum ({a : Fin (r + 1) → F[X] |
      (∀ i, (a i).Monic) ∧ StrictAnti (fun i ↦ (a i).natDegree)}.indicator fun a ↦
        algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F)
          (∏ i, RatFunc.C (ε i ^ (a i).natDegree) * (algebraMap F[X] (RatFunc F) (a i))⁻¹ ^ s i))
      (multipleZeta F ε s) := by
  have hsum := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_monicTupleTerm F ε hs)
  -- Grouping the monic tuples by the degree of their first entry recovers the power sums `S_d`.
  have hfib := hsum.hasSum.tsum_fiberwise fun a ↦ (a 0).natDegree
  simp only [tsum_monicTupleTerm_preimage] at hfib
  rw [(hasSum_multipleZeta F ε s).unique hfib]
  -- the family in the statement is `monicTupleTerm F ε s` unfolded
  exact hsum.hasSum

/-- **The Carlitz zeta values**: `ζ_A(ε; n) = ∑_{a monic} ε ^ deg a / a ^ n` for `n ≥ 1`, an
unconditionally convergent sum in `K∞`; for `ε = 1` this is `ζ_A(n) = ∑_{a monic} a⁻ⁿ`. -/
theorem hasSum_multipleZeta_fin_one_monic (e : F) {n : ℕ} (hn : 0 < n) :
    HasSum ({a : F[X] | a.Monic}.indicator fun a ↦
      algebraMap (RatFunc F) (RatFunc.CompletionAtInfty F)
        (RatFunc.C (e ^ a.natDegree) * (algebraMap F[X] (RatFunc F) a)⁻¹ ^ n))
      (multipleZeta F ![e] ![n]) := by
  rw [← (Equiv.funUnique (Fin 1) F[X]).hasSum_iff]
  convert hasSum_multipleZeta_monic F ![e] (s := ![n]) hn using 1
  ext b
  by_cases hb : (b 0).Monic <;> simp [hb, Subsingleton.strictAnti]

end TauCeti.DrinfeldModules
