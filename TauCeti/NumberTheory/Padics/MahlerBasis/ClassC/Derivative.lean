/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MahlerBasis.ClassC
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.Choose.Norm

/-!
# The derivative of functions of class `C^r`

Let `E` be a complete ultrametric normed `ℚ_p`-vector space and `r ≥ 0`. A function `f` of class
`C^(r + 1)` on `ℤ_p` (`TauCeti.ClassC p E (r + 1)`) is differentiable, and its derivative is of
class `C^r`. The derivative is the continuous linear map

`TauCeti.ClassC.derivative S : C^(r + 1)(ℤ_p, E) → C^r(ℤ_p, E)`,   `‖f'‖_{C^r} ≤ p⁻¹ ‖f‖_{C^(r+1)}`,

given on Mahler coefficients by `d/dx = log (1 + Δ) = ∑_{k ≥ 0} (-1)ᵏ Δ^(k+1) / (k + 1)`:

`aₘ(f') = ∑_{k ≥ 0} (-1)ᵏ / (k + 1) • a_{m + k + 1}(f)`.

The series converges because `‖1 / (k + 1)‖ ≤ p ^ (ℓ(k + 1) - 1)`, where `ℓ(n)` is the number of
base-`p` digits of `n`: dividing by `k + 1` costs at most one power of the digit weight, which is
exactly the difference between `C^(r + 1)` and `C^r`. On the Mahler functions this is the classical
formula `d/dx binom(x, n) = ∑_{j < n} (-1)ʲ / (j + 1) binom(x, n - j - 1)`
(`TauCeti.ClassC.derivative_mahlerTerm`).

That this coefficient operator differentiates comes from the Chu–Vandermonde identity
`binom(x + d, n) - binom(x, n) = ∑_{j < n} binom(d, j + 1) binom(x, n - j - 1)`, together with the
estimates of `PadicInt.norm_choose_succ_sub_le` and `PadicInt.norm_choose_succ_sub_le_sq` for the
first-order remainder `binom(d, j + 1) - (-1)ʲ d / (j + 1)`: it is at most `p ^ (ℓ(n) - 1) ‖d‖` and
at most `n² ‖d‖²`. The first bound controls the Mahler terms of high degree, whose weighted
coefficients are small, and the second the finitely many others, so that

`‖f(y) - f(x) - (y - x) • f'(x)‖ ≤ ε ‖y - x‖`   whenever `‖y - x‖ < δ`,

uniformly in `x` (`TauCeti.ClassC.exists_norm_sub_sub_smul_derivative_le`). Since `ℤ_p` has no
isolated points, this determines `f'`. In particular the derivative vanishes on the locally
constant functions, and therefore on their closure in `C^(r + 1)`.

## Main definitions

* `TauCeti.ClassC.derivative S`: the derivative `C^(r + 1)(ℤ_p, E) →L[S] C^r(ℤ_p, E)`.

## Main results

* `TauCeti.ClassC.hasSum_mahlerEquiv_derivative`: the Mahler coefficients of the derivative.
* `TauCeti.ClassC.norm_derivative_le`: `‖f'‖_{C^r} ≤ p⁻¹ ‖f‖_{C^(r+1)}`.
* `TauCeti.ClassC.derivative_mahlerTerm`: the derivative of `x ↦ binom(x, n) • a`.
* `TauCeti.ClassC.exists_norm_sub_sub_smul_derivative_le` and
  `TauCeti.ClassC.isLittleO_sub_sub_smul_derivative`: the derivative differentiates, uniformly.
* `TauCeti.ClassC.derivative_apply_eq_of_isLittleO`: it is the only such function.
* `TauCeti.ClassC.derivative_eq_zero_of_mem_closure`: it vanishes on the closure of the locally
  constant functions.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.5, Proposition I.5.16.
-/

public noncomputable section

open Filter Topology Asymptotics PadicInt
open scoped NNReal ZeroAtInfty

namespace TauCeti

namespace ClassC

variable {p : ℕ} [hp : Fact p.Prime]

/-- Dividing by `m` costs at most `p ^ (ℓ(m) - 1)`: `p ‖1 / m‖ ≤ p ^ ℓ(m)`. -/
private theorem natCast_mul_norm_inv_natCast_le_weight_one (m : ℕ) :
    (p : ℝ) * ‖(m : ℚ_[p])⁻¹‖ ≤ weight p 1 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.out.ne_one
  have hu' : ‖(u : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hu)
  have hv : v + 1 ≤ (p.digits (p ^ v * u)).length :=
    (Nat.lt_digits_length_iff hp.out.one_lt _).2
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h ↦ hu (h ▸ dvd_zero p)))
  rw [weight_one_left, Nat.cast_mul, Nat.cast_pow, norm_inv, norm_mul, hu', mul_one,
    Padic.norm_p_pow, zpow_neg, inv_inv, zpow_natCast, ← pow_succ']
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) hv

/-- The coefficient `(-1)ᵏ / (k + 1)` of `Δ ^ (k + 1)` in `log (1 + Δ)` has norm at most
`p ^ (ℓ(k + 1) - 1)`. -/
private theorem natCast_mul_norm_neg_one_pow_div_le (k : ℕ) :
    (p : ℝ) * ‖((-1) ^ k / (k + 1) : ℚ_[p])‖ ≤ weight p 1 (k + 1) := by
  have := natCast_mul_norm_inv_natCast_le_weight_one (p := p) (k + 1)
  rw [Nat.cast_succ, norm_inv] at this
  rwa [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E] [NormedSpace ℚ_[p] E] {r : ℝ≥0}

/-! ### The Mahler coefficients of the derivative -/

/-- The `k`-th term `(-1)ᵏ / (k + 1) • a_{m + k + 1}(f)` of the `m`-th Mahler coefficient of the
derivative. -/
private def derivTerm (f : C(ℤ_[p], E)) (m k : ℕ) : E :=
  ((-1) ^ k / (k + 1) : ℚ_[p]) • mahlerEquiv E f (m + k + 1)

private theorem weight_mul_norm_derivTerm_le (f : C(ℤ_[p], E)) (m k : ℕ) :
    weight p r m * ‖derivTerm f m k‖ ≤
      (p : ℝ)⁻¹ * (weight p (r + 1) (m + k + 1) * ‖mahlerEquiv E f (m + k + 1)‖) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hc : ‖((-1) ^ k / (k + 1) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * weight p 1 (m + k + 1) := by
    rw [le_inv_mul_iff₀ hp0]
    exact (natCast_mul_norm_neg_one_pow_div_le k).trans (weight_monotone 1 (by omega))
  rw [derivTerm, norm_smul, weight_add]
  calc weight p r m * (‖((-1) ^ k / (k + 1) : ℚ_[p])‖ * ‖mahlerEquiv E f (m + k + 1)‖)
      ≤ weight p r (m + k + 1) *
          (((p : ℝ)⁻¹ * weight p 1 (m + k + 1)) * ‖mahlerEquiv E f (m + k + 1)‖) := by
        gcongr
        · exact (weight_pos r _).le
        · exact weight_monotone r (by omega)
    _ = _ := by ring

private theorem tendsto_derivTerm (f : ClassC p E (r + 1)) (m : ℕ) :
    Tendsto (derivTerm f.toContinuousMap m) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k ↦ (p : ℝ)⁻¹ *
      (weight p (r + 1) (m + k + 1) * ‖mahlerEquiv E f.toContinuousMap (m + k + 1)‖))
      atTop (𝓝 0) := by
    simpa using (f.tendsto_weight_mul_norm_mahlerEquiv.comp
      ((tendsto_add_atTop_nat (m + 1)).congr fun k ↦ by ring)).const_mul (p : ℝ)⁻¹
  refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) hlim
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight r m)).trans
    (weight_mul_norm_derivTerm_le _ m k)

private theorem summable_derivTerm (f : ClassC p E (r + 1)) (m : ℕ) :
    Summable (derivTerm f.toContinuousMap m) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_derivTerm f m

/-- The `m`-th Mahler coefficient `∑_{k ≥ 0} (-1)ᵏ / (k + 1) • a_{m + k + 1}(f)` of the
derivative. -/
private def derivCoeff (f : C(ℤ_[p], E)) (m : ℕ) : E :=
  ∑' k, derivTerm f m k

/-- The weighted `m`-th coefficient of the derivative is controlled by the weighted Mahler
coefficients of `f` of degree greater than `m`. -/
private theorem weight_mul_norm_derivCoeff_le (f : C(ℤ_[p], E)) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, m < n → weight p (r + 1) n * ‖mahlerEquiv E f n‖ ≤ C) :
    weight p r m * ‖derivCoeff f m‖ ≤ (p : ℝ)⁻¹ * C := by
  have hw := weight_pos (p := p) r m
  refine (le_inv_mul_iff₀ hw).1 <| IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (by positivity) fun k ↦ (le_inv_mul_iff₀ hw).2 ?_
  exact (weight_mul_norm_derivTerm_le f m k).trans
    (mul_le_mul_of_nonneg_left (h _ (by omega)) (by positivity))

private theorem tendsto_weight_mul_norm_derivCoeff (f : ClassC p E (r + 1)) :
    Tendsto (fun m ↦ weight p r m * ‖derivCoeff f.toContinuousMap m‖) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun m ↦
    ha.trans_le (mul_nonneg (weight_pos r m).le (norm_nonneg _)), fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := f.exists_weight_mul_norm_mahlerEquiv_lt hε
  filter_upwards [eventually_ge_atTop N] with m hm
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  calc weight p r m * ‖derivCoeff f.toContinuousMap m‖ ≤ (p : ℝ)⁻¹ * ε :=
        weight_mul_norm_derivCoeff_le _ m hε.le fun n hn ↦ (hN n (by omega)).le
    _ < 1 * ε := by gcongr
    _ = ε := one_mul ε

private theorem derivCoeff_add (f g : ClassC p E (r + 1)) (m : ℕ) :
    derivCoeff (f + g).toContinuousMap m =
      derivCoeff f.toContinuousMap m + derivCoeff g.toContinuousMap m := by
  rw [derivCoeff, derivCoeff, derivCoeff,
    ← (summable_derivTerm f m).tsum_add (summable_derivTerm g m)]
  congr 1
  ext k
  simp [derivTerm, toContinuousMap_add, smul_add]

/-- The Mahler coefficients of the derivative, as a null sequence. -/
private def derivSeq (f : ClassC p E (r + 1)) : C₀(ℕ, E) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (derivCoeff f.toContinuousMap) <| by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (tendsto_weight_mul_norm_derivCoeff f)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight r m)

private theorem mahlerEquiv_symm_derivSeq (f : ClassC p E (r + 1)) (m : ℕ) :
    mahlerEquiv E ((mahlerEquiv (p := p) E).symm (derivSeq f)) m =
      derivCoeff f.toContinuousMap m := by
  rw [LinearIsometryEquiv.apply_symm_apply, derivSeq, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- The derivative of `f`, the function of class `C^r` with Mahler coefficients
`derivCoeff f`. -/
private def derivFun (f : ClassC p E (r + 1)) : ClassC p E r :=
  ⟨(mahlerEquiv E).symm (derivSeq f), by
    simpa only [mahlerEquiv_symm_derivSeq] using tendsto_weight_mul_norm_derivCoeff f⟩

private theorem mahlerEquiv_derivFun (f : ClassC p E (r + 1)) (m : ℕ) :
    mahlerEquiv E (derivFun f).toContinuousMap m = derivCoeff f.toContinuousMap m :=
  mahlerEquiv_symm_derivSeq f m

private theorem norm_derivFun_le (f : ClassC p E (r + 1)) :
    ‖derivFun f‖ ≤ (p : ℝ)⁻¹ * ‖f‖ :=
  norm_le_iff.2 fun m ↦ by
    rw [mahlerEquiv_derivFun]
    exact weight_mul_norm_derivCoeff_le _ m (norm_nonneg f) fun n _ ↦
      weight_mul_norm_mahlerEquiv_le_norm f n

section Scalar

variable (S : Type*) [SeminormedRing S] [Module S E] [IsBoundedSMul S E]

omit [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E] in
/-- A bounded action on `E` commutes with `ℚ_p`: `c • ·` is additive and continuous, hence
`ℚ`-linear and, by density, `ℚ_p`-linear. -/
private theorem smul_comm_padic (c : S) (q : ℚ_[p]) (a : E) : c • q • a = q • c • a :=
  congrFun ((Padic.denseRange_ratCast p).equalizer
    ((continuous_const_smul c).comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const)
    (funext fun q ↦ map_ratCast_smul (DistribSMul.toAddMonoidHom E c) ℚ_[p] ℚ_[p] q a)) q

private theorem derivCoeff_smul (c : S) (f : ClassC p E (r + 1)) (m : ℕ) :
    derivCoeff (c • f).toContinuousMap m = c • derivCoeff f.toContinuousMap m := by
  rw [derivCoeff, derivCoeff, ← (summable_derivTerm f m).tsum_const_smul c]
  congr 1
  ext k
  rw [derivTerm, derivTerm, toContinuousMap_smul, mahlerEquiv_smul, smul_apply, smul_comm_padic]

/-- **The derivative of functions of class `C^(r + 1)`**, a function of class `C^r`. On Mahler
coefficients it is `d/dx = log (1 + Δ)`: the `m`-th Mahler coefficient of the derivative of `f` is
`∑_{k ≥ 0} (-1)ᵏ / (k + 1) • a_{m + k + 1}(f)` (`TauCeti.ClassC.hasSum_mahlerEquiv_derivative`),
and it differentiates `f` (`TauCeti.ClassC.exists_norm_sub_sub_smul_derivative_le`). It is
`S`-linear for every seminormed ring `S` acting boundedly on `E`, and has norm at most `p⁻¹`. -/
def derivative : ClassC p E (r + 1) →L[S] ClassC p E r :=
  LinearMap.mkContinuous
    { toFun := derivFun
      map_add' f g := toContinuousMap_injective <| (mahlerEquiv E).injective <|
        ZeroAtInftyContinuousMap.ext fun m ↦ by
          rw [toContinuousMap_add, map_add, add_apply, mahlerEquiv_derivFun,
            mahlerEquiv_derivFun, mahlerEquiv_derivFun, derivCoeff_add]
      map_smul' c f := toContinuousMap_injective <| (mahlerEquiv E).injective <|
        ZeroAtInftyContinuousMap.ext fun m ↦ by
          rw [RingHom.id_apply, toContinuousMap_smul, mahlerEquiv_smul,
            smul_apply, mahlerEquiv_derivFun, mahlerEquiv_derivFun,
            derivCoeff_smul] }
    (p : ℝ)⁻¹ norm_derivFun_le

/-- **The Mahler coefficients of the derivative**: the `m`-th Mahler coefficient of `f'` is the sum
of the series `∑_{k ≥ 0} (-1)ᵏ / (k + 1) • a_{m + k + 1}(f)`. -/
theorem hasSum_mahlerEquiv_derivative (f : ClassC p E (r + 1)) (m : ℕ) :
    HasSum (fun k : ℕ ↦ ((-1) ^ k / (k + 1) : ℚ_[p]) • mahlerEquiv E f.toContinuousMap (m + k + 1))
      (mahlerEquiv E (derivative S f).toContinuousMap m) := by
  rw [show derivative S f = derivFun f from (rfl), mahlerEquiv_derivFun]
  exact (summable_derivTerm f m).hasSum

theorem mahlerEquiv_derivative (f : ClassC p E (r + 1)) (m : ℕ) :
    mahlerEquiv E (derivative S f).toContinuousMap m =
      ∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[p]) • mahlerEquiv E f.toContinuousMap (m + k + 1) :=
  (hasSum_mahlerEquiv_derivative S f m).tsum_eq.symm

/-- **The derivative loses one order of smoothness and contracts**:
`‖f'‖_{C^r} ≤ p⁻¹ ‖f‖_{C^(r+1)}`.
For `r = 0` the bound is attained by `f(x) = x`. -/
theorem norm_derivative_le (f : ClassC p E (r + 1)) :
    ‖derivative S f‖ ≤ (p : ℝ)⁻¹ * ‖f‖ :=
  norm_derivFun_le f

/-- **The derivative of a Mahler function**:
`d/dx (binom(x, n) • a) = ∑_{j < n} (-1)ʲ / (j + 1) • binom(x, n - (j + 1)) • a`. -/
theorem derivative_mahlerTerm (a : E) (n : ℕ) :
    derivative S (mahlerTerm (p := p) (r + 1) a n) =
      ∑ j ∈ Finset.range n, ((-1) ^ j / (j + 1) : ℚ_[p]) • mahlerTerm r a (n - (j + 1)) := by
  refine toContinuousMap_injective <| (mahlerEquiv (p := p) E).injective <|
    ZeroAtInftyContinuousMap.ext fun m ↦ ?_
  have hsum (s : Finset ℕ) (g : ℕ → C₀(ℕ, E)) : (∑ j ∈ s, g j) m = ∑ j ∈ s, g j m :=
    map_sum (FunLike.evalAddMonoidHom C₀(ℕ, E) m) g s
  simp only [mahlerEquiv_derivative, toContinuousMap_mahlerTerm, mahlerEquiv_mahlerTerm,
    toContinuousMap_sum, toContinuousMap_smul, map_sum, mahlerEquiv_smul, hsum, smul_apply,
    ZeroAtInftyContinuousMap.single_apply]
  by_cases hm : m < n
  · have h1 : m + (n - 1 - m) + 1 = n := by omega
    have h2 : n - (n - 1 - m + 1) = m := by omega
    rw [tsum_eq_single (n - 1 - m) fun k hk ↦ by simp [show m + k + 1 ≠ n by omega],
      Finset.sum_eq_single (n - 1 - m) (fun j hj' hj ↦ by
          have := Finset.mem_range.1 hj'
          simp [show m ≠ n - (j + 1) by omega])
        fun h ↦ absurd (Finset.mem_range.2 (by omega)) h, h1, h2]
    simp
  · have h1 (k : ℕ) : m + k + 1 ≠ n := by omega
    rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [show m ≠ n - (j + 1) by have := Finset.mem_range.1 hj; omega]]
    simp [h1]

/-- The derivative of a Mahler function, evaluated. -/
private theorem derivative_mahlerTerm_apply (a : E) (n : ℕ) (x : ℤ_[p]) :
    derivative S (mahlerTerm (p := p) (r + 1) a n) x =
      ∑ j ∈ Finset.range n, ((-1) ^ j / (j + 1) : ℚ_[p]) • Ring.choose x (n - (j + 1)) • a := by
  have hsum (s : Finset ℕ) (g : ℕ → ClassC p E r) : (∑ j ∈ s, g j) x = ∑ j ∈ s, g j x :=
    map_sum (FunLike.evalAddMonoidHom (ClassC p E r) x) g s
  simp [derivative_mahlerTerm, hsum]

/-! ### The derivative differentiates -/

omit [IsUltrametricDist E] [CompleteSpace E] in
/-- The bounded `ℤ_p`-action on `E` is the restriction of the `ℚ_p`-action: the two agree on `ℕ`,
which is dense in `ℤ_p`. -/
private theorem padicInt_smul_eq (c : ℤ_[p]) (v : E) : c • v = (c : ℚ_[p]) • v := by
  have h₁ : Continuous fun c : ℤ_[p] ↦ c • v := continuous_id.smul continuous_const
  have h₂ : Continuous fun c : ℤ_[p] ↦ (c : ℚ_[p]) • v :=
    continuous_subtypeVal.smul continuous_const
  refine congrFun (PadicInt.denseRange_natCast.equalizer h₁ h₂ (funext fun n ↦ ?_)) c
  simp only [Function.comp_apply, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]

omit [IsUltrametricDist E] [CompleteSpace E] in
private theorem norm_padicInt_smul (c : ℤ_[p]) (v : E) : ‖c • v‖ = ‖c‖ * ‖v‖ := by
  rw [padicInt_smul_eq, norm_smul, norm_coe]

/-- The first-order remainder of a Mahler function, by the Chu–Vandermonde identity. -/
private theorem mahlerTerm_sub_sub_smul_derivative (a : E) (n : ℕ) (x d : ℤ_[p]) :
    mahlerTerm (p := p) (r + 1) a n (x + d) - mahlerTerm (r + 1) a n x -
        d • derivative S (mahlerTerm (p := p) (r + 1) a n) x =
      ∑ j ∈ Finset.range n, (((Ring.choose d (j + 1) : ℤ_[p]) : ℚ_[p]) - (-1) ^ j / (j + 1) * d) •
        Ring.choose x (n - (j + 1)) • a := by
  have hV : Ring.choose (x + d) n - Ring.choose x n =
      ∑ j ∈ Finset.range n, Ring.choose d (j + 1) * Ring.choose x (n - (j + 1)) := by
    rw [add_comm x d, Ring.add_choose_eq n (Commute.all d x),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Ring.choose d i * Ring.choose x j),
      Finset.sum_range_succ', Ring.choose_zero_right, one_mul, Nat.sub_zero, add_sub_cancel_right]
  rw [derivative_mahlerTerm_apply, mahlerTerm_apply, mahlerTerm_apply, ← sub_smul, hV,
    Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul, sub_smul, padicInt_smul_eq (Ring.choose d (j + 1)), padicInt_smul_eq d, smul_smul,
    mul_comm]

/-- The first-order remainder of the Mahler function `x ↦ binom(x, n) • a` is at most `C ‖a‖` if
the remainders `binom(d, j + 1) - (-1)ʲ / (j + 1) d` of the binomial coefficients are at most
`C`. -/
private theorem norm_mahlerTerm_sub_sub_smul_derivative_le (a : E) (n : ℕ) (x d : ℤ_[p]) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ j < n,
      ‖((Ring.choose d (j + 1) : ℤ_[p]) : ℚ_[p]) - (-1) ^ j / (j + 1) * d‖ ≤ C) :
    ‖mahlerTerm (p := p) (r + 1) a n (x + d) - mahlerTerm (r + 1) a n x -
        d • derivative S (mahlerTerm (p := p) (r + 1) a n) x‖ ≤ C * ‖a‖ := by
  rw [mahlerTerm_sub_sub_smul_derivative]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj ↦ ?_
  rw [norm_smul]
  exact mul_le_mul (h j (Finset.mem_range.1 hj)) ((norm_smul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg a) (norm_le_one _))) (norm_nonneg _) hC

/-- The first-order remainder of `x ↦ binom(x, n) • a` is quadratic in the increment `d`. -/
private theorem norm_mahlerTerm_sub_sub_smul_derivative_le_sq (a : E) (n : ℕ) (x d : ℤ_[p]) :
    ‖mahlerTerm (p := p) (r + 1) a n (x + d) - mahlerTerm (r + 1) a n x -
        d • derivative S (mahlerTerm (p := p) (r + 1) a n) x‖ ≤ n ^ 2 * ‖d‖ ^ 2 * ‖a‖ :=
  norm_mahlerTerm_sub_sub_smul_derivative_le S a n x d (by positivity) fun j hj ↦
    (norm_choose_succ_sub_le_sq d j).trans (by gcongr; exact_mod_cast (by omega : j + 1 ≤ n))

/-- The first-order remainder of `x ↦ binom(x, n) • a` is linear in the increment `d`, with
coefficient `p⁻¹` times the `C^(r + 1)` norm `p ^ ((r + 1) ℓ(n)) ‖a‖` of the Mahler term. -/
private theorem norm_mahlerTerm_sub_sub_smul_derivative_le_weight (a : E) (n : ℕ)
    (x d : ℤ_[p]) :
    ‖mahlerTerm (p := p) (r + 1) a n (x + d) - mahlerTerm (r + 1) a n x -
        d • derivative S (mahlerTerm (p := p) (r + 1) a n) x‖ ≤
      (p : ℝ)⁻¹ * ‖d‖ * (weight p (r + 1) n * ‖a‖) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hw := weight_pos (p := p) 1 n
  refine (norm_mahlerTerm_sub_sub_smul_derivative_le S a n x d
    (C := (p : ℝ)⁻¹ * weight p 1 n * ‖d‖) (by positivity) fun j hj ↦
      (norm_choose_succ_sub_le d j).trans ?_).trans ?_
  · gcongr
    rw [le_inv_mul_iff₀ hp0]
    have := natCast_mul_norm_inv_natCast_le_weight_one (p := p) (j + 1)
    push_cast at this
    exact this.trans (weight_monotone 1 (by omega))
  · calc (p : ℝ)⁻¹ * weight p 1 n * ‖d‖ * ‖a‖ = (p : ℝ)⁻¹ * ‖d‖ * (weight p 1 n * ‖a‖) := by ring
      _ ≤ _ := by gcongr; exact weight_le_weight le_add_self n

/-- **Functions of class `C^(r + 1)` are uniformly differentiable**, with derivative
`TauCeti.ClassC.derivative`: for every `ε > 0` there is `δ > 0` such that

`‖f(y) - f(x) - (y - x) • f'(x)‖ ≤ ε ‖y - x‖`   whenever `‖y - x‖ < δ`. -/
theorem exists_norm_sub_sub_smul_derivative_le (f : ClassC p E (r + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℤ_[p], ‖y - x‖ < δ →
      ‖f y - f x - (y - x) • derivative S f x‖ ≤ ε * ‖y - x‖ := by
  -- Mahler terms of degree `n ≥ N` have weighted coefficients below `ε`; the others are handled
  -- by the quadratic bound, once `‖y - x‖ < δ`.
  obtain ⟨N, hN⟩ := f.exists_weight_mul_norm_mahlerEquiv_lt hε
  set a := mahlerEquiv E f.toContinuousMap
  set M := (N : ℝ) ^ 2 * ‖f‖
  refine ⟨ε / (M + 1), by positivity, fun x y hxy ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by abel⟩
  rw [add_sub_cancel_left] at hxy ⊢
  have hd : ‖d‖ * (M + 1) < ε := (lt_div_iff₀ (by positivity)).1 hxy
  -- The remainder of `f` is the sum of the remainders of its Mahler terms.
  have hsum := f.hasSum_mahlerTerm
  have hR := ((ClassC.hasSum_apply hsum (x + d)).sub (ClassC.hasSum_apply hsum x)).sub
    ((ClassC.hasSum_apply ((derivative S).hasSum hsum) x).const_smul d)
  rw [← hR.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦ ?_
  rcases lt_or_ge n N with hn | hn
  · -- Low degree: the remainder is quadratic in `d`.
    have ha : (n : ℝ) ^ 2 * ‖a n‖ ≤ M :=
      mul_le_mul (by gcongr) (norm_mahlerEquiv_le_norm f n) (norm_nonneg _) (by positivity)
    refine (norm_mahlerTerm_sub_sub_smul_derivative_le_sq S (a n) n x d).trans ?_
    nlinarith [norm_nonneg d]
  · -- High degree: the remainder is linear in `d`, with a small coefficient.
    have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
    refine (norm_mahlerTerm_sub_sub_smul_derivative_le_weight S (a n) n x d).trans ?_
    calc (p : ℝ)⁻¹ * ‖d‖ * (weight p (r + 1) n * ‖a n‖) ≤ 1 * ‖d‖ * ε :=
          mul_le_mul (by gcongr) (hN n hn).le
            (mul_nonneg (weight_pos _ _).le (norm_nonneg _)) (by positivity)
      _ = ε * ‖d‖ := by ring

/-- **Functions of class `C^(r + 1)` are differentiable**:
`f(y) = f(x) + (y - x) • f'(x) + o(y - x)` as `y → x`. -/
theorem isLittleO_sub_sub_smul_derivative (f : ClassC p E (r + 1)) (x : ℤ_[p]) :
    (fun y ↦ f y - f x - (y - x) • derivative S f x) =o[𝓝 x] fun y ↦ y - x :=
  IsLittleO.of_bound fun c hc ↦ by
    obtain ⟨δ, hδ, h⟩ := exists_norm_sub_sub_smul_derivative_le S f hc
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    exact h x y (by rwa [Metric.mem_ball, dist_eq_norm] at hy)

/-- **The derivative is unique**: a vector `v` with `f(y) = f(x) + (y - x) • v + o(y - x)` as
`y → x` is `f'(x)`. -/
theorem derivative_apply_eq_of_isLittleO (f : ClassC p E (r + 1)) {x : ℤ_[p]} {v : E}
    (h : (fun y ↦ f y - f x - (y - x) • v) =o[𝓝 x] fun y ↦ y - x) :
    derivative S f x = v := by
  have hw := (isLittleO_sub_sub_smul_derivative S f x).sub h
  -- Test the difference along `y = x + pᵏ`, which tends to `x` and never equals it.
  have htend : Tendsto (fun k : ℕ ↦ x + (p : ℤ_[p]) ^ k) atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := x)).add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (norm_p (p := p) ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
    rwa [add_zero] at this
  have key (ε : ℝ) (hε : 0 < ε) : ‖v - derivative S f x‖ ≤ ε := by
    obtain ⟨k, hk⟩ := (htend.eventually (hw.def hε)).exists
    have hpk : 0 < ‖(p : ℤ_[p]) ^ k‖ := norm_pos_iff.2 (pow_ne_zero _ (by exact_mod_cast
      hp.out.ne_zero))
    have hrw : f (x + (p : ℤ_[p]) ^ k) - f x - (x + (p : ℤ_[p]) ^ k - x) • derivative S f x -
        (f (x + (p : ℤ_[p]) ^ k) - f x - (x + (p : ℤ_[p]) ^ k - x) • v) =
        (p : ℤ_[p]) ^ k • (v - derivative S f x) := by
      rw [add_sub_cancel_left, smul_sub]
      abel
    rw [hrw, add_sub_cancel_left, norm_padicInt_smul, mul_comm ε] at hk
    exact le_of_mul_le_mul_left hk hpk
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ by
    simpa using key ε hε))).symm

/-- **The derivative of a locally constant function vanishes.** -/
theorem derivative_eq_zero_of_isLocallyConstant (f : ClassC p E (r + 1))
    (hf : IsLocallyConstant f) : derivative S f = 0 := by
  ext x
  refine derivative_apply_eq_of_isLittleO S f ((isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl)
  filter_upwards [(hf.isOpen_fiber (f x)).mem_nhds rfl] with y hy
  simp [show f y = f x from hy]

/-- **The derivative vanishes on the closure of the locally constant functions** in
`C^(r + 1)(ℤ_p, E)`. -/
theorem derivative_eq_zero_of_mem_closure {f : ClassC p E (r + 1)}
    (hf : f ∈ closure {g : ClassC p E (r + 1) | IsLocallyConstant g}) : derivative S f = 0 :=
  closure_minimal (fun g hg ↦ derivative_eq_zero_of_isLocallyConstant S g hg)
    (isClosed_eq (derivative S).continuous continuous_const) hf

end Scalar

end ClassC

end TauCeti
