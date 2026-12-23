/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Order
public import TauCeti.Analysis.Analytic.Uniformizes
public import TauCeti.RingTheory.MvPowerSeries.LinearIndependent
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Complex.PowerSeries.Uniformizes
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.LaurentSeries.RatFunc
import TauCeti.RingTheory.MvPowerSeries.LowestJet
import TauCeti.RingTheory.MvPowerSeries.SiegelsLemma
import TauCeti.RingTheory.PowerSeries.TangentCoordinate

/-!
# Auxiliary functions with small integer coefficients along a uniformization

Let `q, f_1, …, f_m ∈ ℚ⟦X⟧`. For `d` separate variables and a degree bound `D`, the auxiliary
products are `G_j = ∏_s f_{i_s}(X_s) q(X_s)^{k_s}`, indexed by `j = (i, k) : Fin d → ι × Fin D`.
This file constructs integers `a_j`, not all zero, such that `F = ∑ a_j G_j` vanishes to order `α`
at the origin, with an explicit bound on the `a_j`; under linear independence over `ℚ(p)`, `F` is
nonzero. This is the auxiliary function of the arithmetic algebraicity theorem of Calegari,
Dimitrov and Tang.

* Suppose that `q` and the `f_i` lie in the integral lattice at scale `M`, and that the
  coefficients of every `f_i q^k` satisfy Cauchy bounds `B P^k / r^n` with `r ≤ M`, `1 ≤ P` and
  `1 ≤ B`. Multiplying the coefficient of a monomial `e` by `M^{deg e}` makes the coefficients of
  the `G_j` integers of absolute value at most `(M / r)^α P^{dD} B^d` whenever `deg e < α`. Siegel's
  lemma (`MvPowerSeries.exists_ne_zero_le_order_sum_zsmul`) then gives integers `a_j`, not all
  zero, with `ord F ≥ α` and
  `|a_j| ≤ ((m D)^d (M / r)^α P^{dD} B^d) ^ (N / ((m D)^d - N))`, where `N` is the number of
  monomials of degree `< α` in `d` variables
  (`TauCeti.exists_ne_zero_le_order_sum_zsmul_prod_toMvPowerSeries`, in
  `TauCeti.RingTheory.MvPowerSeries.SiegelsLemma`).
* In the setting of Calegari, Dimitrov and Tang, `q` is the expansion at `0` of a nonconstant
  rational function `p` regular at `0`, the series `p(χ)` and `f_i(χ)` are integral for a
  coordinate `χ = X + O(X²)`, and `p` and the `f_i` are uniformized along a common analytic `φ`
  with `φ(0) = 0` and `φ'(0) ≠ 0` by functions holomorphic on a compact neighbourhood of `0`.
  Uniform denominators of tangent coordinates
  (`TauCeti.exists_mem_scaledIntegralSeries_of_integralSeries_subst`) and the common Cauchy
  estimate for uniformized series (`TauCeti.exists_forall_norm_coeff_le_of_uniformizes`) give the
  constants `M, r, P, B` once and for all, independently of `d`, `D` and `α`. If the `f_i` are
  linearly independent over `ℚ(p)`, the auxiliary function is nonzero
  (`Transcendental.linearIndependent_prod_toMvPowerSeries_mul_pow`), and its pullback
  `F(χ(X_1), …, χ(X_d))` is integral (`MvPowerSeries.coeff_subst_sum_zsmul_prod_mem_range`), as
  the lowest-jet estimate `MvPowerSeries.exists_pow_norm_le_norm_coeff_mul_subst` requires
  (`TauCeti.exists_ne_zero_le_order_sum_zsmul_prod_of_uniformizes`).

The statements are non-asymptotic: the auxiliary parameters `D` and `d` are to be chosen as
functions of `α` afterwards. For `α ≥ 1` there are `N = (α - 1 + d).choose d` conditions
(`Finsupp.card_degree_le_eq_choose`); when `(m D)^d` exceeds `N` by a fixed factor, the exponent
`N / ((m D)^d - N)` stays bounded.

## Main results

* `TauCeti.exists_ne_zero_le_order_sum_zsmul_prod_of_uniformizes`: the auxiliary function for
  series integral along `χ` and uniformized along `φ`, with constants independent of the
  auxiliary parameters.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Lemma 2.1.2 and its proof, pp. 637–638.
-/

public section

open PowerSeries Metric
open scoped IntermediateField LaurentSeries RatFunc Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Common geometric coefficient bounds for the products `f i * q ^ k`: if `q` and the `f i` are
uniformized along `φ` by functions holomorphic on a compact neighbourhood `U` of `0`, there are
`0 < r ≤ 1`, `P ≥ 1` and `B ≥ 1` with `|coeff n (f i * q ^ k)| ≤ B Pᵏ / rⁿ` for all `i`, `k`
and `n`. -/
private theorem exists_abs_coeff_mul_pow_le_of_uniformizes [Finite ι] {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) (hφ' : deriv φ 0 ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 0)
    (hUc : IsCompact U)
    {q : ℚ⟦X⟧} {gq : ℂ → ℂ} (hgq : DifferentiableOn ℂ gq U) (hqg : Uniformizes φ q gq)
    {f : ι → ℚ⟦X⟧} {g : ι → ℂ → ℂ} (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hfg : ∀ i, Uniformizes φ (f i) (g i)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ P B : ℝ, 1 ≤ P ∧ 1 ≤ B ∧
      ∀ i k n, |((coeff n (f i * q ^ k) : ℚ) : ℝ)| ≤ B * P ^ k / r ^ n := by
  have := Fintype.ofFinite ι
  obtain ⟨r₀, hr₀, hcauchy⟩ := exists_forall_norm_coeff_le_of_uniformizes (K := ℚ) hφ hφ0 hφ' hU
  obtain ⟨Cq, hCq⟩ := hUc.exists_bound_of_continuousOn hgq.continuousOn
  choose Cg hCg using fun i ↦ hUc.exists_bound_of_continuousOn (hg i).continuousOn
  have hr : 0 < min r₀ 1 := lt_min hr₀ one_pos
  have hB : 1 ≤ 1 + ∑ i, |Cg i| := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨min r₀ 1, hr, min_le_right _ _, max 1 Cq, 1 + ∑ i, |Cg i|, le_max_left _ _, hB,
    fun i k n ↦ ?_⟩
  -- `f i * q ^ k` is uniformized by `g i * gq ^ k`, which is bounded by `B Pᵏ` on `U`
  have hgB (z : ℂ) (hz : z ∈ U) : ‖g i z‖ ≤ 1 + ∑ i, |Cg i| :=
    ((hCg i z hz).trans (le_abs_self _)).trans <| (Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (Cg j)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have h := hcauchy ((hfg i).mul (hqg.pow k)) ((hg i).mul (hgq.pow k))
    (fun z hz ↦ by
      rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
      exact mul_le_mul (hgB z hz) (pow_le_pow_left₀ (norm_nonneg _)
        ((hCq z hz).trans (le_max_right 1 Cq)) k) (by positivity) (by positivity)) n
  rw [eq_ratCast, Complex.norm_ratCast] at h
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hr n)
    (pow_le_pow_left₀ hr.le (min_le_left _ _) n))

/-- **Auxiliary function along a uniformization.** Let `p ∈ ℚ(X)` be nonconstant and regular at
`0`, with expansion `pSeries`, and let `χ = X + O(X²)` be such that `p(χ)` and every `f i (χ)`
are integral. Let `φ` be analytic at `0` with `φ 0 = 0` and `φ'(0) ≠ 0`, and let `p` and the
`f i` be uniformized along `φ` by functions holomorphic on a compact neighbourhood `U` of `0`.
Suppose that the `f i` are linearly independent over `ℚ(p)`.

Then there are constants `M ≥ 1`, `0 < r ≤ 1`, `P ≥ 1` and `B ≥ 1`, independent of `d`, `D` and
`α`, with the following property. Let `N` be the number of monomials of degree `< α` in `d`
variables, and suppose `N < (m D) ^ d`, where `m = card ι`. Then some integers `a j` make
`F = ∑ j, a j • ∏ s, f_{(j s).1}(X_s) p(X_s)^{(j s).2}` nonzero, of order at least `α`, with
`F(χ(X_1), …, χ(X_d))` integral, and
`|a j| ≤ ((m D) ^ d (M / r) ^ α P ^ (d D) B ^ d) ^ (N / ((m D) ^ d - N))`. -/
theorem exists_ne_zero_le_order_sum_zsmul_prod_of_uniformizes {p : RatFunc ℚ}
    (hp : ¬∃ c, p = RatFunc.C c) {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧}
    (hχ₀ : coeff 0 χ = 0) (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ))
    {f : ι → ℚ⟦X⟧} (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) (hφ' : deriv φ 0 ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 0)
    (hUc : IsCompact U) {gp : ℂ → ℂ} (hgp : DifferentiableOn ℂ gp U)
    (hpg : Uniformizes φ pSeries gp) {g : ι → ℂ → ℂ} (hg : ∀ i, DifferentiableOn ℂ (g i) U)
    (hfg : ∀ i, Uniformizes φ (f i) (g i)) :
    ∃ M : ℕ, 0 < M ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ P B : ℝ, 1 ≤ P ∧ 1 ≤ B ∧ ∀ d D α : ℕ,
      Nat.card {e : Fin d →₀ ℕ // e.degree < α} < (Fintype.card ι * D) ^ d →
      ∃ a : (Fin d → ι × Fin D) → ℤ,
        (∑ j : Fin d → ι × Fin D, a j • ∏ s, (f (j s).1).toMvPowerSeries s *
          pSeries.toMvPowerSeries s ^ ((j s).2 : ℕ)) ≠ 0 ∧
        (α : ℕ∞) ≤ (∑ j : Fin d → ι × Fin D, a j • ∏ s, (f (j s).1).toMvPowerSeries s *
          pSeries.toMvPowerSeries s ^ ((j s).2 : ℕ)).order ∧
        (∀ e, MvPowerSeries.coeff e ((∑ j : Fin d → ι × Fin D, a j • ∏ s,
          (f (j s).1).toMvPowerSeries s * pSeries.toMvPowerSeries s ^ ((j s).2 : ℕ)).subst
            fun s ↦ χ.toMvPowerSeries s) ∈ (algebraMap ℤ ℚ).range) ∧
        ∀ j, |(a j : ℝ)| ≤ ((Fintype.card ι * D) ^ d * ((M / r) ^ α * P ^ (d * D) * B ^ d)) ^
          ((Nat.card {e : Fin d →₀ ℕ // e.degree < α} : ℝ) /
            ((Fintype.card ι * D) ^ d - Nat.card {e : Fin d →₀ ℕ // e.degree < α})) := by
  have hq : Transcendental ℚ pSeries :=
    (transcendental_algebraMap_iff HahnSeries.ofPowerSeries_injective).mp
      (hreg ▸ TauCeti.RatFunc.transcendental_coe hp)
  -- arithmetic constant: uniform denominators of the tangent coordinate `χ`
  have hP₀ : pSeries ≠ C (constantCoeff pSeries) := fun h ↦
    hq (h ▸ isAlgebraic_algebraMap (A := ℚ⟦X⟧) (constantCoeff pSeries))
  have halg : IsAlgebraic (RatFunc ℚ) (pSeries : ℚ⸨X⸩) := by
    rw [hreg]
    exact isAlgebraic_algebraMap p
  obtain ⟨M, hM, hMχ⟩ := exists_mem_scaledIntegralSeries_of_integralSeries_subst halg hP₀
  -- analytic constants: a common Cauchy radius and bounds for the realizations on `U`
  obtain ⟨r, hr, hr1, P, B, hP, hB, hcoeff⟩ :=
    exists_abs_coeff_mul_pow_le_of_uniformizes hφ hφ0 hφ' hU hUc hgp hpg hg hfg
  refine ⟨M, hM, r, hr, hr1, P, B, hP, hB, fun d D α hcard ↦ ?_⟩
  obtain ⟨a, ha, hord, hbound⟩ := exists_ne_zero_le_order_sum_zsmul_prod_toMvPowerSeries
    (σ := Fin d) hM (hMχ χ hχ₀ hχ₁ hpχ _ hpχ) (fun i ↦ hMχ χ hχ₀ hχ₁ hpχ _ (hfχ i)) hr
    (hr1.trans (by exact_mod_cast hM)) hP hB hcoeff (by simpa using hcard)
  simp only [Fintype.card_fin] at hbound
  refine ⟨a, fun h0 ↦ ha ?_, hord, fun e ↦ ?_, hbound⟩
  · -- the auxiliary products are independent over `ℚ`, by independence in separate variables
    have hind := (hq.linearIndependent_prod_toMvPowerSeries_mul_pow (by rwa [hreg]) (Fin d)).comp
      (fun (j : Fin d → ι × Fin D) s ↦ ((j s).1, ((j s).2 : ℕ))) fun j j' h ↦ funext fun s ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrFun h s)
        exact Prod.ext h₁ (Fin.ext h₂)
    funext j
    have := Fintype.linearIndependent_iff.mp hind (fun j ↦ (a j : ℚ))
      (by simpa only [Function.comp_apply, Int.cast_smul_eq_zsmul] using h0) j
    exact_mod_cast this
  · -- the pullback of each factor `f i * pSeries ^ k` along `χ` is integral
    have hχ : constantCoeff χ = 0 := by rwa [← coeff_zero_eq_constantCoeff_apply]
    have hχs : HasSubst χ := .of_constantCoeff_zero' hχ
    simp_rw [← map_pow, ← map_mul]
    refine MvPowerSeries.coeff_subst_sum_zsmul_prod_mem_range hχ (fun j s ↦ ?_) a e
    rw [subst_mul hχs, subst_pow hχs, ← mem_scaledIntegralSeries_one (A := ℤ)]
    exact mul_mem (mem_scaledIntegralSeries_one.mpr (hfχ _))
      (pow_mem (mem_scaledIntegralSeries_one.mpr hpχ) _)

/-! ### Examples -/

/-- Vanishing to order `3` in two variables imposes six conditions, one for each of the monomials
`1, x, y, x², xy, y²`, whereas the box `{0, 1, 2}²` of exponents would give nine. -/
example : Nat.card {e : Fin 2 →₀ ℕ // e.degree < 3} = 6 := by
  simpa [Nat.lt_succ_iff, Nat.choose] using Finsupp.card_degree_le_eq_choose (Fin 2) 2

end TauCeti
