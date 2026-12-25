/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.Analysis.Analytic.Uniformizes
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.PowerSeries.AuxiliaryFunction
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Complex.ValueDistribution.Proximity.Basic
import TauCeti.Analysis.Complex.ValueDistribution.QuotientRepresentation
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.RingTheory.MvPowerSeries.LowestJet

/-!
# The arithmetic rank bound of Calegari, Dimitrov and Tang

Let `p ∈ ℚ(X)` be nonconstant and regular at `0`, and let `χ = X + O(X²)` be a coordinate with
`p(χ)` integral. Let `φ` be analytic at `0` with `φ 0 = 0`, and suppose that `p` is uniformized
along `φ` by a function `g` holomorphic on the open disc of radius `R` and continuous on the closed
disc. If `f_1, …, f_m ∈ ℚ⟦X⟧` are linearly independent over `ℚ(p)`, have integral pullbacks
`f_i(χ)`, and are uniformized along `φ` by functions holomorphic on the open disc, then

`m * log (R |φ'(0)|) ≤ e * J`, where `J` is the mean of `log⁺ |g|` over the circle `|z| = R`.

The mean `J` is `ValueDistribution.proximity g ⊤ R`, which is by definition the circle average of
`log⁺ ‖g‖`. For `R = 1` this contains the rank bound of Theorem 2.0.1 of Calegari,
Dimitrov and Tang.

## The argument

* *Cauchy extrapolation.* Let `F ≠ 0` be a sum of integer multiples of products
  `∏ s, G_{j,s}(X_s)` of one-variable series, with integral pullback along `χ`. The lowest jet of
  `F(φ(X_1), …, φ(X_d))` has a coefficient of absolute value at least `|φ'(0)| ^ deg`, and
  this coefficient is unchanged by a multiplier `∏ s, H(X_s)` with `H 0 = 1`. Cauchy's estimate in
  each variable bounds it from above (`TauCeti.mul_norm_deriv_pow_le_card_mul_of_le_order`).
* Apply this to the auxiliary function of
  `TauCeti.exists_ne_zero_le_order_sum_zsmul_prod_of_uniformizes` and `H = h ^ D`, where `h 0 = 1`
  and both `|h|` and `|h g|` are at most `exp A` on the circle. Letting the order of vanishing `α`
  tend to infinity with `d D / α → y` gives, for `X = d! (m y / d) ^ d > 1`,
  `log (R |φ'(0)|) ≤ y A + (C + C' y) / (X - 1)`, with constants `C` and `C'` independent of `d`,
  `y`, `h` and `A` (`TauCeti.exists_forall_log_mul_norm_deriv_le`). In the notation of the source,
  `X - 1` is `1 / κ`.
* If `y > e / m`, then `X → ∞` as `d → ∞`, because `(d / e) ^ d ≤ d!`. Hence
  `log (R |φ'(0)|) ≤ y A` for all such `y`, and so `m * log (R |φ'(0)|) ≤ e A`
  (`TauCeti.card_mul_log_mul_norm_deriv_le_exp_one_mul`).
* Nevanlinna's quotient representation (`AnalyticOnNhd.exists_log_norm_le_proximity_add`) provides
  multipliers `h` with `A` arbitrarily close to `J`, when `g` is analytic on a neighbourhood of the
  closed disc. The general case follows by letting the radius increase to `R`.

## Main results

* `TauCeti.card_mul_log_mul_norm_deriv_le_exp_one_mul`: the rank bound with a holomorphic
  multiplier.
* `TauCeti.card_mul_log_mul_norm_deriv_le_exp_one_mul_proximity`: the integrated rank bound.
* `TauCeti.card_le_exp_one_mul_proximity_div_log`: the integrated rank bound as an explicit bound on
  the number of independent series, when `1 < R |φ'(0)|`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Theorem 2.0.1, p. 635; Lemma 2.0.8, p. 636; §2.2, pp. 638–639; §2.3, pp. 639–641.
-/

public section

open Filter Metric PowerSeries
open scoped IntermediateField LaurentSeries RatFunc Topology

namespace TauCeti

/-! ### Cauchy extrapolation -/

/-- **Cauchy extrapolation for sums of separated products.** Let
`F = ∑ j, a j • ∏ s, G_{j,s}(X_s)` be a nonzero series of order at least `α`, with integer
coefficients `|a j| ≤ W` and one-variable factors `G j s` uniformized by `v j s` along `φ`, where
`φ 0 = 0`. Suppose that `F(χ(X_1), χ(X_2), …)` is integral for some `χ = X + O(X²)`. If `H 0 = 1`
and every `H * v j s` is bounded by `B` on the circle of radius `R`, where `1 ≤ R |φ'(0)|`, then
`(R |φ'(0)|) ^ α` is at most the number of summands times `W B ^ d`, where `d` is the number of
variables. -/
theorem mul_norm_deriv_pow_le_card_mul_of_le_order {J σ : Type*} [Fintype J] [Fintype σ]
    {χ : ℚ⟦X⟧} (hχ₀ : coeff 0 χ = 0) (hχ₁ : coeff 1 χ = 1) {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) {R : ℝ} (hRφ : 1 ≤ R * ‖deriv φ 0‖) {G : J → σ → ℚ⟦X⟧}
    {v : J → σ → ℂ → ℂ} (hGv : ∀ j s, Uniformizes φ (G j s) (v j s)) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0) (hH0 : H 0 = 1) (hHv : ∀ j s, DiffContOnCl ℂ (H * v j s) (ball 0 R))
    {B : ℝ} (hB : ∀ j s, ∀ z ∈ sphere 0 R, ‖H z * v j s z‖ ≤ B) {a : J → ℤ} {W : ℝ}
    (haW : ∀ j, |(a j : ℝ)| ≤ W) (hF : ∑ j, a j • ∏ s, (G j s).toMvPowerSeries s ≠ 0) {α : ℕ}
    (hα : (α : ℕ∞) ≤ (∑ j, a j • ∏ s, (G j s).toMvPowerSeries s).order)
    (hFχ : ∀ e, MvPowerSeries.coeff e ((∑ j, a j • ∏ s, (G j s).toMvPowerSeries s).subst
      fun s ↦ χ.toMvPowerSeries s) ∈ (algebraMap ℤ ℚ).range) :
    (R * ‖deriv φ 0‖) ^ α ≤ Fintype.card J * (W * B ^ Fintype.card σ) := by
  have hR : 0 < R := pos_of_mul_pos_left (zero_lt_one.trans_le hRφ) (norm_nonneg _)
  have hφT : constantCoeff (taylorSeries φ 0) = 0 := by rw [constantCoeff_taylorSeries, hφ0]
  -- the lowest jet of `F(φ(X_1), …, φ(X_d))`, multiplied by `∏ s, H(X_s)`
  obtain ⟨e, he, hle⟩ := MvPowerSeries.exists_pow_norm_le_norm_coeff_mul_subst (K := ℂ) hF
    (by rwa [← coeff_zero_eq_constantCoeff_apply]) hχ₁ hFχ hφT
    (u := ∏ s, (taylorSeries H 0).toMvPowerSeries s) (by simp [map_prod, hH0])
  have hsub : (∏ s, (taylorSeries H 0).toMvPowerSeries s) * (∑ j, a j • ∏ s,
      (G j s).toMvPowerSeries s).subst (fun s ↦ (taylorSeries φ 0).toMvPowerSeries s) =
      ∑ j, a j • ∏ s, (taylorSeries (H * v j s) 0).toMvPowerSeries s := by
    rw [← MvPowerSeries.coe_substAlgHom (MvPowerSeries.HasSubst.toMvPowerSeries hφT), map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, map_prod, mul_smul_comm, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun s _ ↦ ?_)
    rw [MvPowerSeries.coe_substAlgHom, subst_toMvPowerSeries_toMvPowerSeries hφT,
      ← (hGv j s).taylorSeries_eq hφ hφ0, taylorSeries_mul hH ((hGv j s).analyticAt hφ hφ0),
      map_mul]
  have hterm (j : J) : ‖MvPowerSeries.coeff e (a j • ∏ s,
      (taylorSeries (H * v j s) 0).toMvPowerSeries s)‖ ≤
      W * (B ^ Fintype.card σ / R ^ e.degree) := by
    rw [map_zsmul, coeff_prod_toMvPowerSeries, zsmul_eq_mul, norm_mul, Complex.norm_intCast,
      norm_prod]
    refine mul_le_mul (haW j) ?_ (by positivity) ((abs_nonneg _).trans (haW j))
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
      (hHv j s).norm_coeff_taylorSeries_le_of_forall_mem_sphere_norm_le hR (hB j s) (e s)).trans_eq
      ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [hsub, map_sum, hφ.coeff_taylorSeries_eq_iteratedDeriv_div] at hle
  calc (R * ‖deriv φ 0‖) ^ α ≤ (R * ‖deriv φ 0‖) ^ e.degree :=
        pow_le_pow_right₀ hRφ (by exact_mod_cast hα.trans_eq he.symm)
    _ = R ^ e.degree * ‖deriv φ 0‖ ^ e.degree := mul_pow _ _ _
    _ ≤ R ^ e.degree * ∑ _j : J, W * (B ^ Fintype.card σ / R ^ e.degree) := by
        gcongr
        simpa using hle.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- If `h 0 = 1` and `|h| ≤ exp A` on a circle about `0`, then `0 ≤ A`. -/
private theorem nonneg_of_norm_le_exp {h : ℂ → ℂ} {R A : ℝ} (hR : 0 < R)
    (hh : DiffContOnCl ℂ h (ball 0 R)) (hh0 : h 0 = 1)
    (hhA : ∀ z ∈ sphere 0 R, ‖h z‖ ≤ Real.exp A) : 0 ≤ A := by
  simpa [hh0] using hh.norm_coeff_taylorSeries_le_of_forall_mem_sphere_norm_le hR hhA 0

/-- The multiplier `h ^ D` absorbs up to `D` factors `g`:
`|h ^ D * (u * g ^ k)| ≤ s ^ D * c` whenever `k ≤ D`, `|h|, |h g| ≤ s` and `|u| ≤ c`. -/
private theorem norm_pow_mul_mul_pow_le {h g u : ℂ} {s c : ℝ} (hS : ‖h‖ ≤ s)
    (hhg : ‖h * g‖ ≤ s) (hu : ‖u‖ ≤ c) {k D : ℕ} (hkD : k ≤ D) :
    ‖h ^ D * (u * g ^ k)‖ ≤ s ^ D * c := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  calc ‖h ^ D * (u * g ^ k)‖ = ‖h‖ ^ (D - k) * ‖h * g‖ ^ k * ‖u‖ := by
        simp only [norm_mul, norm_pow, mul_pow]
        rw [← Nat.sub_add_cancel hkD, pow_add, Nat.add_sub_cancel]
        ring
    _ ≤ s ^ (D - k) * s ^ k * c := by gcongr
    _ = s ^ D * c := by rw [← pow_add, Nat.sub_add_cancel hkD]

/-! ### The limit in the order of vanishing -/

/-- If `D α / α → t` and `1 < d! (m t) ^ d`, then for large `α` there are fewer than `(m D) ^ d`
monomials of degree `< α` in `d` variables, and the Siegel exponent `N / ((m D) ^ d - N)` tends to
`1 / (d! (m t) ^ d - 1)`, where `N` is the number of these monomials. -/
private theorem tendsto_card_degree_lt_div_sub {m d : ℕ} {D : ℕ → ℕ} {t : ℝ}
    (hD : Tendsto (fun α ↦ (D α : ℝ) / α) atTop (𝓝 t)) (hX : 1 < d.factorial * (m * t) ^ d) :
    (∀ᶠ α in atTop, Nat.card {e : Fin d →₀ ℕ // e.degree < α} < (m * D α) ^ d) ∧
    Tendsto (fun α ↦ (Nat.card {e : Fin d →₀ ℕ // e.degree < α} : ℝ) /
      ((m * D α : ℝ) ^ d - Nat.card {e : Fin d →₀ ℕ // e.degree < α})) atTop
      (𝓝 (1 / (d.factorial * (m * t) ^ d - 1))) := by
  have hN := Finsupp.tendsto_card_degree_lt_div_pow (Fin d)
  rw [Fintype.card_fin] at hN
  have hM : Tendsto (fun α ↦ (m * D α : ℝ) ^ d / (α : ℝ) ^ d) atTop (𝓝 ((m * t) ^ d)) := by
    simpa only [← mul_div_assoc, div_pow] using (hD.const_mul (m : ℝ)).pow d
  have hlt : (1 : ℝ) / d.factorial < (m * t) ^ d := by
    rwa [div_lt_iff₀ (by positivity), mul_comm]
  constructor
  · filter_upwards [hN.eventually_lt hM hlt, eventually_ge_atTop 1] with α h hα
    exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (α : ℝ) ^ d)).1 h
  · have := hN.div (hM.sub hN) (sub_pos.2 hlt).ne'
    rw [div_div, mul_sub, mul_one_div_cancel (by positivity)] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with α hα
    simp only [Pi.div_apply]
    rw [← sub_div, div_div_div_cancel_right₀ (by positivity)]

/-- If `D α / α` converges to a positive limit, then `log (c D α) = o(α)` for every `c > 0`. -/
private theorem tendsto_log_mul_div {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {D : ℕ → ℕ}
    (hD : Tendsto (fun α ↦ (D α : ℝ) / α) atTop (𝓝 t)) :
    Tendsto (fun α ↦ Real.log (c * D α) / α) atTop (𝓝 0) := by
  have hlim := (((hD.const_mul c).log (mul_pos hc ht).ne').div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hD.eventually_const_lt ht, eventually_ge_atTop 1] with α hDα hα
  have hα0 : (α : ℝ) ≠ 0 := by positivity
  have hD0 : (D α : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hDα
  simp only [Function.comp_apply, id]
  rw [← add_div, ← Real.log_mul (by positivity) hα0, mul_assoc, div_mul_cancel₀ _ hα0]

/-- The logarithm of the comparison between the lowest jet and Cauchy's estimate. -/
private theorem mul_log_le_of_pow_le {L T Q P B K A ρ : ℝ} {d D α : ℕ} (hL : 0 < L) (hT : 0 < T)
    (hQ : 0 < Q) (hP : 0 < P) (hB : 0 < B) (hK : 0 < K)
    (h : L ^ α ≤ T ^ d * ((T ^ d * (Q ^ α * P ^ (d * D) * B ^ d)) ^ ρ * (Real.exp A ^ D * K) ^ d)) :
    α * Real.log L ≤ d * Real.log T +
      ρ * (d * Real.log T + α * Real.log Q + d * D * Real.log P + d * Real.log B) +
      d * (D * A + Real.log K) := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp] at this
  push_cast at this
  linarith

/-- The passage to the limit `α → ∞`. Suppose that, for all `D` and `α` such that the number `N` of
monomials of degree `< α` in `d` variables is less than `(m D) ^ d`, the bound furnished by Siegel's
lemma and Cauchy's estimate holds. Then `D = ⌈y α / d⌉` gives
`log L ≤ y A + (log Q + y log P) / (d! (m y / d) ^ d - 1)` in the limit. -/
private theorem log_le_of_forall_pow_le {L Q P B K A y : ℝ} {m d : ℕ} (hL : 0 < L)
    (hQ : 0 < Q) (hP : 0 < P) (hB : 0 < B) (hK : 0 < K) (hy : 0 < y)
    (hX : 1 < d.factorial * (m * y / d) ^ d)
    (h : ∀ D α : ℕ, Nat.card {e : Fin d →₀ ℕ // e.degree < α} < (m * D) ^ d →
      L ^ α ≤ (m * D : ℝ) ^ d * (((m * D : ℝ) ^ d * (Q ^ α * P ^ (d * D) * B ^ d)) ^
        ((Nat.card {e : Fin d →₀ ℕ // e.degree < α} : ℝ) /
          ((m * D : ℝ) ^ d - Nat.card {e : Fin d →₀ ℕ // e.degree < α})) *
        (Real.exp A ^ D * K) ^ d)) :
    Real.log L ≤
      y * A + (Real.log Q + Real.log P * y) / (d.factorial * (m * y / d) ^ d - 1) := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hX
  have hdR : (0 : ℝ) < d := by positivity
  have hm : 0 < (m : ℝ) := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
    rintro rfl
    norm_num [hd] at hX
  have hD : Tendsto (fun α : ℕ ↦ (⌈y / d * α⌉₊ : ℝ) / α) atTop (𝓝 (y / d)) :=
    (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  rw [mul_div_assoc] at hX ⊢
  obtain ⟨hcard, hρ⟩ := tendsto_card_degree_lt_div_sub hD hX
  have hlog := tendsto_log_mul_div hm (by positivity) hD
  have hlim := ((hlog.const_mul (d : ℝ)).add (hρ.mul ((((hlog.const_mul (d : ℝ)).add_const
    (Real.log Q)).add ((hD.const_mul (d : ℝ)).mul_const (Real.log P))).add
      (tendsto_const_div_atTop_nhds_zero_nat (d * Real.log B))))).add
    (((hD.mul_const A).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log K))).const_mul (d : ℝ))
  refine (ge_of_tendsto hlim ?_).trans_eq (by field_simp; ring)
  filter_upwards [hcard, eventually_ge_atTop 1] with α hα hα1
  have hmD : (0 : ℝ) < m * ⌈y / d * α⌉₊ := by positivity
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα1
  rw [← mul_le_mul_iff_of_pos_left hαR]
  refine (mul_log_le_of_pow_le hL hmD hQ hP hB hK (h _ _ hα)).trans_eq ?_
  field_simp

variable {ι : Type*} [Fintype ι]

/-- The comparison before the passage to the limit: under the hypotheses of
`TauCeti.exists_forall_log_mul_norm_deriv_le`, Cauchy extrapolation applied to the auxiliary
function bounds `(R |φ'(0)|) ^ α`, with constants `Q`, `P`, `B` and `K` that depend neither on the
multiplier `h` nor on `d`, `D` and `α`. -/
private theorem exists_forall_mul_norm_deriv_pow_le {p : RatFunc ℚ} (hp : ¬∃ c, p = RatFunc.C c)
    {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧} (hχ₀ : coeff 0 χ = 0)
    (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ)) {f : ι → ℚ⟦X⟧}
    (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) {R : ℝ} (hRφ : 1 < R * ‖deriv φ 0‖)
    {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 R)) (hpg : Uniformizes φ pSeries g) {u : ι → ℂ → ℂ}
    (hu : ∀ i, DiffContOnCl ℂ (u i) (ball 0 R)) (hfu : ∀ i, Uniformizes φ (f i) (u i)) :
    ∃ Q P B K : ℝ, 0 < Q ∧ 0 < P ∧ 0 < B ∧ 0 < K ∧ ∀ {h : ℂ → ℂ} {A : ℝ},
      DiffContOnCl ℂ h (ball 0 R) → h 0 = 1 → (∀ z ∈ sphere 0 R, ‖h z‖ ≤ Real.exp A) →
      (∀ z ∈ sphere 0 R, ‖h z * g z‖ ≤ Real.exp A) → ∀ {d : ℕ} (D α : ℕ),
      Nat.card {e : Fin d →₀ ℕ // e.degree < α} < (Fintype.card ι * D) ^ d →
      (R * ‖deriv φ 0‖) ^ α ≤ (Fintype.card ι * D : ℝ) ^ d *
        (((Fintype.card ι * D : ℝ) ^ d * (Q ^ α * P ^ (d * D) * B ^ d)) ^
          ((Nat.card {e : Fin d →₀ ℕ // e.degree < α} : ℝ) /
            ((Fintype.card ι * D : ℝ) ^ d - Nat.card {e : Fin d →₀ ℕ // e.degree < α})) *
          (Real.exp A ^ D * K) ^ d) := by
  have hR : 0 < R := pos_of_mul_pos_left (zero_lt_one.trans hRφ) (norm_nonneg _)
  have hφ' : deriv φ 0 ≠ 0 := fun h0 ↦ by norm_num [h0] at hRφ
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  obtain ⟨M, hM, r, hr, -, P, B, hP, hB, haux⟩ :=
    exists_ne_zero_le_order_sum_zsmul_prod_of_uniformizes hp hreg hχ₀ hχ₁ hpχ hfχ hf hφ hφ0 hφ'
      (closedBall_mem_nhds 0 (half_pos hR)) (isCompact_closedBall 0 (R / 2))
      (hg.differentiableOn.mono hsub) hpg (fun i ↦ (hu i).differentiableOn.mono hsub) hfu
  obtain ⟨K, hK, huK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ z ∈ sphere (0 : ℂ) R, ‖u i z‖ ≤ K := by
    choose k hk using fun i ↦ (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
      ((hu i).continuousOn_ball.mono sphere_subset_closedBall)
    obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
    exact ⟨max 1 K, by positivity, fun i z hz ↦
      (hk i z hz).trans ((hK (Set.mem_range_self i)).trans (le_max_right _ _))⟩
  refine ⟨M / r, P, B, K, by positivity, by positivity, by positivity, hK,
    fun {h A} hh hh0 hhA hhgA d D α hα ↦ ?_⟩
  obtain ⟨a, ha0, haα, haχ, haW⟩ := haux d D α hα
  simp only [← map_pow, ← map_mul] at ha0 haα haχ
  have hHv (j : Fin d → ι × Fin D) (s : Fin d) :
      DiffContOnCl ℂ (h ^ D * (u (j s).1 * g ^ ((j s).2 : ℕ))) (ball 0 R) :=
    ⟨(hh.differentiableOn.pow D).mul
      ((hu _).differentiableOn.mul (hg.differentiableOn.pow _)),
      (hh.continuousOn.pow D).mul ((hu _).continuousOn.mul (hg.continuousOn.pow _))⟩
  have hB (j : Fin d → ι × Fin D) (s : Fin d) (z : ℂ) (hz : z ∈ sphere 0 R) :
      ‖(h ^ D) z * (u (j s).1 * g ^ ((j s).2 : ℕ)) z‖ ≤ Real.exp A ^ D * K :=
    norm_pow_mul_mul_pow_le (hhA z hz) (hhgA z hz) (huK _ z hz) (j s).2.isLt.le
  have key := mul_norm_deriv_pow_le_card_mul_of_le_order hχ₀ hχ₁ hφ hφ0 hRφ.le
    (fun (j : Fin d → ι × Fin D) s ↦ (hfu (j s).1).mul (hpg.pow (j s).2))
    ((hh.differentiableOn.analyticAt (ball_mem_nhds 0 hR)).pow D) (by simp [hh0]) hHv hB haW ha0 haα
    haχ
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at key
  exact_mod_cast key

/-- **Cauchy extrapolation with a normalized multiplier** (Calegari–Dimitrov–Tang, §2.2). Let
`p ∈ ℚ(X)` be nonconstant and regular at `0`, with expansion `pSeries`, and let `χ = X + O(X²)` be
such that `p(χ)` and every `f i (χ)` are integral. Let `p` and the `f i` be uniformized along `φ`,
where `φ 0 = 0`, by functions `g` and `u i` holomorphic on the open disc of radius `R` and
continuous on the closed disc, and let the `f i` be linearly independent over `ℚ(p)`.

There are constants `C` and `C'` such that every `h` with `h 0 = 1` and `|h|, |h g| ≤ exp A` on the
circle of radius `R` satisfies `log (R |φ'(0)|) ≤ y A + (C + C' y) / (d! (m y / d) ^ d - 1)`, where
`m = card ι`, for all `d` and `y > 0` with `d! (m y / d) ^ d > 1`. -/
theorem exists_forall_log_mul_norm_deriv_le {p : RatFunc ℚ} (hp : ¬∃ c, p = RatFunc.C c)
    {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧} (hχ₀ : coeff 0 χ = 0)
    (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ)) {f : ι → ℚ⟦X⟧}
    (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hpg : Uniformizes φ pSeries g) {u : ι → ℂ → ℂ}
    (hu : ∀ i, DiffContOnCl ℂ (u i) (ball 0 R)) (hfu : ∀ i, Uniformizes φ (f i) (u i)) :
    ∃ C C' : ℝ, ∀ {h : ℂ → ℂ} {A : ℝ}, DiffContOnCl ℂ h (ball 0 R) → h 0 = 1 →
      (∀ z ∈ sphere 0 R, ‖h z‖ ≤ Real.exp A) → (∀ z ∈ sphere 0 R, ‖h z * g z‖ ≤ Real.exp A) →
      ∀ {d : ℕ} {y : ℝ}, 0 < y → 1 < d.factorial * (Fintype.card ι * y / d) ^ d →
        Real.log (R * ‖deriv φ 0‖) ≤
          y * A + (C + C' * y) / (d.factorial * (Fintype.card ι * y / d) ^ d - 1) := by
  rcases le_or_gt (R * ‖deriv φ 0‖) 1 with hle | hlt
  · refine ⟨0, 0, fun {h A} hh hh0 hhA _ {d y} hy _ ↦ ?_⟩
    simpa using (Real.log_nonpos (by positivity) hle).trans
      (mul_nonneg hy.le (nonneg_of_norm_le_exp hR hh hh0 hhA))
  obtain ⟨Q, P, B, K, hQ, hP, hB, hK, H⟩ := exists_forall_mul_norm_deriv_pow_le hp hreg hχ₀ hχ₁ hpχ
    hfχ hf hφ hφ0 hlt hg hpg hu hfu
  exact ⟨Real.log Q, Real.log P, fun hh hh0 hhA hhgA _ _ hy hX ↦
    log_le_of_forall_pow_le (zero_lt_one.trans hlt) hQ hP hB hK hy hX (H hh hh0 hhA hhgA)⟩

/-! ### The rank bounds -/

/-- For `b > e`, the quantity `d! (b / d) ^ d` tends to infinity with `d`. -/
private theorem tendsto_factorial_mul_div_pow_atTop {b : ℝ} (hb : Real.exp 1 < b) :
    Tendsto (fun d : ℕ ↦ d.factorial * (b / d) ^ d) atTop atTop := by
  have hb0 : 0 < b := (Real.exp_pos 1).trans hb
  refine tendsto_atTop_mono' _ ?_
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (Real.exp_pos 1)).2 hb))
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hfac := Real.pow_div_factorial_le_exp _ hd0.le d
  rw [div_le_comm₀ (by positivity) (by positivity), ← Real.exp_one_pow, ← div_pow] at hfac
  calc (b / Real.exp 1) ^ d = (d / Real.exp 1) ^ d * (b / d) ^ d := by
        rw [← mul_pow]
        field_simp
    _ ≤ d.factorial * (b / d) ^ d := by gcongr

/-- The rank bound with a holomorphic multiplier, when the uniformizations `u i` are continuous on
the closed disc. -/
private theorem card_mul_log_mul_norm_deriv_le_of_diffContOnCl {p : RatFunc ℚ}
    (hp : ¬∃ c, p = RatFunc.C c) {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧}
    (hχ₀ : coeff 0 χ = 0) (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ))
    {f : ι → ℚ⟦X⟧} (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hpg : Uniformizes φ pSeries g) {u : ι → ℂ → ℂ}
    (hu : ∀ i, DiffContOnCl ℂ (u i) (ball 0 R)) (hfu : ∀ i, Uniformizes φ (f i) (u i))
    {h : ℂ → ℂ} {A : ℝ} (hh : DiffContOnCl ℂ h (ball 0 R)) (hh0 : h 0 = 1)
    (hhA : ∀ z ∈ sphere 0 R, ‖h z‖ ≤ Real.exp A)
    (hhgA : ∀ z ∈ sphere 0 R, ‖h z * g z‖ ≤ Real.exp A) :
    Fintype.card ι * Real.log (R * ‖deriv φ 0‖) ≤ Real.exp 1 * A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using mul_nonneg (Real.exp_pos 1).le (nonneg_of_norm_le_exp hR hh hh0 hhA)
  obtain ⟨C, C', hC⟩ :=
    exists_forall_log_mul_norm_deriv_le hp hreg hχ₀ hχ₁ hpχ hfχ hf hφ hφ0 hR hg hpg hu hfu
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- let `d → ∞` for fixed `y > e / m`
  have hy (y : ℝ) (hy : Real.exp 1 / Fintype.card ι < y) :
      Real.log (R * ‖deriv φ 0‖) ≤ y * A := by
    have hX := tendsto_factorial_mul_div_pow_atTop ((div_lt_iff₀' hm).1 hy)
    have hlim := ((tendsto_atTop_add_const_right _ (-1) hX).const_div_atTop
      (C + C' * y)).const_add (y * A)
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hX.eventually_gt_atTop 1] with d hd
    exact hC hh hh0 hhA hhgA ((by positivity : (0 : ℝ) < _).trans hy) hd
  -- let `y → e / m`
  have hle : Real.log (R * ‖deriv φ 0‖) ≤ Real.exp 1 / Fintype.card ι * A :=
    ge_of_tendsto (((continuous_id.mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun y h ↦ hy y h : ∀ᶠ y in 𝓝[>] _, _ ≤ id y * A)
  rwa [div_mul_eq_mul_div, le_div_iff₀' hm] at hle

/-- If `m * log (r L) ≤ B r` for `0 < r < R`, and `B r` tends to a nonnegative limit `b` as `r → R`,
then `m * log (R L) ≤ b`. -/
private theorem mul_log_le_of_forall_lt {m R L b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) {B : ℝ → ℝ}
    (hB : Tendsto B (𝓝[<] R) (𝓝 b)) (h : ∀ r, 0 < r → r < R → m * Real.log (r * L) ≤ B r) :
    m * Real.log (R * L) ≤ b := by
  rcases eq_or_ne L 0 with rfl | hL
  · simpa using hb
  have hlog : Tendsto (fun r ↦ m * Real.log (r * L)) (𝓝[<] R) (𝓝 (m * Real.log (R * L))) :=
    ((((continuous_id.mul continuous_const).tendsto R).log (mul_ne_zero hR.ne' hL)).const_mul
      m).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlog hB ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr using h r hr.1 hr.2

/-- **Arithmetic rank bound with a holomorphic multiplier** (Calegari–Dimitrov–Tang, Lemma 2.0.8).
Let `p ∈ ℚ(X)` be nonconstant and regular at `0`, with expansion `pSeries`, and let `χ = X + O(X²)`
be such that `p(χ)` and every `f i (χ)` are integral. Let `φ 0 = 0`, let `p` be uniformized along
`φ` by a function `g` holomorphic on the open disc of radius `R` and continuous on the closed disc,
and let the `f i` be uniformized along `φ` by functions holomorphic on the open disc. Suppose that
the `f i` are linearly independent over `ℚ(p)`.

If `h`, holomorphic on the open disc and continuous on the closed disc, satisfies `h 0 = 1` and
`|h|, |h g| ≤ exp A` on the circle of radius `R`, then `m * log (R |φ'(0)|) ≤ e A` for
`m = card ι`. The multiplier `h` may have zeros. -/
theorem card_mul_log_mul_norm_deriv_le_exp_one_mul {p : RatFunc ℚ} (hp : ¬∃ c, p = RatFunc.C c)
    {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧} (hχ₀ : coeff 0 χ = 0)
    (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ)) {f : ι → ℚ⟦X⟧}
    (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hpg : Uniformizes φ pSeries g) {u : ι → ℂ → ℂ}
    (hu : ∀ i, DifferentiableOn ℂ (u i) (ball 0 R)) (hfu : ∀ i, Uniformizes φ (f i) (u i))
    {h : ℂ → ℂ} {A : ℝ} (hh : DiffContOnCl ℂ h (ball 0 R)) (hh0 : h 0 = 1)
    (hhA : ∀ z ∈ sphere 0 R, ‖h z‖ ≤ Real.exp A)
    (hhgA : ∀ z ∈ sphere 0 R, ‖h z * g z‖ ≤ Real.exp A) :
    Fintype.card ι * Real.log (R * ‖deriv φ 0‖) ≤ Real.exp 1 * A := by
  refine mul_log_le_of_forall_lt hR
    (mul_nonneg (Real.exp_pos 1).le (nonneg_of_norm_le_exp hR hh hh0 hhA)) tendsto_const_nhds
    fun r hr hrR ↦ ?_
  have hsub : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball hrR.le
  -- by the maximum principle, the bounds on the circle of radius `R` hold on that of radius `r`
  have hmax {k : ℂ → ℂ} (hk : DiffContOnCl ℂ k (ball 0 R))
      (hkA : ∀ z ∈ sphere 0 R, ‖k z‖ ≤ Real.exp A) (z : ℂ) (hz : z ∈ sphere 0 r) :
      ‖k z‖ ≤ Real.exp A :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hk
      (fun w hw ↦ hkA w (frontier_ball_subset_sphere hw))
      (subset_closure (sphere_subset_ball hrR hz))
  exact card_mul_log_mul_norm_deriv_le_of_diffContOnCl hp hreg hχ₀ hχ₁ hpχ hfχ hf hφ hφ0 hr
    (hg.mono hsub) hpg (fun i ↦ (hu i).diffContOnCl_ball (closedBall_subset_ball hrR)) hfu
    (hh.mono hsub) hh0 (hmax hh hhA)
    (hmax ⟨hh.differentiableOn.mul hg.differentiableOn, hh.continuousOn.mul hg.continuousOn⟩ hhgA)

/-- **Integrated arithmetic rank bound** (Calegari–Dimitrov–Tang, Theorem 2.0.1). Let `p ∈ ℚ(X)` be
nonconstant and regular at `0`, with expansion `pSeries`, and let `χ = X + O(X²)` be such that
`p(χ)` and every `f i (χ)` are integral. Let `φ 0 = 0`, let `p` be uniformized along `φ` by a
function `g` holomorphic on the open disc of radius `R` and continuous on the closed disc, and let
the `f i` be uniformized along `φ` by functions holomorphic on the open disc. If the `f i` are
linearly independent over `ℚ(p)`, then `m * log (R |φ'(0)|) ≤ e J`, where `m = card ι` and
`J = ValueDistribution.proximity g ⊤ R` is the mean of `log⁺ |g|` over the circle of radius `R`. -/
theorem card_mul_log_mul_norm_deriv_le_exp_one_mul_proximity {p : RatFunc ℚ}
    (hp : ¬∃ c, p = RatFunc.C c) {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧}
    (hχ₀ : coeff 0 χ = 0) (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ))
    {f : ι → ℚ⟦X⟧} (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hpg : Uniformizes φ pSeries g) {u : ι → ℂ → ℂ}
    (hu : ∀ i, DifferentiableOn ℂ (u i) (ball 0 R)) (hfu : ∀ i, Uniformizes φ (f i) (u i)) :
    Fintype.card ι * Real.log (R * ‖deriv φ 0‖) ≤
      Real.exp 1 * ValueDistribution.proximity g ⊤ R := by
  have hprox : ContinuousOn (ValueDistribution.proximity g ⊤) (Set.Icc 0 R) :=
    ContinuousOn.continuousOn_proximity_top
      (hg.continuousOn_ball.mono fun z hz ↦ mem_closedBall_zero_iff.2 hz.2) fun r hr ↦ hr.1
  refine mul_log_le_of_forall_lt hR
    (mul_nonneg (Real.exp_pos 1).le (ValueDistribution.proximity_nonneg R))
    (((hprox R (Set.right_mem_Icc.2 hR.le)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hR))).const_mul _) fun r hr hrR ↦ ?_
  have hgr : AnalyticOnNhd ℂ g (closedBall 0 r) :=
    (hg.differentiableOn.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hrR)
  -- choose a multiplier for which `A` exceeds the mean over the circle of radius `r` by `ε / e`
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨h, hh, hh0, hhle⟩ :=
    hgr.exists_log_norm_le_proximity_add (div_pos hε (Real.exp_pos 1))
  refine (card_mul_log_mul_norm_deriv_le_exp_one_mul hp hreg hχ₀ hχ₁ hpχ hfχ hf hφ hφ0 hr
    (hgr.differentiableOn.diffContOnCl_ball subset_rfl) hpg
    (fun i ↦ (hu i).mono (ball_subset_ball hrR.le)) hfu
    (hh.differentiableOn.diffContOnCl_ball subset_rfl) hh0
    (fun z hz ↦ (Real.le_exp_log _).trans
      (Real.exp_le_exp.2 (hhle z (sphere_subset_closedBall hz)).1))
    fun z hz ↦ (Real.le_exp_log _).trans
      (Real.exp_le_exp.2 (hhle z (sphere_subset_closedBall hz)).2)).trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ (Real.exp_pos 1).ne']

/-- **Integrated arithmetic rank bound**, as a bound on the number of independent series: under the
hypotheses of `TauCeti.card_mul_log_mul_norm_deriv_le_exp_one_mul_proximity`, if `1 < R |φ'(0)|`,
then at most `e J / log (R |φ'(0)|)` series `f i` are linearly independent over `ℚ(p)`, where `J` is
the mean of `log⁺ |g|` over the circle of radius `R`. This bound does not depend on the `f i`. -/
theorem card_le_exp_one_mul_proximity_div_log {p : RatFunc ℚ}
    (hp : ¬∃ c, p = RatFunc.C c) {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧}
    (hχ₀ : coeff 0 χ = 0) (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ))
    {f : ι → ℚ⟦X⟧} (hfχ : ∀ i, IntegralSeries ℤ ((f i).subst χ))
    (hf : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) {R : ℝ} (hRφ : 1 < R * ‖deriv φ 0‖) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hpg : Uniformizes φ pSeries g) {u : ι → ℂ → ℂ}
    (hu : ∀ i, DifferentiableOn ℂ (u i) (ball 0 R)) (hfu : ∀ i, Uniformizes φ (f i) (u i)) :
    (Fintype.card ι : ℝ) ≤
      Real.exp 1 * ValueDistribution.proximity g ⊤ R / Real.log (R * ‖deriv φ 0‖) :=
  (le_div_iff₀ (Real.log_pos hRφ)).2 <|
    card_mul_log_mul_norm_deriv_le_exp_one_mul_proximity hp hreg hχ₀ hχ₁ hpχ hfχ hf hφ hφ0
      (pos_of_mul_pos_left (zero_lt_one.trans hRφ) (norm_nonneg _)) hg hpg hu hfu

end TauCeti
