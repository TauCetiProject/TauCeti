/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth expiry tapers of program-trader hedging demand

In the feedback model of Sircar and Papanicolaou, program traders hold `ρᵢ` delta hedges of
claims `i` with prices `Cᵢ(x, t)` at spot `x` and time `t`. A hedge that is switched off abruptly
at the maturity `Tᵢ` of its claim makes the program-trader demand, and through market clearing the
asset price, jump at `Tᵢ`. Here each hedge is instead tapered off smoothly over
`[Tᵢ - εᵢ, Tᵢ]` by the weight

`wᵢ(t) = θ((Tᵢ - t) / εᵢ) = 1 - θ((t - (Tᵢ - εᵢ)) / εᵢ)`

(`TauCeti.Finance.expiryTaper`, `TauCeti.Finance.expiryTaper_eq_one_sub`), where `θ` is the smooth
transition `Real.smoothTransition`, `θ(s) = e^(-1/s) / (e^(-1/s) + e^(-1/(1 - s)))` on `(0, 1)`,
equal to `0` for `s ≤ 0` and to `1` for `s ≥ 1`. The program-trader demand is then

`𝓗(x, t) = ∑ᵢ ρᵢ wᵢ(t) ∂ₓCᵢ(x, t)`

(`TauCeti.Finance.taperedHedgeDemand`), specified on the whole time line, before, during and after
every maturity. For `εᵢ > 0`:

* `wᵢ` is smooth, takes values in `[0, 1]` and is nonincreasing; it equals `1` exactly on
  `t ≤ Tᵢ - εᵢ` and `0` exactly on `t ≥ Tᵢ` (`TauCeti.Finance.expiryTaper_eq_one_iff`,
  `TauCeti.Finance.expiryTaper_eq_zero_iff`);
* every derivative of `wᵢ` of positive order vanishes outside `(Tᵢ - εᵢ, Tᵢ)`, in particular at
  both joins `Tᵢ - εᵢ` and `Tᵢ` (`TauCeti.Finance.iteratedDeriv_expiryTaper_of_notMem_Ioo`);
* at the midpoint `Tᵢ - εᵢ / 2` the weight is `1 / 2` and its derivative is `-2 / εᵢ`
  (`TauCeti.Finance.expiryTaper_sub_half`, `TauCeti.Finance.deriv_expiryTaper_sub_half`);
* `wᵢ(t)` vanishes faster than every power of `Tᵢ - t`
  (`TauCeti.Finance.exists_expiryTaper_le_mul_abs_pow`), so a tapered hedge has zero terminal
  trace even when the hedge ratio blows up polynomially at maturity, uniformly over the spot
  (`TauCeti.Finance.tendstoUniformly_expiryTaper_mul`).

For the demand, settled claims drop out of the sum
(`TauCeti.Finance.taperedHedgeDemand_eq_sum_filter`), the demand is untapered before every
taper starts and zero after every maturity. Its spot derivative `𝓗ₓ = ∑ᵢ ρᵢ wᵢ Cᵢ,ₓₓ`, which
enters the clearing margin `1 - 𝓗 - x 𝓗ₓ`, is
`TauCeti.Finance.hasDerivAt_taperedHedgeDemand_spot`. Its time derivative, which enters the drift
of the clearing price, includes the weight derivatives:
`𝓗ₜ = ∑ᵢ ρᵢ (wᵢ' ∂ₓCᵢ + wᵢ ∂ₜ∂ₓCᵢ)` (`TauCeti.Finance.hasDerivAt_taperedHedgeDemand_time`).

The taper only changes the demand; the terminal cash flow `hᵢ(X_{Tᵢ})` of each claim is not
tapered.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §2.6.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology Nat

namespace TauCeti.Finance

section Taper

variable {T ε t : ℝ}

/-- The smooth expiry taper `w(t) = θ((T - t) / ε)` of a hedge whose claim matures at `T`, where
`θ` is `Real.smoothTransition`. For `ε > 0` it switches the hedge off over `[T - ε, T]`: it equals
`1` up to `T - ε` and `0` from `T` on. For `ε ≠ 0` it is `1 - θ((t - (T - ε)) / ε)`
(`expiryTaper_eq_one_sub`). -/
def expiryTaper (T ε t : ℝ) : ℝ :=
  smoothTransition ((T - t) / ε)

/-- Unfold the expiry taper. -/
theorem expiryTaper_def (T ε t : ℝ) : expiryTaper T ε t = smoothTransition ((T - t) / ε) :=
  (rfl)

/-- The expiry taper is one minus the smooth transition started at `T - ε`. -/
theorem expiryTaper_eq_one_sub (hε : ε ≠ 0) :
    expiryTaper T ε t = 1 - smoothTransition ((t - (T - ε)) / ε) := by
  rw [expiryTaper_def, ← smoothTransition.one_sub]
  congr 1
  field_simp
  ring

/-- The expiry taper is nonnegative. -/
theorem expiryTaper_nonneg (T ε t : ℝ) : 0 ≤ expiryTaper T ε t :=
  smoothTransition.nonneg _

/-- The expiry taper is at most one. -/
theorem expiryTaper_le_one (T ε t : ℝ) : expiryTaper T ε t ≤ 1 :=
  smoothTransition.le_one _

/-- The expiry taper is smooth. -/
theorem contDiff_expiryTaper {n : ℕ∞} (T ε : ℝ) : ContDiff ℝ n (expiryTaper T ε) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

/-- The expiry taper is nonincreasing in time. -/
theorem antitone_expiryTaper (T : ℝ) (hε : 0 ≤ ε) : Antitone (expiryTaper T ε) :=
  fun _ _ h ↦ smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε)

/-- The expiry taper equals one exactly up to the start `T - ε` of the taper. -/
theorem expiryTaper_eq_one_iff (hε : 0 < ε) : expiryTaper T ε t = 1 ↔ t ≤ T - ε := by
  rw [expiryTaper_def, smoothTransition.eq_one_iff_one_le, one_le_div hε]
  constructor <;> intro h <;> linarith

/-- The expiry taper vanishes exactly from the maturity `T` on. -/
theorem expiryTaper_eq_zero_iff (hε : 0 < ε) : expiryTaper T ε t = 0 ↔ T ≤ t := by
  rw [expiryTaper_def, smoothTransition.zero_iff_nonpos, div_le_iff₀ hε, zero_mul, sub_nonpos]

/-- The expiry taper equals one up to the start `T - ε` of the taper. -/
theorem expiryTaper_of_le_sub (hε : 0 < ε) (ht : t ≤ T - ε) : expiryTaper T ε t = 1 :=
  (expiryTaper_eq_one_iff hε).2 ht

/-- The expiry taper vanishes from the maturity `T` on. -/
theorem expiryTaper_of_le (hε : 0 ≤ ε) (ht : T ≤ t) : expiryTaper T ε t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε)

/-- The expiry taper is positive before the maturity. -/
theorem expiryTaper_pos (hε : 0 < ε) (ht : t < T) : 0 < expiryTaper T ε t :=
  smoothTransition.pos_of_pos (div_pos (by linarith) hε)

/-- The expiry taper is less than one after the start `T - ε` of the taper. -/
theorem expiryTaper_lt_one (hε : 0 ≤ ε) (ht : T - ε < t) : expiryTaper T ε t < 1 := by
  rcases hε.eq_or_lt with rfl | hε
  · simp [expiryTaper_def]
  exact smoothTransition.lt_one_of_lt_one ((div_lt_one hε).2 (by linarith))

/-- The expiry taper is `1 / 2` at the midpoint `T - ε / 2` of the taper. -/
theorem expiryTaper_sub_half (hε : ε ≠ 0) : expiryTaper T ε (T - ε / 2) = 1 / 2 := by
  have h := smoothTransition.one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [expiryTaper_def, show (T - (T - ε / 2)) / ε = 1 / 2 by field_simp; ring]
  linarith

/-- The derivative of the expiry taper at `t` is `-θ'((T - t) / ε) / ε`. -/
theorem hasDerivAt_expiryTaper (T ε t : ℝ) :
    HasDerivAt (expiryTaper T ε) (-(deriv smoothTransition ((T - t) / ε) / ε)) t := by
  have h : HasDerivAt (fun y ↦ (T - y) / ε) (-1 / ε) t :=
    ((hasDerivAt_id' t).const_sub T).div_const ε
  rw [show -(deriv smoothTransition ((T - t) / ε) / ε) =
    deriv smoothTransition ((T - t) / ε) * (-1 / ε) by ring]
  exact h.smoothTransition

/-- The derivative of the expiry taper at `t` is `-θ'((T - t) / ε) / ε`. -/
theorem deriv_expiryTaper (T ε t : ℝ) :
    deriv (expiryTaper T ε) t = -(deriv smoothTransition ((T - t) / ε) / ε) :=
  (hasDerivAt_expiryTaper T ε t).deriv

/-- The derivative of the expiry taper is nonpositive. -/
theorem deriv_expiryTaper_nonpos (T : ℝ) (hε : 0 ≤ ε) (t : ℝ) : deriv (expiryTaper T ε) t ≤ 0 :=
  (antitone_expiryTaper T hε).deriv_nonpos

/-- The derivative of the expiry taper is `-2 / ε` at the midpoint `T - ε / 2` of the taper. -/
theorem deriv_expiryTaper_sub_half : deriv (expiryTaper T ε) (T - ε / 2) = -2 / ε := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [deriv_expiryTaper]
  -- The smooth transition `f x / (f x + f (1 - x))`, `f = expNegInvGlue`, has slope `2` at `1 / 2`.
  have ha : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  have hf := expNegInvGlue.hasDerivAt (1 / 2)
  have hg := (expNegInvGlue.hasDerivAt (1 - 1 / 2)).comp (1 / 2)
    ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1)
  -- `smoothTransition` unfolds to the quotient `f x / (f x + f (1 - x))`.
  have hθ : HasDerivAt smoothTransition _ (1 / 2) :=
    hf.fun_div (hf.add hg) (smoothTransition.pos_denom _).ne'
  rw [deriv_expiryTaper, show (T - (T - ε / 2)) / ε = 1 / 2 by field_simp; ring, hθ.deriv]
  norm_num
  field_simp
  ring

/-- Every derivative of positive order of the expiry taper vanishes outside `(T - ε, T)`, in
particular at both ends `T - ε` and `T` of the taper. -/
theorem iteratedDeriv_expiryTaper_of_notMem_Ioo (hε : 0 ≤ ε) {n : ℕ} (hn : n ≠ 0)
    (ht : t ∉ Ioo (T - ε) T) : iteratedDeriv n (expiryTaper T ε) t = 0 := by
  -- The iterated derivative is continuous and vanishes on every open set where the taper is
  -- constant, hence on its closure.
  have key (s : Set ℝ) (c : ℝ) (hs : IsOpen s) (hc : EqOn (expiryTaper T ε) (fun _ ↦ c) s) :
      ∀ x ∈ closure s, iteratedDeriv n (expiryTaper T ε) x = 0 := by
    have h0 : EqOn (iteratedDeriv n (expiryTaper T ε)) (fun _ ↦ 0) s := fun y hy ↦ by
      rw [hc.iteratedDeriv_of_isOpen hs n hy, iteratedDeriv_const]
      simp [hn]
    exact h0.of_subset_closure
      (((contDiff_expiryTaper (n := ⊤) T ε).continuous_iteratedDeriv n
        (by exact_mod_cast le_top)).continuousOn)
      continuousOn_const subset_closure subset_rfl
  rcases hε.eq_or_lt with rfl | hε
  · exact key univ 0 isOpen_univ (fun y _ ↦ by simp [expiryTaper_def]) t (by simp)
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · exact key (Iio (T - ε)) 1 isOpen_Iio (fun y hy ↦ expiryTaper_of_le_sub hε (le_of_lt hy)) t
      (by rwa [closure_Iio])
  · exact key (Ioi T) 0 isOpen_Ioi (fun y hy ↦ expiryTaper_of_le hε.le (le_of_lt hy)) t
      (by rwa [closure_Ioi])

/-- The expiry taper vanishes at the maturity `T` faster than every power of `T - t`. -/
theorem exists_expiryTaper_le_mul_abs_pow (T ε : ℝ) (n : ℕ) :
    ∃ C, ∀ t, expiryTaper T ε t ≤ C * |T - t| ^ n := by
  -- First bound the smooth transition itself: `θ x ≤ C₀ |x| ^ n`.
  set C₀ : ℝ := n ! * exp 2 + 2 ^ n
  have hθ (x : ℝ) : smoothTransition x ≤ C₀ * |x| ^ n := by
    rcases le_or_gt x 0 with hx | hx
    · rw [smoothTransition.zero_of_nonpos hx]
      positivity
    rw [abs_of_pos hx]
    rcases le_or_gt x (1 / 2) with hx2 | hx2
    · -- Near zero, `θ x ≤ e^(-1/x) / e^(-2)` and `e^(-1/x) ≤ n! xⁿ`.
      have h2 : exp (-2) ≤ expNegInvGlue (1 - x) := by
        have : expNegInvGlue (1 / 2) = exp (-2) := by
          norm_num [expNegInvGlue]
        exact this ▸ expNegInvGlue.monotone (by linarith)
      have hx' : expNegInvGlue x ≤ n ! * x ^ n := by
        simp only [expNegInvGlue, hx.not_ge, ↓reduceIte, exp_neg]
        have hpos : 0 < x⁻¹ ^ n / n ! := by positivity
        calc (exp x⁻¹)⁻¹ ≤ (x⁻¹ ^ n / n !)⁻¹ :=
              inv_anti₀ hpos (pow_div_factorial_le_exp (x := x⁻¹) (inv_nonneg.2 hx.le) n)
          _ = n ! * x ^ n := by rw [inv_div, inv_pow, div_inv_eq_mul]
      calc smoothTransition x = expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) :=
            (rfl)
        _ ≤ expNegInvGlue x / exp (-2) := div_le_div_of_nonneg_left (expNegInvGlue.nonneg _)
            (exp_pos _) (h2.trans (le_add_of_nonneg_left (expNegInvGlue.nonneg _)))
        _ ≤ n ! * x ^ n / exp (-2) := by gcongr
        _ = n ! * exp 2 * x ^ n := by rw [exp_neg, div_inv_eq_mul]; ring
        _ ≤ C₀ * x ^ n := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · calc smoothTransition x ≤ 1 := smoothTransition.le_one x
        _ ≤ (2 * x) ^ n := one_le_pow₀ (by linarith)
        _ = 2 ^ n * x ^ n := mul_pow _ _ _
        _ ≤ C₀ * x ^ n := by gcongr; exact le_add_of_nonneg_left (by positivity)
  refine ⟨C₀ / |ε| ^ n, fun t ↦ ?_⟩
  calc expiryTaper T ε t ≤ C₀ * |(T - t) / ε| ^ n := hθ _
    _ = C₀ / |ε| ^ n * |T - t| ^ n := by rw [abs_div, div_pow]; ring

/-- **Zero terminal trace of a tapered hedge.** If `g x t` grows at most like a power of
`1 / (T - t)` as `t ↑ T`, uniformly in `x`, then the tapered quantity `w(t) g x t` tends to zero
as `t → T`, uniformly in `x`. -/
theorem tendstoUniformly_expiryTaper_mul {X : Type*} (hε : 0 ≤ ε) {g : X → ℝ → ℝ} {M : ℝ}
    {m : ℕ} (hg : ∀ᶠ t in 𝓝[<] T, ∀ x, |g x t| ≤ M / (T - t) ^ m) :
    TendstoUniformly (fun t x ↦ expiryTaper T ε t * g x t) 0 (𝓝 T) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨C, hC⟩ := exists_expiryTaper_le_mul_abs_pow T ε (m + 1)
  have hlim : Tendsto (fun t ↦ C * |M| * |T - t|) (𝓝 T) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ C * |M| * |T - t| := by fun_prop
    simpa using this.tendsto T
  rw [← nhdsLT_sup_nhdsGE, eventually_sup]
  constructor
  · filter_upwards [hg, nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds hδ)),
      self_mem_nhdsWithin] with t hgt hsmall htT x
    have hTt : 0 < T - t := sub_pos.2 htT
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (expiryTaper_nonneg T ε t)]
    calc expiryTaper T ε t * |g x t| ≤ C * |T - t| ^ (m + 1) * (|M| / (T - t) ^ m) :=
          mul_le_mul (hC t) ((hgt x).trans (by gcongr; exact le_abs_self M)) (abs_nonneg _)
            ((expiryTaper_nonneg T ε t).trans (hC t))
      _ = C * |M| * |T - t| := by
          rw [abs_of_pos hTt, pow_succ]
          field_simp
      _ < δ := hsmall
  · filter_upwards [self_mem_nhdsWithin] with t ht x
    simp [expiryTaper_of_le hε ht, hδ]

/-- **Zero terminal trace of a tapered hedge**, pointwise: if `g t` grows at most like a power of
`1 / (T - t)` as `t ↑ T`, then `w(t) g t` tends to zero as `t → T`. -/
theorem tendsto_expiryTaper_mul (hε : 0 ≤ ε) {g : ℝ → ℝ} {M : ℝ} {m : ℕ}
    (hg : ∀ᶠ t in 𝓝[<] T, |g t| ≤ M / (T - t) ^ m) :
    Tendsto (fun t ↦ expiryTaper T ε t * g t) (𝓝 T) (𝓝 0) :=
  (tendstoUniformly_expiryTaper_mul (X := Unit) (g := fun _ ↦ g) hε
    (hg.mono fun _ h _ ↦ h)).tendsto_at ()

end Taper

section Demand

variable {ι : Type*} [Fintype ι] (ρ T ε : ι → ℝ) (C : ι → ℝ → ℝ → ℝ)

/-- The program-trader demand `𝓗(x, t) = ∑ᵢ ρᵢ wᵢ(t) ∂ₓCᵢ(x, t)` at spot `x` and time `t` of
traders holding `ρᵢ` delta hedges of claims `i` with prices `Cᵢ(x, t)`, each hedge tapered off by
the expiry taper `wᵢ = expiryTaper (T i) (ε i)` over `[Tᵢ - εᵢ, Tᵢ]`. -/
def taperedHedgeDemand (x t : ℝ) : ℝ :=
  ∑ i, ρ i * expiryTaper (T i) (ε i) t * deriv (fun y ↦ C i y t) x

/-- Unfold the tapered hedging demand. -/
theorem taperedHedgeDemand_def (x t : ℝ) :
    taperedHedgeDemand ρ T ε C x t =
      ∑ i, ρ i * expiryTaper (T i) (ε i) t * deriv (fun y ↦ C i y t) x :=
  (rfl)

variable {ρ T ε C}

/-- Only the claims that have not yet matured contribute to the tapered hedging demand. -/
theorem taperedHedgeDemand_eq_sum_filter (hε : ∀ i, 0 ≤ ε i) (x t : ℝ) :
    taperedHedgeDemand ρ T ε C x t =
      ∑ i with t < T i, ρ i * expiryTaper (T i) (ε i) t * deriv (fun y ↦ C i y t) x := by
  rw [taperedHedgeDemand_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [expiryTaper_of_le (hε i) (not_lt.1 h), mul_zero, zero_mul]

/-- After every maturity the tapered hedging demand vanishes. -/
theorem taperedHedgeDemand_of_forall_le (hε : ∀ i, 0 ≤ ε i) {t : ℝ} (ht : ∀ i, T i ≤ t)
    (x : ℝ) : taperedHedgeDemand ρ T ε C x t = 0 := by
  simp [taperedHedgeDemand_def, expiryTaper_of_le (hε _) (ht _)]

/-- Before every taper starts the tapered hedging demand is the untapered delta-hedging demand
`∑ᵢ ρᵢ ∂ₓCᵢ`. -/
theorem taperedHedgeDemand_of_forall_le_sub (hε : ∀ i, 0 < ε i) {t : ℝ}
    (ht : ∀ i, t ≤ T i - ε i) (x : ℝ) :
    taperedHedgeDemand ρ T ε C x t = ∑ i, ρ i * deriv (fun y ↦ C i y t) x := by
  simp [taperedHedgeDemand_def, expiryTaper_of_le_sub (hε _) (ht _)]

/-- The spot derivative of the tapered hedging demand is the tapered gamma sum
`𝓗ₓ = ∑ᵢ ρᵢ wᵢ(t) Γᵢ`, where `Γᵢ` is the spot derivative of the delta of claim `i`. -/
theorem hasDerivAt_taperedHedgeDemand_spot {Γ : ι → ℝ} {x t : ℝ}
    (hC : ∀ i, HasDerivAt (fun y ↦ deriv (fun z ↦ C i z t) y) (Γ i) x) :
    HasDerivAt (fun y ↦ taperedHedgeDemand ρ T ε C y t)
      (∑ i, ρ i * expiryTaper (T i) (ε i) t * Γ i) x := by
  simp only [taperedHedgeDemand_def]
  exact HasDerivAt.fun_sum fun i _ ↦ (hC i).const_mul _

/-- The time derivative of the tapered hedging demand includes the derivatives of the expiry
tapers: `𝓗ₜ = ∑ᵢ ρᵢ (wᵢ'(t) ∂ₓCᵢ + wᵢ(t) cᵢ)`, where `cᵢ` is the time derivative of the delta of
claim `i`. -/
theorem hasDerivAt_taperedHedgeDemand_time {c : ι → ℝ} {x t : ℝ}
    (hC : ∀ i, HasDerivAt (fun τ ↦ deriv (fun y ↦ C i y τ) x) (c i) t) :
    HasDerivAt (fun τ ↦ taperedHedgeDemand ρ T ε C x τ)
      (∑ i, ρ i * (deriv (expiryTaper (T i) (ε i)) t * deriv (fun y ↦ C i y t) x +
        expiryTaper (T i) (ε i) t * c i)) t := by
  simp only [taperedHedgeDemand_def]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  convert ((hasDerivAt_expiryTaper (T i) (ε i) t).const_mul (ρ i)).mul (hC i) using 1
  rw [deriv_expiryTaper]
  ring

end Demand

end TauCeti.Finance
