/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.EnergyForm.Garding

/-!
# The energy form under a small drift, and splitting off the mass term

Facts about the energy form `TauCeti.PDE.energyFormH1` of
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`, used to treat the drift and the mass term separately.

* `TauCeti.PDE.energyFormH1_eq_energyFormH1_zero_add_setIntegral`: with bounded coefficients,
  `a_{b,c}(u, v) = a_{b,0}(u, v) + ∫_Ω c u v`, so the mass term can be moved to the right-hand
  side of an equation: `TauCeti.PDE.forall_energyFormH1_eq_add_setIntegral_iff_zero_mass` is this
  equivalence of weak equations.
* `TauCeti.PDE.energyFormH1_add_const_left_eq_add_setIntegral`: consequently, on a domain of
  finite measure, `a_{b,c}(u + δ, v) = a_{b,c}(u, v) + ∫_Ω c δ v` for every constant `δ`.
* `TauCeti.PDE.energyFormH1_add_const_left_eq_of_ae_mul_eq`: the shift can instead be absorbed
  into the mass coefficient, `a_{b,c'}(u + δ, v) = a_{b,c}(u, v)` when `c' (u + δ) = c u`.
* `TauCeti.PDE.exists_forall_energyFormH1_add_const_eq_zero`: in particular, a weak solution
  `u ≥ -T` of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` shifted by `δ ≥ 2T` is a weak solution with a mass
  coefficient `c'`, `|c'| ≤ |c|`.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sq_le_energyFormH1_self_of_small_drift`:
  Gårding's inequality absorbs a drift that is small against the gradient,
  `2β ‖u‖_{L²} ≤ λ ‖∇u‖_{L²}`, giving `(λ/4) ‖∇u‖²_{L²} ≤ a(u, u)`. On `H¹₀` of a ball of radius
  `ρ` this holds when `2βρ ≤ λ`, by the Poincaré inequality
  `TauCeti.W1p.norm_value_le_mul_norm_gradient_of_eq_ball`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma : ℝ}

/-- **Splitting off the mass term.** With an essentially bounded energy density for the principal
and drift coefficients and a bounded mass coefficient `c`, the energy form of
`-∂ᵢ(aⁱʲ ∂ⱼ·) + bⁱ ∂ᵢ + c` is that of `-∂ᵢ(aⁱʲ ∂ⱼ·) + bⁱ ∂ᵢ` plus the `L²` pairing of `c u` with
`v`:

`a_{b,c}(u, v) = a_{b,0}(u, v) + ∫_Ω c u v`. -/
theorem energyFormH1_eq_energyFormH1_zero_add_setIntegral {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v =
      energyFormH1 a b 0 u v + ∫ x in Omega, c x * W1p.value u x * W1p.value v x ∂mu := by
  have hC : MemLp (fun x => c x * W1p.value u x) 2 (mu.restrict Omega) :=
    hc.fun_mul (Lp.memLp _)
  have hCv : Integrable (fun x => c x * W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    hC.integrable_mul (Lp.memLp _)
  rw [energyFormH1_def, energyFormH1_def,
    ← integral_add (integrable_energyIntegrand_jetField (c := 0) hab u v) hCv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply]
  ring

/-- **The mass term as a datum.** With an essentially bounded energy density for the principal and
drift coefficients and a bounded mass coefficient `c`, a function `u ∈ H¹(Ω)` satisfies the weak
equation of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` with the right-hand side `ℓ(v) + ∫_Ω f v` if and only if
it satisfies that of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu` with the right-hand side `ℓ(v) + ∫_Ω (f - c u) v`. Here
`ℓ` is any function on `H¹₀(Ω)`, and `f` only has to have integrable products with the functions of
`H¹₀(Ω)`. -/
theorem forall_energyFormH1_eq_add_setIntegral_iff_zero_mass
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) {f : EuclideanSpace ℝ ι → ℝ} {ℓ : W1p0 mu Omega 2 → ℝ}
    (u : W1p mu Omega 2)
    (hf : ∀ v : W1p0 mu Omega 2,
      Integrable (fun x => f x * W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega)) :
    (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ℓ v + ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ↔
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b 0 u (v : W1p mu Omega 2) =
        ℓ v + ∫ x in Omega, (f x - c x * W1p.value u x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu := by
  refine forall_congr' fun v => ?_
  have hC : MemLp (fun x => c x * W1p.value u x) 2 (mu.restrict Omega) :=
    hc.fun_mul (Lp.memLp _)
  have hcv : Integrable (fun x => c x * W1p.value u x * W1p.value (v : W1p mu Omega 2) x)
      (mu.restrict Omega) := hC.integrable_mul (Lp.memLp _)
  simp_rw [sub_mul]
  rw [integral_sub (hf v) hcv, energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc,
    ← add_sub_assoc, eq_sub_iff_add_eq]

/-- **Shifting by a constant in the presence of a mass term.** On a domain of finite measure, with
an essentially bounded energy density for the principal and drift coefficients and a bounded mass
coefficient `c`, adding a constant `δ` to the left argument of the energy form adds the pairing of
`c δ` with the right argument:

`a_{b,c}(u + δ, v) = a_{b,c}(u, v) + ∫_Ω c δ v`.

Without a mass term this is `TauCeti.PDE.energyFormH1_add_const_left`. -/
theorem energyFormH1_add_const_left_eq_add_setIntegral [IsFiniteMeasure (mu.restrict Omega)]
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u v : W1p mu Omega 2) (δ : ℝ) :
    energyFormH1 a b c (u + W1p.const δ) v =
      energyFormH1 a b c u v + ∫ x in Omega, c x * δ * W1p.value v x ∂mu := by
  have hint : ∀ w : W1p mu Omega 2,
      Integrable (fun x => c x * W1p.value w x * W1p.value v x) (mu.restrict Omega) :=
    fun w => by
      have hC : MemLp (fun x => c x * W1p.value w x) 2 (mu.restrict Omega) :=
        hc.fun_mul (Lp.memLp _)
      exact hC.integrable_mul (Lp.memLp _)
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc (u + W1p.const δ),
    energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc u, energyFormH1_add_const_left,
    add_assoc, ← integral_add (hint u) ((hint (W1p.const δ)).congr ?_)]
  · refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [W1p.value_add_const_ae u δ] with x hx
    rw [hx]
    ring
  · filter_upwards [W1p.value_const_ae (mu := mu) (Omega := Omega) (p := 2) δ] with x hx
    rw [hx]

/-- **Absorbing a constant shift into the mass coefficient.** On a domain of finite measure, if
the mass coefficients `c` and `c'` satisfy `c' (u + δ) = c u` almost everywhere on `Ω`, then the
energy forms agree:

`a_{b,c'}(u + δ, v) = a_{b,c}(u, v)`.

So if `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` weakly, then `u + δ` solves the equation with
the mass coefficient `c'`, for instance `c' = c u / (u + δ)` where `u + δ` does not vanish. -/
theorem energyFormH1_add_const_left_eq_of_ae_mul_eq [IsFiniteMeasure (mu.restrict Omega)]
    {c' : EuclideanSpace ℝ ι → ℝ} (u v : W1p mu Omega 2) {δ : ℝ}
    (h : ∀ᵐ x ∂mu.restrict Omega, c' x * (W1p.value u x + δ) = c x * W1p.value u x) :
    energyFormH1 a b c' (u + W1p.const δ) v = energyFormH1 a b c u v := by
  rw [energyFormH1_def, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_add_const_ae u δ, h] with x hx hc
  simp only [energyIntegrand_apply, jetField_apply, W1p.gradient_add_const, massForm_apply, hx,
    hc]

/-- **A shifted solution with an adjusted mass coefficient.** On a domain of finite measure, let
`u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` weakly with `u ≥ -T` almost everywhere,
`T ≥ 0`, and let `δ ≥ 2T`. Then `u + δ` solves the same equation with a measurable mass
coefficient `c'`, `|c'| ≤ |c|`, namely `c' = c u / (u + δ)` where `u ≥ -T`
(`TauCeti.PDE.energyFormH1_add_const_left_eq_of_ae_mul_eq`). -/
theorem exists_forall_energyFormH1_add_const_eq_zero [IsFiniteMeasure (mu.restrict Omega)]
    (hc : AEStronglyMeasurable c (mu.restrict Omega)) {u : W1p mu Omega 2} {T δ : ℝ}
    (hT : 0 ≤ T) (hδ : 2 * T ≤ δ)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0)
    (hlow : ∀ᵐ x ∂mu.restrict Omega, -T ≤ W1p.value u x) :
    ∃ c' : EuclideanSpace ℝ ι → ℝ, AEStronglyMeasurable c' (mu.restrict Omega) ∧
      (∀ x, ‖c' x‖ ≤ ‖c x‖) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a b c' (u + W1p.const δ) (v : W1p mu Omega 2) = 0 := by
  set m : EuclideanSpace ℝ ι → ℝ := fun x => max (W1p.value u x) (-T)
  have hm : AEMeasurable m (mu.restrict Omega) :=
    (Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.max aemeasurable_const
  refine ⟨fun x => c x * (m x / (m x + δ)),
    hc.mul (hm.div (hm.add_const _)).aestronglyMeasurable, fun x => ?_, fun v => ?_⟩
  · -- `|m| ≤ m + δ` since `m ≥ -T` and `δ ≥ 2T`.
    have hmx : -T ≤ m x := le_max_right _ _
    rw [norm_mul, Real.norm_eq_abs (m x / _), abs_div,
      abs_of_nonneg (by linarith : 0 ≤ m x + δ)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith))
  rw [energyFormH1_add_const_left_eq_of_ae_mul_eq u _ ?_, hu v]
  filter_upwards [hlow] with x hx
  have hmx : m x = W1p.value u x := max_eq_left hx
  rw [hmx]
  rcases eq_or_ne (W1p.value u x + δ) 0 with h0 | h0
  · -- Then `u = -δ ≥ -T` and `δ ≥ 2T ≥ 0`, so `u = 0`.
    have : W1p.value u x = 0 := by linarith
    simp [this]
  · field_simp

namespace UniformlyEllipticOn

variable [DecidableEq ι]

/-- **Coercivity under a small drift.** Let `a` be uniformly elliptic on `Ω` with constants
`λ, Λ`, let the drift satisfy `‖b‖ ≤ β`, and let the mass coefficient satisfy `0 ≤ c ≤ γ` on `Ω`.
If the drift is small against the gradient of `u`, `2β ‖u‖_{L²} ≤ λ ‖∇u‖_{L²}`, then Gårding's
inequality absorbs the drift term:

`(λ/4) ‖∇u‖²_{L²} ≤ a(u, u)`.

On `H¹₀(Ω)` the smallness holds when `2βP ≤ λ` for a Poincaré constant `P` of `Ω`, for instance
when `2βρ ≤ λ` on a ball of radius `ρ`. -/
theorem mul_norm_gradient_sq_le_energyFormH1_self_of_small_drift
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : 2 * beta * ‖W1p.value u‖ ≤ lam * ‖W1p.gradient u‖) :
    lam / 4 * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have hlam := h.pos
  -- Gårding's inequality with the drift bound `max β 0`, which is nonnegative.
  have hg := garding_energyFormH1_self h ha hb hc
    (fun x hx => (hb_bound x hx).trans (le_max_left beta 0)) hc_bound hc_nonneg u
  have hsmall : 2 * max beta 0 * ‖W1p.value u‖ ≤ lam * ‖W1p.gradient u‖ := by
    rcases le_total beta 0 with hβ | hβ
    · rw [max_eq_right hβ, mul_zero, zero_mul]
      positivity
    · rwa [max_eq_left hβ]
  -- `β²‖u‖² ≤ (λ²/4)‖∇u‖²`, so the drift defect is at most `(λ/8)‖∇u‖²`.
  have hsq := mul_self_le_mul_self (by positivity) hsmall
  have hdefect : max beta 0 ^ 2 / (2 * lam) * ‖W1p.value u‖ ^ 2 ≤
      lam / 8 * ‖W1p.gradient u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [sq_nonneg ‖W1p.gradient u‖]

end UniformlyEllipticOn

end PDE

end TauCeti
