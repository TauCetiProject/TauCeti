/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Harnack
public import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Restrict.Chain

/-!
# The weak Harnack inequality and the Harnack inequality with a right-hand side

Let `a` be measurable and uniformly elliptic on `Ω ⊆ ℝⁿ`, `n ≥ 1`, with constants `0 < λ ≤ Λ`,
let `b` be measurable with `‖b‖ ≤ β` and let `c` be measurable with `0 ≤ c ≤ γ` on `Ω`. Moser's
Harnack inequalities for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`
(`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder`,
`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder`) extend to the equation with a right-hand
side `f + ∂ᵢFⁱ`, with a scalar datum `f ∈ Lʳ`, `r > 1` and `r > n/2`, and a vector datum
`F ∈ L^q`, `q > 2` and `q > n`. The data enter through the quantity

`k(R) = (R^(2 - n/r) ‖f‖_{Lʳ} + R^(1 - n/q) ‖F‖_{L^q})/λ`,

with the norms taken on the ball where the equation is used; `k(R)` scales like `u`. The mass
term `c u` and the data are treated as in Gilbarg–Trudinger, Theorems 8.17–8.20, but with the sign
condition `c ≥ 0`, under which the Dirichlet problem on a small ball is solvable with a bound.

* The **weak Harnack inequality**: if `u ∈ H¹(Ω)` is a weak supersolution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every
  nonnegative `v ∈ H¹₀(Ω)`, and `u ≥ 0` on `B(x₀, 2R) ⊆ Ω`, then for every exponent `s > 0`
  with `(n - 2) s < n`,

  `(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + k(R))` for almost every `x ∈ B(x₀, R)`

  (`exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence`),
  for every drift with `βR ≤ σλ` and `γR² ≤ σλ`, with the data norms taken on `B(x₀, 2R)`.
  Applied at the radius `2R`, it gives Gilbarg–Trudinger's Theorem 8.18 on `B(x₀, 4R) ⊆ Ω`.
* The **Harnack inequality**: if `u ∈ H¹(Ω)` is a weak solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` and `u ≥ 0` on `B(x₀, 16√n R) ⊆ Ω`, then

  `u(y) ≤ C (u(x) + k(R))` for almost every `x, y ∈ B(x₀, R)`,

  that is, `ess sup_{B(x₀, R)} u ≤ C (ess inf_{B(x₀, R)} u + k(R))`
  (`TauCeti.PDE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence`),
  for every drift with `βR ≤ σλ` and `γR² ≤ σλ`.

The constants depend only on `λ`, `Λ`, `σ`, the dimension, the exponents and the normalization of
the Haar measure. Without lower-order terms the conditions on `β` and `γ` are void, which gives
Gilbarg–Trudinger's Theorems 8.18 and 8.20 for the principal part
(`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_of_memLp_add_divergence`,
`TauCeti.PDE.exists_ae_ae_value_le_mul_value_add_of_memLp_add_divergence`).

## The argument

The datum is split off on the ball `B = B(x₀, ρ)` where the equation is used, which needs
`2βρ ≤ λ`: `u` lies within `T = K k(ρ)` of a weak supersolution, respectively solution,
`h ∈ H¹(B)` of the homogeneous equation
(`TauCeti.PDE.exists_forall_energyFormH1_nonneg_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`,
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`),
so `h ≥ -T` on `B`.

* Since `c T ≥ 0`, `g = h + T` is again a nonnegative weak supersolution on `B`
  (`TauCeti.PDE.energyFormH1_add_const_left_eq_add_setIntegral`), with `u ≤ g ≤ u + 2T`.
* A shift of a solution is not a solution when `c ≠ 0`, but `g = h + 2T ≥ T` solves the homogeneous
  equation with the mass coefficient `c h / (h + 2T)`, which is bounded by `c`
  (`TauCeti.PDE.exists_forall_energyFormH1_add_const_eq_zero`), with `u ≤ g ≤ u + 3T`.

Moser's inequalities apply to `g` and transfer to `u`, and `k(ρ) ≤ c² k(R)` for `ρ = c R` with
`c ≥ 1`, since both powers of the radius are at most `2`. For a large drift, the inequalities on
balls of radius comparable to `R/N`, on which the drift is small, pass to `B(x₀, R)`: the Harnack
inequality is chained along balls joining any two points of `B(x₀, R)`
(`TauCeti.ae_ae_le_pow_mul_of_forall_mem_closedBall`), applied to `u + k(R)`, and the weak Harnack
inequality on the balls of radius `2R/N` centred in `closedBall x₀ R` gives the one on `B(x₀, R)`
(`TauCeti.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall`). For the weak
Harnack inequality `N ≥ 16√n`, so that the balls `B(w, 8√n · 2R/N)` on which the datum is split off
lie in `B(x₀, 2R)`. The data on those balls are at most `k(R)`, and the number of balls depends
only on `σ` and the dimension.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17, 8.18 and 8.20.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {lam Lam : ℝ}

omit [DecidableEq ι] in
/-- The radius factor `c √n` is at least `1` for `c ≥ 1`. -/
private lemma one_le_mul_sqrt_card [Nonempty ι] {c : ℝ} (hc : 1 ≤ c) :
    1 ≤ c * √(Fintype.card ι : ℝ) :=
  one_le_mul_of_one_le_of_one_le hc (Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos))

omit [DecidableEq ι] in
/-- If `u ≥ 0` lies within `T` of `h` and `T ≤ δ`, then `g = h + δ` satisfies
`0 ≤ u ≤ g ≤ u + (T + δ)`. -/
private lemma ae_le_value_add_const_and_le {Omega : Opens (EuclideanSpace ℝ ι)}
    {B : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι)))]
    {u : W1p mu Omega 2} {h : W1p mu B 2} {T δ : ℝ}
    (hu0 : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value u x)
    (hT : ∀ᵐ x ∂mu.restrict B, |W1p.value u x - W1p.value h x| ≤ T) (hTδ : T ≤ δ) :
    ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value u x ∧ W1p.value u x ≤ W1p.value (h + W1p.const δ) x ∧
      W1p.value (h + W1p.const δ) x ≤ W1p.value u x + (T + δ) := by
  filter_upwards [hu0, hT, W1p.value_add_const_ae h δ] with x hx0 hx hxa
  rw [hxa]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  exact ⟨hx0, by linarith, by linarith⟩

/-- For `c ≥ 1` and powers `γ₁, γ₂ ≤ 2` of the radius, the error
`K ((c R)^γ₁ A + (c R)^γ₂ B) / λ` of a splitting on the ball of radius `c R` is at most `K c²`
times the size `(R^γ₁ A + R^γ₂ B) / λ` of the data at the radius `R`. -/
private lemma mul_add_div_le_mul_sq_mul {K c R γ₁ γ₂ A B lam : ℝ} (hK : 0 ≤ K) (hc : 1 ≤ c)
    (hR : 0 ≤ R) (hγ₁ : γ₁ ≤ 2) (hγ₂ : γ₂ ≤ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) :
    K * ((c * R) ^ γ₁ * A + (c * R) ^ γ₂ * B) / lam ≤
      K * c ^ 2 * ((R ^ γ₁ * A + R ^ γ₂ * B) / lam) := by
  have hpow {γ : ℝ} (hγ : γ ≤ 2) : (c * R) ^ γ ≤ c ^ 2 * R ^ γ := by
    rw [Real.mul_rpow (by linarith) hR, ← Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hc hγ)
      (Real.rpow_nonneg hR _)
  calc K * ((c * R) ^ γ₁ * A + (c * R) ^ γ₂ * B) / lam
      ≤ K * (c ^ 2 * R ^ γ₁ * A + c ^ 2 * R ^ γ₂ * B) / lam := by
        gcongr
        exacts [hpow hγ₁, hpow hγ₂]
    _ = K * c ^ 2 * ((R ^ γ₁ * A + R ^ γ₂ * B) / lam) := by ring

omit [DecidableEq ι] in
/-- The last step of both Harnack inequalities: with the error `T = K k(c R)` of a splitting on the
ball of radius `c R`, `c ≥ 1`, where `k(ρ) = (ρ^(2 - n/r) A + ρ^(1 - n/q) B) / λ`, and `u ≥ 0`,
`C (u + m T) ≤ C (1 + m K c²) (u + k(R))` for `m ≥ 0`. -/
private lemma mul_add_mul_le_mul_mul_add {C K c R u A B lam m : ℝ} {r q : ℝ≥0} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (hR : 0 ≤ R) (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlam : 0 < lam) (hm : 0 ≤ m) :
    C * (u + m * (K * ((c * R) ^ (2 - (Fintype.card ι : ℝ) / r) * A +
        (c * R) ^ (1 - (Fintype.card ι : ℝ) / q) * B) / lam)) ≤
      C * (1 + m * K * c ^ 2) * (u + (R ^ (2 - (Fintype.card ι : ℝ) / r) * A +
        R ^ (1 - (Fintype.card ι : ℝ) / q) * B) / lam) := by
  have hn {e : ℝ} (x : ℝ≥0) (he : e ≤ 2) : e - (Fintype.card ι : ℝ) / x ≤ 2 := by
    have := div_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) x.coe_nonneg
    linarith
  have hT := mul_add_div_le_mul_sq_mul hK hc hR (hn r le_rfl) (hn q one_le_two) hA hB hlam
  have hk : 0 ≤ (R ^ (2 - (Fintype.card ι : ℝ) / r) * A +
      R ^ (1 - (Fintype.card ι : ℝ) / q) * B) / lam := by positivity
  rw [mul_assoc]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hT hm, mul_nonneg (mul_nonneg hm (mul_nonneg hK
    (sq_nonneg c))) hu]

/-- **Shifting a supersolution up, for a nonnegative mass term.** Let `h ∈ H¹(B)` be a weak
supersolution of `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh + c h ≥ 0` on an open set `B ⊆ Ω` of finite measure, with
`a` uniformly elliptic, `b` and `c` bounded and `c ≥ 0` on `Ω`. Then `h + T` is one for every
`T ≥ 0`, since `a(h + T, v) = a(h, v) + ∫_B c T v`. -/
private lemma energyFormH1_add_const_nonneg {Omega B : Opens (EuclideanSpace ℝ ι)}
    (hB : (B : Set (EuclideanSpace ℝ ι)) ⊆ Omega)
    [IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι)))]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) {h₀ : W1p mu B 2}
    (hh₀ : ∀ v : W1p0 mu B 2, (∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (v : W1p mu B 2) x) →
      0 ≤ energyFormH1 a b c h₀ (v : W1p mu B 2))
    {T : ℝ} (hT : 0 ≤ T) (v : W1p0 mu B 2)
    (hv : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (v : W1p mu B 2) x) :
    0 ≤ energyFormH1 a b c (h₀ + W1p.const T) (v : W1p mu B 2) := by
  have hres : mu.restrict B ≤ mu.restrict Omega := Measure.restrict_mono hB le_rfl
  have hBell := h.mono_set hB
  have hab := memLp_energyIntegrand_of_bounds (Omega := B) (c := 0) (gamma := 0)
    hBell.upper_nonneg (ha.mono_measure hres) (hb.mono_measure hres) aestronglyMeasurable_const
    (fun _x hx eta xi => hBell.upper_bound hx eta xi) (fun x hx => hb_bound x (hB hx))
    (fun _ _ => by simp)
  have hcT : MemLp c ⊤ (mu.restrict B) := memLp_top_of_bound (hc.mono_measure hres) gamma
    ((ae_restrict_mem B.isOpen.measurableSet).mono fun x hx => hc_bound x (hB hx))
  have key := energyFormH1_restrictL_add_const_nonneg_of_mul_nonneg le_rfl hab hcT hh₀
    ((ae_restrict_mem B.isOpen.measurableSet).mono fun x hx =>
      mul_nonneg (hc_nonneg x (hB hx)) hT) v hv
  rwa [W1p.restrictL_self] at key

/-- A drift small on the ball of radius `c R`, `2β · c R ≤ λ` with `c ≥ 1`, has `βR ≤ max σ 1 · λ`,
the form in which Moser's inequalities with lower-order terms take it. -/
private lemma mul_le_max_one_mul {beta c R σ lam : ℝ} (hβ0 : 0 ≤ beta) (hc : 1 ≤ c) (hR : 0 ≤ R)
    (hlam : 0 < lam) (h : 2 * beta * (c * R) ≤ lam) : beta * R ≤ max σ 1 * lam := by
  nlinarith [le_max_right σ 1, mul_nonneg hβ0 hR]

/-- Moser's weak Harnack inequality with lower-order terms and a right-hand side, when the drift
is small on the ball `B' = B(x₀, 8√n R)` where the datum is split off, `2β · 8√n R ≤ λ`, and
`γR² ≤ σλ`: `u^s` is integrable on `B(x₀, R)` and for almost every `x ∈ B(x₀, R)`,
`(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`.
-/
private theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_two_mul_mul_le
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R))) →
      MemLp F q (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R))) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
              energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)), 0 ≤ W1p.value u x) →
      ball x₀ (8 * √(Fintype.card ι) * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      2 * beta * (8 * √(Fintype.card ι) * R) ≤ lam → gamma * R ^ 2 ≤ σ * lam →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)))).toReal) /
            lam) := by
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_nonneg_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
      (mu := mu) hr hrn hq hqn
  obtain ⟨C, hC, hweak⟩ := exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder (mu := mu)
    (lam := lam) (Lam := Lam) (max σ 1) hs hsn
  have hc8 := one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 8 by norm_num)
  refine ⟨C * (1 + 2 * K * (8 * √(Fintype.card ι)) ^ 2), by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hu0 hball
    hβ hγ
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- On `B = B(x₀, 8√n R)`, `u` lies within `T` of a supersolution `h₀` of the homogeneous
  -- equation; since `c T ≥ 0`, `g = h₀ + T` is a nonnegative one, with `u ≤ g ≤ u + 2T`.
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (8 * √(Fintype.card ι) * R), isOpen_ball⟩
  obtain ⟨h₀, hh₀, hbound⟩ :=
    hsplit h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hball hβ
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hres : mu.restrict B ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  set T := K * ((8 * √(Fintype.card ι) * R) ^ (2 - (Fintype.card ι : ℝ) / r) *
      (eLpNorm f r (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)))).toReal +
    (8 * √(Fintype.card ι) * R) ^ (1 - (Fintype.card ι : ℝ) / q) *
      (eLpNorm F q (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)))).toReal) / lam
  have hT : 0 ≤ T := by have := h.pos; positivity
  have hg := ae_le_value_add_const_and_le (B := B) hu0 hbound le_rfl
  have hβ0 : 0 ≤ beta :=
    (norm_nonneg _).trans (hb_bound x₀ (hball (mem_ball_self (by positivity))))
  obtain ⟨hint, hae⟩ := hweak (h.mono_set hball) (ha.mono_measure hres) (hb.mono_measure hres)
    (hc.mono_measure hres) (fun x hx => hb_bound x (hball hx)) (fun x hx => hc_bound x (hball hx))
    (energyFormH1_add_const_nonneg hball h ha hb hc hb_bound hc_bound hc_nonneg hh₀ hT)
    (hg.mono fun x hx => hx.1.trans hx.2.1) (x₀ := x₀) (r := R)
    (ball_subset_ball (by nlinarith [one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 4 by norm_num)]))
    (mul_le_max_one_mul hβ0 hc8 hR.le h.pos hβ)
    (hγ.trans (mul_le_mul_of_nonneg_right (le_max_left σ 1) h.pos.le))
  have hRc : ball x₀ R ⊆ B := ball_subset_ball (le_mul_of_one_le_left hR.le hc8)
  have hgR := ae_restrict_of_ae_restrict_of_subset hRc hg
  -- `0 ≤ u^s ≤ g^s` on `B(x₀, R)`, so `u^s` is integrable and its average is at most that of `g^s`.
  have hle : ∀ᵐ y ∂mu.restrict (ball x₀ R), ‖W1p.value u y ^ s‖ ≤
      W1p.value (h₀ + W1p.const T) y ^ s := hgR.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact Real.rpow_le_rpow hy.1 hy.2.1 hs.le
  have hintu : IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu :=
    hint.mono' ((((Lp.aestronglyMeasurable (W1p.value u)).mono_measure (Measure.restrict_mono
      (hRc.trans hball) le_rfl)).aemeasurable.pow_const s).aestronglyMeasurable) hle
  refine ⟨hintu, ?_⟩
  filter_upwards [hae, hgR] with x hx hxg
  -- `(⨍ u^s)^{1/s} ≤ (⨍ g^s)^{1/s} ≤ C g(x) ≤ C (u(x) + 2T)`.
  refine (Real.rpow_le_rpow (average_nonneg_of_ae (hgR.mono fun y hy => ?_))
    (average_mono_ae hintu hint (hle.mono fun y hy => (le_abs_self _).trans hy))
    (inv_nonneg.2 hs.le)).trans (hx.trans ((mul_le_mul_of_nonneg_left hxg.2.2 hC.le).trans ?_))
  · exact Real.rpow_nonneg hy.1 _
  rw [← two_mul]
  exact mul_add_mul_le_mul_mul_add hC.le hK.le hc8 hR.le hxg.1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg h.pos zero_le_two

/-- Moser's Harnack inequality with lower-order terms and a right-hand side, when the drift is
small on the ball `B' = B(x₀, 16√n R)` where the datum is split off, `2β · 16√n R ≤ λ`, and
`γR² ≤ σλ`: for almost every `x, y ∈ B(x₀, R)`,
`u(y) ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`. -/
private theorem exists_ae_ae_value_le_mul_value_add_lowerOrder_of_two_mul_mul_le [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) →
      MemLp F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)), 0 ≤ W1p.value u x) →
      ball x₀ (16 * √(Fintype.card ι) * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      2 * beta * (16 * √(Fintype.card ι) * R) ≤ lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ᵐ y ∂mu.restrict (ball x₀ R),
        W1p.value u y ≤ C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal) /
          lam) := by
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
      (mu := mu) hr hrn hq hqn
  obtain ⟨C, hC, hharnack⟩ := exists_ae_ae_value_le_mul_value_lowerOrder (mu := mu) (lam := lam)
    (Lam := Lam) (max σ 1)
  have hc16 := one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 16 by norm_num)
  refine ⟨C * (1 + 3 * K * (16 * √(Fintype.card ι)) ^ 2), by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hu0 hball
    hβ hγ
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- On `B = B(x₀, 16√n R)`, `u` lies within `T` of a solution `h₀` of the homogeneous equation,
  -- and `g = h₀ + 2T` solves it with an adjusted mass coefficient, with `u ≤ g ≤ u + 3T`.
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (16 * √(Fintype.card ι) * R), isOpen_ball⟩
  obtain ⟨h₀, hh₀, hbound⟩ :=
    hsplit h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hball hβ
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hres : mu.restrict B ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  set T := K * ((16 * √(Fintype.card ι) * R) ^ (2 - (Fintype.card ι : ℝ) / r) *
      (eLpNorm f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal +
    (16 * √(Fintype.card ι) * R) ^ (1 - (Fintype.card ι : ℝ) / q) *
      (eLpNorm F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal) / lam
  have hT : 0 ≤ T := by have := h.pos; positivity
  have hg := ae_le_value_add_const_and_le (B := B) hu0 hbound (by linarith : T ≤ 2 * T)
  obtain ⟨c', hc'm, hc'b, hg₀⟩ := exists_forall_energyFormH1_add_const_eq_zero
    (hc.mono_measure hres) hT le_rfl hh₀ ((hu0.and hbound).mono fun x hx => by
      have := (abs_le.1 hx.2).2
      linarith [hx.1])
  have hβ0 : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (hball (mem_ball_self
    (by positivity))))
  have hae := hharnack (h.mono_set hball) (ha.mono_measure hres) (hb.mono_measure hres) hc'm
    (fun x hx => hb_bound x (hball hx)) (fun x hx => (hc'b x).trans (hc_bound x (hball hx))) hg₀
    (hg.mono fun x hx => hx.1.trans hx.2.1) (x₀ := x₀) (r := R) subset_rfl
    (mul_le_max_one_mul hβ0 hc16 hR.le h.pos hβ)
    (hγ.trans (mul_le_mul_of_nonneg_right (le_max_left σ 1) h.pos.le))
  have hgR := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (le_mul_of_one_le_left hR.le hc16)) hg
  filter_upwards [hae, hgR] with x hx hxg
  filter_upwards [hx, hgR] with y hy hyg
  -- `u(y) ≤ g(y) ≤ C g(x) ≤ C (u(x) + 3T)`.
  refine hyg.2.1.trans (hy.trans ((mul_le_mul_of_nonneg_left hxg.2.2 hC.le).trans ?_))
  rw [show T + 2 * T = 3 * T by ring]
  exact mul_add_mul_le_mul_mul_add hC.le hK.le hc16 hR.le hxg.1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg h.pos zero_le_three

omit [DecidableEq ι] in
/-- The balls of radius `16√n R / N`, `N ≥ 2`, centred in `closedBall x₀ R` lie in
`B(x₀, 16√n R)`. -/
private lemma ball_mul_sqrt_card_div_subset [Nonempty ι] {x₀ z : EuclideanSpace ℝ ι} {R N : ℝ}
    (hz : z ∈ closedBall x₀ R) (hR : 0 ≤ R) (hN : 2 ≤ N) :
    ball z (16 * √(Fintype.card ι) * (R / N)) ⊆ ball x₀ (16 * √(Fintype.card ι) * R) := by
  have h8 := one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 8 by norm_num)
  refine ball_subset_ball' ?_
  have hRN : R / N ≤ R / 2 := div_le_div_of_nonneg_left hR two_pos hN
  have hsq : 0 ≤ √(Fintype.card ι : ℝ) := Real.sqrt_nonneg _
  nlinarith [mem_closedBall.1 hz, mul_le_mul_of_nonneg_left hRN hsq]

omit [DecidableEq ι] [mu.IsAddHaarMeasure] in
/-- The size of the data on a smaller ball inside a larger one is at most that on the larger one:
`(ρ^γ₁ ‖f‖_{S'} + ρ^γ₂ ‖F‖_{S'}) / λ ≤ (R^γ₁ ‖f‖_S + R^γ₂ ‖F‖_S) / λ` for `S' ⊆ S`, `0 ≤ ρ ≤ R` and
`γ₁, γ₂ ≥ 0`. -/
private lemma rpow_mul_add_rpow_mul_div_le {r q : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S S' : Set (EuclideanSpace ℝ ι)}
    (hf : MemLp f r (mu.restrict S)) (hF : MemLp F q (mu.restrict S)) (hS : S' ⊆ S)
    {ρ R γ₁ γ₂ lam : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hlam : 0 < lam) :
    (ρ ^ γ₁ * (eLpNorm f r (mu.restrict S')).toReal +
        ρ ^ γ₂ * (eLpNorm F q (mu.restrict S')).toReal) / lam ≤
      (R ^ γ₁ * (eLpNorm f r (mu.restrict S)).toReal +
        R ^ γ₂ * (eLpNorm F q (mu.restrict S)).toReal) / lam := by
  have hres : mu.restrict S' ≤ mu.restrict S := Measure.restrict_mono hS le_rfl
  have hR : 0 ≤ R := hρ.trans hρR
  have h₁ := ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hres)
  have h₂ := ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_mono_measure F hres)
  gcongr

omit [DecidableEq ι] in
/-- With `βR ≤ σλ` and `N ≥ 32√n max σ 0`, the drift is small on the balls of radius
`16√n R / N`: `2β · 16√n R / N ≤ λ`. -/
private lemma two_mul_mul_mul_div_le {beta R σ lam N : ℝ} (hlam : 0 < lam)
    (hN : 32 * √(Fintype.card ι : ℝ) * max σ 0 ≤ N) (hNpos : 0 < N) (hβ : beta * R ≤ σ * lam) :
    2 * beta * (16 * √(Fintype.card ι : ℝ) * (R / N)) ≤ lam := by
  have hβR : beta * R ≤ max σ 0 * lam :=
    hβ.trans (mul_le_mul_of_nonneg_right (le_max_left σ 0) hlam.le)
  rw [show 2 * beta * (16 * √(Fintype.card ι : ℝ) * (R / N)) =
      32 * √(Fintype.card ι : ℝ) * (beta * R) / N by ring, div_le_iff₀ hNpos]
  nlinarith [mul_le_mul_of_nonneg_left hβR (by positivity : (0 : ℝ) ≤ 32 * √(Fintype.card ι : ℝ)),
    mul_le_mul_of_nonneg_right hN hlam.le]

omit [DecidableEq ι] in
/-- The balls of radius `8√n · 2ρ`, `16√n ρ ≤ R`, centred in `closedBall x₀ R` lie in
`B(x₀, 2R)`. -/
private lemma ball_mul_sqrt_card_two_mul_subset {x₀ z : EuclideanSpace ℝ ι} {R ρ : ℝ}
    (hz : z ∈ closedBall x₀ R) (hρ : 16 * √(Fintype.card ι) * ρ ≤ R) :
    ball z (8 * √(Fintype.card ι) * (2 * ρ)) ⊆ ball x₀ (2 * R) :=
  ball_subset_ball' (by linarith [mem_closedBall.1 hz])

/-- **Moser's weak Harnack inequality with lower-order terms and a right-hand side.** Let `n ≥ 1`
be the dimension, let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, let `s > 0` with
`(n - 2) s < n`, and let `σ` be real. There is `C > 0`, depending only on `λ`, `Λ`, `σ`, `n`, `r`,
`q`, `s` and the normalization of the additive Haar measure `mu`, with the following property. Let
`a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` and `c` be
measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every
nonnegative `v ∈ H¹₀(Ω)`. If `B' = B(x₀, 2R) ⊆ Ω`, `f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)`, `u ≥ 0`
almost everywhere on `B'`, `βR ≤ σλ` and `γR² ≤ σλ`, then for almost every `x ∈ B(x₀, R)`

`(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`,

and `u^s` is integrable on `B(x₀, R)`. For `f = 0` and `F = 0` it strengthens the case `c ≥ 0`
of `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder`, which assumes
`B(x₀, 8√n R) ⊆ Ω`, to balls with `B(x₀, 2R) ⊆ Ω`. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (2 * R))) →
      MemLp F q (mu.restrict (ball x₀ (2 * R))) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
              energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (2 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ (2 * R)))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ (2 * R)))).toReal) /
            lam) := by
  obtain ⟨C₁, hC₁, hsmall⟩ :=
    exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_two_mul_mul_le
      (mu := mu) (lam := lam) (Lam := Lam) hr hrn hq hqn σ hs hsn
  -- On the balls of radius `2R/N` the drift is small and the balls `8√n` times larger lie in
  -- `B(x₀, 2R)`, so the inequality above holds there; it passes from these balls to `B(x₀, R)`.
  obtain ⟨N, hN⟩ := exists_nat_ge (max (16 * √(Fintype.card ι : ℝ))
    (32 * √(Fintype.card ι : ℝ) * max σ 0))
  have hN16 : 16 * √(Fintype.card ι : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNσ : 32 * √(Fintype.card ι : ℝ) * max σ 0 ≤ N := (le_max_right _ _).trans hN
  have hN2 : (2 : ℝ) ≤ N := by linarith [one_le_mul_sqrt_card (ι := ι) (c := 2) (by norm_num)]
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨C, hC, hprop⟩ := exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall
    (μ := mu) hs hC₁ (Nat.cast_pos.1 hN0)
  refine ⟨C, hC, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hu0 hball
    hβ hγ
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- `N · (R/N) = R`, and `N ≥ 16√n`, `N ≥ 2`.
  have hRN := mul_div_cancel₀ R hN0.ne'
  have hρ : 16 * √(Fintype.card ι : ℝ) * (R / N) ≤ R := by nlinarith [div_pos hR hN0]
  have h2 : 2 * (R / N) ≤ R := by nlinarith [div_pos hR hN0]
  have h8 := one_le_mul_sqrt_card (ι := ι) (c := 8) (by norm_num)
  have hγ0 : 0 ≤ gamma :=
    (norm_nonneg _).trans (hc_bound x₀ (hball (mem_ball_self (by positivity))))
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have he₁ : 0 ≤ 2 - (Fintype.card ι : ℝ) / r := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have he₂ : 0 ≤ 1 - (Fintype.card ι : ℝ) / q := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have hsub : ∀ w ∈ closedBall x₀ R, ball w (8 * √(Fintype.card ι) * (2 * (R / N))) ⊆
      ball x₀ (2 * R) := fun w hw =>
    ball_mul_sqrt_card_two_mul_subset hw hρ
  refine hprop (by have := h.pos; positivity) (fun w hw => ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball (le_mul_of_one_le_left (by positivity) h8)).trans (hsub w hw)) hu0)
    fun w hw => ?_
  have hres := Measure.restrict_mono (μ := mu) (hsub w hw) le_rfl
  obtain ⟨hint, hae⟩ := hsmall (x₀ := w) (R := 2 * (R / N)) h ha hb hc hb_bound hc_bound
    hc_nonneg (hf.mono_measure hres) (hF.mono_measure hres) hu
    (ae_restrict_of_ae_restrict_of_subset (hsub w hw) hu0) ((hsub w hw).trans hball)
    (by linarith [two_mul_mul_mul_div_le (ι := ι) h.pos hNσ hN0 hβ])
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hγ0).trans hγ)
  -- The data on the small ball are at most those on `B(x₀, 2R)`.
  refine ⟨hint, hae.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    hC₁.le)⟩
  exact rpow_mul_add_rpow_mul_div_le hf hF (hsub w hw) (by positivity) (by linarith) he₁ he₂ h.pos

/-- **Moser's weak Harnack inequality with a right-hand side.** Let `n ≥ 1` be the dimension, let
`r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `s > 0` with `(n - 2) s < n`. There is
`C > 0`, depending only on `λ`, `Λ`, `n`, `r`, `q`, `s` and the normalization of the additive
Haar measure `mu`, with the following property. Let `a` be measurable and uniformly elliptic on
`Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative
`v ∈ H¹₀(Ω)`. If `B' = B(x₀, 2R) ⊆ Ω`, `f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)` and `u ≥ 0` almost
everywhere on `B'`, then for almost every `x ∈ B(x₀, R)`

`(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`,

and `u^s` is integrable on `B(x₀, R)`. This is the case `b = 0`, `c = 0` of
`exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence`; for
`f = 0` and `F = 0` it strengthens `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value`,
which assumes `B(x₀, 8√n R) ⊆ Ω`, to balls with `B(x₀, 2R) ⊆ Ω`. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ (2 * R))) →
      MemLp F q (mu.restrict (ball x₀ (2 * R))) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
              energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (2 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ (2 * R)))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ (2 * R)))).toReal) /
            lam) := by
  obtain ⟨C, hC, H⟩ :=
    exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) (lam := lam) (Lam := Lam) hr hrn hq hqn 0 hs hsn
  exact ⟨C, hC, fun h ha hf hF hu hu0 hball =>
    H (b := 0) (c := 0) (beta := 0) (gamma := 0) h ha aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
      hf hF hu hu0 hball (by simp) (by simp)⟩

/-- **Moser's Harnack inequality with lower-order terms and a right-hand side.** Let `n ≥ 1` be the
dimension, let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `σ` be real. There is
`C > 0`, depending only on `λ`, `Λ`, `σ`, `n`, `r`, `q` and the normalization of the additive Haar
measure `mu`, with the following property. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and
let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`, that is
`a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If `B' = B(x₀, 16√n R) ⊆ Ω`,
`f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)`, `u ≥ 0` almost everywhere on `B'`, `βR ≤ σλ` and `γR² ≤ σλ`, then

`u(y) ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`

for almost every `x, y ∈ B(x₀, R)`, that is,
`ess sup_{B(x₀, R)} u ≤ C (ess inf_{B(x₀, R)} u + (R^(2 - n/r) ‖f‖ + R^(1 - n/q) ‖F‖) / λ)`.
For `f = 0` and `F = 0` it is the case `c ≥ 0` of
`TauCeti.PDE.exists_ae_ae_value_le_mul_value_lowerOrder`. -/
theorem exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) →
      MemLp F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)), 0 ≤ W1p.value u x) →
      ball x₀ (16 * √(Fintype.card ι) * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ᵐ y ∂mu.restrict (ball x₀ R),
        W1p.value u y ≤ C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal) /
          lam) := by
  obtain ⟨C, hC, hsmall⟩ := exists_ae_ae_value_le_mul_value_add_lowerOrder_of_two_mul_mul_le
    (mu := mu) (lam := lam) (Lam := Lam) hr hrn hq hqn σ
  -- The drift is small on the balls of radius `R / N`, along which the inequality is chained.
  set N : ℕ := ⌈32 * √(Fintype.card ι) * max σ 0⌉₊ + 2
  refine ⟨(C + 1) ^ (2 * (N + 1) + 2), by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hu0 hball
    hβ hγ
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  set k := (R ^ (2 - (Fintype.card ι : ℝ) / r) *
      (eLpNorm f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal +
    R ^ (1 - (Fintype.card ι : ℝ) / q) *
      (eLpNorm F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal) / lam
  have hk : 0 ≤ k := by have := h.pos; positivity
  have hN : (2 : ℝ) ≤ N := by simp [N]
  have hρ : 0 < R / N := by positivity
  have hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ ι)) := hball (mem_ball_self (by positivity))
  have hγ0 : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₀ hx₀)
  have hρR : R / N ≤ R := div_le_self hR.le (by linarith)
  have hloc : ∀ z ∈ closedBall x₀ R, ∀ᵐ x ∂mu.restrict (ball z (R / N)),
      ∀ᵐ y ∂mu.restrict (ball z (R / N)),
        W1p.value u y + k ≤ (C + 1) * (W1p.value u x + k) := fun z hz => by
    have hsub := ball_mul_sqrt_card_div_subset hz hR.le hN
    have hres := Measure.restrict_mono hsub (le_refl mu)
    have hz' := hsmall h ha hb hc hb_bound hc_bound hc_nonneg (hf.mono_measure hres)
      (hF.mono_measure hres) hu (ae_restrict_of_ae_restrict_of_subset hsub hu0) (hsub.trans hball)
      (two_mul_mul_mul_div_le (ι := ι) h.pos ((Nat.le_ceil _).trans (by simp [N]))
        (by positivity) hβ)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρR 2) hγ0).trans hγ)
    have hkz := rpow_mul_add_rpow_mul_div_le (γ₁ := 2 - (Fintype.card ι : ℝ) / r)
      (γ₂ := 1 - (Fintype.card ι : ℝ) / q) hf hF hsub hρ.le hρR
      (sub_nonneg.2 ((div_le_iff₀ (by exact_mod_cast zero_lt_one.trans hr)).2 (by linarith)))
      (sub_nonneg.2 ((div_le_one (by linarith)).2 hqn.le)) h.pos
    have hu0z := ae_restrict_of_ae_restrict_of_subset
      ((ball_subset_ball (le_mul_of_one_le_left hρ.le
        (one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 16 by norm_num)))).trans hsub) hu0
    filter_upwards [hz', hu0z] with x hx hx0
    filter_upwards [hx] with y hy
    nlinarith [mul_le_mul_of_nonneg_left hkz hC.le]
  have hchain := ae_ae_le_pow_mul_of_forall_mem_closedBall (μ := mu)
    (f := fun x => W1p.value u x + k) (by positivity : (0 : ℝ) ≤ C + 1) hρ (m := N + 1)
    (by rw [Nat.cast_add_one, add_mul, mul_div_cancel₀ R (by positivity)]; linarith) hloc
  filter_upwards [hchain] with x hx
  filter_upwards [hx] with y hy
  exact (le_add_of_nonneg_right hk).trans hy

/-- **Moser's Harnack inequality with a right-hand side.** Let `n ≥ 1` be the dimension, let
`r > 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `C > 0`, depending only on `λ`,
`Λ`, `n`, `r`, `q` and the normalization of the additive Haar measure `mu`, with the following
property. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let
`u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`, that is
`a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If `B' = B(x₀, 16√n R) ⊆ Ω`,
`f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)` and `u ≥ 0` almost everywhere on `B'`, then

`u(y) ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`

for almost every `x, y ∈ B(x₀, R)`, that is,
`ess sup_{B(x₀, R)} u ≤ C (ess inf_{B(x₀, R)} u + (R^(2 - n/r) ‖f‖ + R^(1 - n/q) ‖F‖) / λ)`. This
is the case `b = 0`, `c = 0` of
`TauCeti.PDE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence`; for `f = 0`
and `F = 0` it is `TauCeti.PDE.exists_ae_ae_value_le_mul_value`. -/
theorem exists_ae_ae_value_le_mul_value_add_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) →
      MemLp F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)), 0 ≤ W1p.value u x) →
      ball x₀ (16 * √(Fintype.card ι) * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ᵐ y ∂mu.restrict (ball x₀ R),
        W1p.value u y ≤ C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R)))).toReal) /
          lam) := by
  obtain ⟨C, hC, H⟩ := exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence
    (mu := mu) (lam := lam) (Lam := Lam) hr hrn hq hqn 0
  exact ⟨C, hC, fun h ha hf hF hu hu0 hball =>
    H (b := 0) (c := 0) (beta := 0) (gamma := 0) h ha aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl)
      hf hF hu hu0 hball (by simp) (by simp)⟩

end PDE

end TauCeti
