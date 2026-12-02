/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Harnack
public import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.MeasureTheory.Integral.Average

/-!
# The weak Harnack inequality and the Harnack inequality with a right-hand side

Let `a` be measurable and uniformly elliptic on `Ω ⊆ ℝⁿ`, `n ≥ 1`, with constants `0 < λ ≤ Λ`.
Moser's Harnack inequalities for `-∂ᵢ(aⁱʲ ∂ⱼu) = 0`
(`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value`,
`TauCeti.PDE.exists_ae_ae_value_le_mul_value`) extend to the equation with a right-hand side
`f + ∂ᵢFⁱ`, with a scalar datum `f ∈ Lʳ`, `r > 1` and `r > n/2`, and a vector datum
`F ∈ L^q`, `q > 2` and `q > n`. The data enter through the quantity

`k(R) = (R^(2 - n/r) ‖f‖_{Lʳ} + R^(1 - n/q) ‖F‖_{L^q}) / λ`,

with the norms taken on the ball where the equation is used; `k(R)` scales like `u`.

* The **weak Harnack inequality**: if `u ∈ H¹(Ω)` is a weak supersolution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative
  `v ∈ H¹₀(Ω)`, and `u ≥ 0` on `B(x₀, 8√n R) ⊆ Ω`, then for every exponent `s > 0` with
  `(n - 2) s < n`,

  `(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + k(R))` for almost every `x ∈ B(x₀, R)`

  (`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_of_memLp_add_divergence`).
* The **Harnack inequality**: if `u ∈ H¹(Ω)` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`
  and `u ≥ 0` on `B(x₀, 16√n R) ⊆ Ω`, then

  `u(y) ≤ C (u(x) + k(R))` for almost every `x, y ∈ B(x₀, R)`,

  that is, `ess sup_{B(x₀, R)} u ≤ C (ess inf_{B(x₀, R)} u + k(R))`
  (`TauCeti.PDE.exists_ae_ae_value_le_mul_value_add_of_memLp_add_divergence`).

The constants depend only on `λ`, `Λ`, the dimension, the exponents and the normalization of the
Haar measure. These are Gilbarg–Trudinger's Theorems 8.18 and 8.20 for the principal part, where
`k(R)` carries the same powers of `R`.

## The argument

The datum is split off on the ball `B = B(x₀, ρ)` where the equation is used: `u` lies within
`T = K k(ρ)` of a weak supersolution, respectively solution, `h ∈ H¹(B)` of the homogeneous
equation
(`TauCeti.PDE.exists_forall_energyFormH1_nonneg_ae_abs_sub_le_add_divergence`,
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_add_divergence`). Since `u ≥ 0`,
the shifted function `g = h + T` is a nonnegative weak supersolution, respectively solution, on
`B`: constants are invisible to the energy form without lower-order terms. Moser's inequalities
apply to `g`, and `u ≤ g ≤ u + 2T` transfers them to `u`. Finally `k(ρ) ≤ c² k(R)` for
`ρ = c R` with `c ≥ 1`, since both powers of the radius are at most `2`.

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
/-- If `u ≥ 0` lies within `T` of `h`, then `g = h + T` satisfies `0 ≤ u ≤ g ≤ u + 2T`. -/
private lemma ae_le_value_add_const_and_le {Omega : Opens (EuclideanSpace ℝ ι)}
    {B : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι)))]
    {u : W1p mu Omega 2} {h : W1p mu B 2} {T : ℝ}
    (hu0 : ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value u x)
    (hT : ∀ᵐ x ∂mu.restrict B, |W1p.value u x - W1p.value h x| ≤ T) :
    ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value u x ∧ W1p.value u x ≤ W1p.value (h + W1p.const T) x ∧
      W1p.value (h + W1p.const T) x ≤ W1p.value u x + 2 * T := by
  filter_upwards [hu0, hT, W1p.value_add_ae h (W1p.const T),
    W1p.value_const_ae (mu := mu) (Omega := B) (p := 2) T] with x hx0 hx hxa hxc
  rw [hxa, Pi.add_apply, hxc]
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

/-- `C (u + 2T) ≤ C (1 + 2 K c²) (u + k)` when `T ≤ K c² k` and `u, k ≥ 0`. -/
private lemma mul_add_two_mul_le {C K c u k T : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hk : 0 ≤ k) (hT : T ≤ K * c ^ 2 * k) :
    C * (u + 2 * T) ≤ C * (1 + 2 * K * c ^ 2) * (u + k) := by
  have : 0 ≤ K * c ^ 2 * u := by positivity
  rw [mul_assoc]
  gcongr
  nlinarith

omit [DecidableEq ι] in
/-- The last step of both Harnack inequalities: with the error `T = K k(c R)` of a splitting on the
ball of radius `c R`, `c ≥ 1`, where `k(ρ) = (ρ^(2 - n/r) A + ρ^(1 - n/q) B) / λ`, and `u ≥ 0`,
`C (u + 2T) ≤ C (1 + 2 K c²) (u + k(R))`. -/
private lemma mul_add_two_mul_le_mul_mul_add {C K c R u A B lam : ℝ} {r q : ℝ≥0} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (hR : 0 ≤ R) (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlam : 0 < lam) :
    C * (u + 2 * (K * ((c * R) ^ (2 - (Fintype.card ι : ℝ) / r) * A +
        (c * R) ^ (1 - (Fintype.card ι : ℝ) / q) * B) / lam)) ≤
      C * (1 + 2 * K * c ^ 2) * (u + (R ^ (2 - (Fintype.card ι : ℝ) / r) * A +
        R ^ (1 - (Fintype.card ι : ℝ) / q) * B) / lam) := by
  have hn {m : ℝ} (x : ℝ≥0) (hm : m ≤ 2) : m - (Fintype.card ι : ℝ) / x ≤ 2 := by
    have := div_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) x.coe_nonneg
    linarith
  exact mul_add_two_mul_le hC hK hu (div_nonneg (by positivity) hlam.le)
    (mul_add_div_le_mul_sq_mul hK hc hR (hn r le_rfl) (hn q one_le_two) hA hB hlam)

/-- **Moser's weak Harnack inequality with a right-hand side.** Let `n ≥ 1` be the dimension, let
`r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `s > 0` with `(n - 2) s < n`. There is
`C > 0`, depending only on `λ`, `Λ`, `n`, `r`, `q`, `s` and the normalization of the additive
Haar measure `mu`, with the following property. Let `a` be measurable and uniformly elliptic on
`Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every nonnegative
`v ∈ H¹₀(Ω)`. If `B' = B(x₀, 8√n R) ⊆ Ω`, `f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)` and `u ≥ 0` almost
everywhere on `B'`, then for almost every `x ∈ B(x₀, R)`

`(⨍_{B(x₀, R)} u^s)^{1/s} ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`,

and `u^s` is integrable on `B(x₀, R)`. For `f = 0` and `F = 0` this is
`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value`. -/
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
      MemLp f r (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R))) →
      MemLp F q (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R))) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu ≤
              energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)), 0 ≤ W1p.value u x) →
      ball x₀ (8 * √(Fintype.card ι) * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R)))).toReal) /
            lam) := by
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_nonneg_ae_abs_sub_le_add_divergence (mu := mu) hr hrn hq hqn
  obtain ⟨C, hC, hweak⟩ :=
    exists_ae_setAverage_rpow_rpow_inv_le_mul_value (mu := mu) (lam := lam) (Lam := Lam) hs hsn
  have hc := one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 8 by norm_num)
  refine ⟨C * (1 + 2 * K * (8 * √(Fintype.card ι)) ^ 2), by positivity, ?_⟩
  intro Omega a f F u x₀ R h ha hf hF hu hu0 hball
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- On `B = B(x₀, 8√n R)`, `u` lies within `T` of a supersolution `h₀` of the homogeneous
  -- equation; `g = h₀ + T` is a nonnegative one, with `u ≤ g ≤ u + 2T`.
  obtain ⟨h₀, hh₀, hbound⟩ := hsplit h ha hf hF hu (by positivity) hball
  have : IsFiniteMeasure (mu.restrict (ball x₀ (8 * √(Fintype.card ι) * R))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hg := ae_le_value_add_const_and_le
    (B := ⟨ball x₀ (8 * √(Fintype.card ι) * R), isOpen_ball⟩) hu0 hbound
  obtain ⟨hint, hae⟩ := hweak (h.mono_set hball)
    (ha.mono_measure (Measure.restrict_mono hball le_rfl))
    (fun v hv => by rw [energyFormH1_add_const_left]; exact hh₀ v hv)
    (hg.mono fun x hx => hx.1.trans hx.2.1) (x₀ := x₀) (r := R) subset_rfl
  have hRc : ball x₀ R ⊆ ball x₀ (8 * √(Fintype.card ι) * R) :=
    ball_subset_ball (le_mul_of_one_le_left hR.le hc)
  have hgR := ae_restrict_of_ae_restrict_of_subset hRc hg
  -- `0 ≤ u^s ≤ g^s` on `B(x₀, R)`, so `u^s` is integrable and its average is at most that of `g^s`.
  have hle : ∀ᵐ y ∂mu.restrict (ball x₀ R), ‖W1p.value u y ^ s‖ ≤
      W1p.value (h₀ + W1p.const _) y ^ s := hgR.mono fun y hy => by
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
  exact mul_add_two_mul_le_mul_mul_add hC.le hK.le hc hR.le hxg.1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg h.pos

/-- **Moser's Harnack inequality with a right-hand side.** Let `n ≥ 1` be the dimension, let
`r > 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `C > 0`, depending only on `λ`,
`Λ`, `n`, `r`, `q` and the normalization of the additive Haar measure `mu`, with the following
property. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let
`u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`, that is
`a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If `B' = B(x₀, 16√n R) ⊆ Ω`,
`f ∈ Lʳ(B')`, `F ∈ L^q(B'; ℝⁿ)` and `u ≥ 0` almost everywhere on `B'`, then

`u(y) ≤ C (u(x) + (R^(2 - n/r) ‖f‖_{Lʳ(B')} + R^(1 - n/q) ‖F‖_{L^q(B')}) / λ)`

for almost every `x, y ∈ B(x₀, R)`, that is,
`ess sup_{B(x₀, R)} u ≤ C (ess inf_{B(x₀, R)} u + (R^(2 - n/r) ‖f‖ + R^(1 - n/q) ‖F‖) / λ)`. For
`f = 0` and `F = 0` this is `TauCeti.PDE.exists_ae_ae_value_le_mul_value`. -/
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
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_add_divergence (mu := mu) hr hrn hq hqn
  obtain ⟨C, hC, hharnack⟩ :=
    exists_ae_ae_value_le_mul_value (mu := mu) (lam := lam) (Lam := Lam)
  have hc := one_le_mul_sqrt_card (ι := ι) (show (1 : ℝ) ≤ 16 by norm_num)
  refine ⟨C * (1 + 2 * K * (16 * √(Fintype.card ι)) ^ 2), by positivity, ?_⟩
  intro Omega a f F u x₀ R h ha hf hF hu hu0 hball
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- On `B = B(x₀, 16√n R)`, `u` lies within `T` of a solution `h₀` of the homogeneous equation;
  -- `g = h₀ + T` is a nonnegative one, with `u ≤ g ≤ u + 2T`.
  obtain ⟨h₀, hh₀, hbound⟩ := hsplit h ha hf hF hu (by positivity) hball
  have : IsFiniteMeasure (mu.restrict (ball x₀ (16 * √(Fintype.card ι) * R))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hg := ae_le_value_add_const_and_le
    (B := ⟨ball x₀ (16 * √(Fintype.card ι) * R), isOpen_ball⟩) hu0 hbound
  have hae := hharnack (h.mono_set hball) (ha.mono_measure (Measure.restrict_mono hball le_rfl))
    (fun v => by rw [energyFormH1_add_const_left]; exact hh₀ v)
    (hg.mono fun x hx => hx.1.trans hx.2.1) (x₀ := x₀) (r := R) subset_rfl
  have hgR := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (le_mul_of_one_le_left hR.le hc)) hg
  filter_upwards [hae, hgR] with x hx hxg
  filter_upwards [hx, hgR] with y hy hyg
  -- `u(y) ≤ g(y) ≤ C g(x) ≤ C (u(x) + 2T)`.
  refine hyg.2.1.trans (hy.trans ((mul_le_mul_of_nonneg_left hxg.2.2 hC.le).trans ?_))
  exact mul_add_two_mul_le_mul_mul_add hC.le hK.le hc hR.le hxg.1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg h.pos

end PDE

end TauCeti
