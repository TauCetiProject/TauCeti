/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.InverseCoercive.LowerOrder
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict.Chain

/-!
# De Giorgi–Nash–Moser on compact subsets, with a right-hand side

Let `a` be a measurable coefficient field on an open set `Ω ⊆ ℝⁿ`, `n ≥ 1`, which is uniformly
elliptic in the almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with
constants `λ, Λ`, not necessarily symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β` and
`|c| ≤ γ` on `Ω`, and let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)` with `r ≥ 1`, `r > n/2`, `q > 2`,
`q > n`. The interior estimates of De Giorgi, Nash and Moser for

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`

are stated in `TauCeti.Analysis.PDE.Regularity.InverseCoercive.LowerOrder` on balls and on
thickenings, for radii on which the lower-order terms are comparable to the principal part. This
file proves their forms on a compact subset `K` of `Ω`, where no radius appears. All the constants
depend on the coefficients only through a bound `ratio` for `Λ / λ` and a bound `κ` for `β / λ` and
`γ / λ`, and the data enter through

`N = (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ`.

Write `ū` for the precise representative of `u`, which agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). In the namespace `TauCeti.PDE.IsUniformlyEllipticAE`:

* **De Giorgi's theorem.** For `c` of either sign, `ū` is `α`-Hölder on `K` with constant
  `C (‖u‖_{L²(Ω)} + N)`, for every `α < α₀` at most both Morrey gains `2 - n/r` and `1 - n/q`,
  where `α₀` depends only on `ratio`, `n` and the Haar normalization, and not on `K`, `Ω` or `κ`
  (`exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder_of_memLp_add_divergence`).
  In particular `ū` is continuous on `Ω`
  (`continuousOn_preciseRepresentative_lowerOrder_of_memLp_add_divergence`).
* **Local boundedness.** For `c` of either sign, `|ū| ≤ C (‖u‖_{L²(Ω)} + N)` at every point of `K`
  (`exists_abs_preciseRepresentative_le_mul_add_lowerOrder_of_isCompact`).
* **Moser's Harnack inequality.** If `Ω` is connected, `c ≥ 0` and `u ≥ 0`, then
  `u(y) ≤ C (u(x) + N)` for almost every `x, y ∈ K`
  (`exists_ae_ae_value_le_mul_value_add_lowerOrder_of_isCompact`), and `ū(y) ≤ C (ū(x) + N)` for
  every `x, y ∈ K` (`exists_preciseRepresentative_le_mul_add_lowerOrder_of_isCompact`), that is,
  `sup_K ū ≤ C (inf_K ū + N)`.
* **Moser's weak Harnack inequality.** If `Ω` is connected, `c ≥ 0` and `u ≥ 0` is a weak
  supersolution, then `(⨍_K u^s)^{1/s} ≤ C (u(x) + N)` for almost every `x ∈ K`, for every `s > 0`
  with `(n - 2) s < n`
  (`exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_isCompact`).

For `f = 0` and `F = 0` the Harnack inequality on compact sets holds with no sign condition on `c`:
see `TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder_of_isCompact`.
The counterpart for equations in nondivergence form is the Krylov–Safonov inequality
`IsCompact.exists_preciseRepresentative_le_mul_add_of_sum_mul_iteratedGradient_eq`.

## The argument

The first two statements apply the estimates on thickenings and balls at one radius `R` for which
the closed `R`-thickening of `K` lies in `Ω`. The constants of those estimates depend on a bound
for `βR/λ` and `γR²/λ`, which `κ` and `R` provide.

For the Harnack inequalities, every `z ∈ Ω` is the centre of a ball `B(z, ρ)` on which the ball
form holds with some constant, and the data term on the ball is at most a constant multiple of `N`.
Such inequalities with an additive term `N` propagate across the connected set `Ω` to all of `K`,
because the shifted function `u + N` satisfies homogeneous ones
(`IsPreconnected.exists_ae_ae_le_mul_add_of_locally` and
`IsPreconnected.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_locally`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17, 8.18, 8.20 and 8.24, and the proof of Theorem 2.5 for the covering argument.
-/

public section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped NNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-! ### Arithmetic of the constants -/

/-- A coefficient bound `β ≤ κ λ` gives the smallness condition `β t ≤ σ λ` of the ball estimates
for any `σ ≥ κ t`. -/
private theorem mul_le_mul_of_le_mul_of_mul_le {beta κ lam t σ : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (hβ : beta ≤ κ * lam) (hσ : κ * t ≤ σ) : beta * t ≤ σ * lam :=
  calc beta * t ≤ κ * lam * t := mul_le_mul_of_nonneg_right hβ ht
    _ = κ * t * lam := by ring
    _ ≤ σ * lam := mul_le_mul_of_nonneg_right hσ hlam.le

/-- Coefficient bounds `β ≤ κ λ` and `γ ≤ κ λ` give the smallness conditions `β ρ ≤ σ λ` and
`γ ρ² ≤ σ λ` of the ball estimates at radius `ρ`, for `σ = max (κ ρ) (κ ρ²)`. -/
private theorem mul_le_max_mul_and_mul_sq_le_max_mul {beta gamma κ lam ρ : ℝ} (hlam : 0 < lam)
    (hρ : 0 ≤ ρ) (hβ : beta ≤ κ * lam) (hγ : gamma ≤ κ * lam) :
    beta * ρ ≤ max (κ * ρ) (κ * ρ ^ 2) * lam ∧ gamma * ρ ^ 2 ≤ max (κ * ρ) (κ * ρ ^ 2) * lam :=
  ⟨mul_le_mul_of_le_mul_of_mul_le hlam hρ hβ (le_max_left _ _),
    mul_le_mul_of_le_mul_of_mul_le hlam (sq_nonneg ρ) hγ (le_max_right _ _)⟩

/-- The data term `(‖f‖_{Lᵖ} + ‖F‖_{L^p'}) / λ` is nonnegative. -/
private theorem toReal_eLpNorm_add_div_nonneg {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {p p' : ENNReal} {f : X → ℝ} {F : X → E} {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 ≤ ((eLpNorm f p μ).toReal + (eLpNorm F p' μ).toReal) / lam :=
  div_nonneg (by positivity) hlam

/-- The data term of the estimates on a set `s ⊆ Ω` is at most a constant multiple of the data term
`(‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ` on `Ω`. -/
private theorem mul_toReal_eLpNorm_add_div_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {r q : ℝ≥0} {f : X → ℝ} {F : X → E} {s Ω : Set X}
    {A B lam : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hs : s ⊆ Ω)
    (hf : MemLp f r (μ.restrict Ω)) (hF : MemLp F q (μ.restrict Ω)) :
    (A * (eLpNorm f r (μ.restrict s)).toReal + B * (eLpNorm F q (μ.restrict s)).toReal) / lam ≤
      (A + B) *
        (((eLpNorm f r (μ.restrict Ω)).toReal + (eLpNorm F q (μ.restrict Ω)).toReal) / lam) := by
  have h₁ : (eLpNorm f r (μ.restrict s)).toReal ≤ (eLpNorm f r (μ.restrict Ω)).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f (Measure.restrict_mono hs le_rfl))
  have h₂ : (eLpNorm F q (μ.restrict s)).toReal ≤ (eLpNorm F q (μ.restrict Ω)).toReal :=
    ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_mono_measure F (Measure.restrict_mono hs le_rfl))
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hlam.le
  nlinarith [mul_le_mul_of_nonneg_left h₁ hA, mul_le_mul_of_nonneg_left h₂ hB,
    mul_nonneg hA (ENNReal.toReal_nonneg (a := eLpNorm F q (μ.restrict Ω))),
    mul_nonneg hB (ENNReal.toReal_nonneg (a := eLpNorm f r (μ.restrict Ω)))]

/-- From `G ≤ M N` with `A, M, x, N ≥ 0` follows `A x + G ≤ (A + M) (x + N)`. -/
private theorem mul_add_le_add_mul_add {A G M N x : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hx : 0 ≤ x)
    (hN : 0 ≤ N) (hG : G ≤ M * N) : A * x + G ≤ (A + M) * (x + N) := by
  nlinarith [mul_nonneg hA hN, mul_nonneg hM hx]

/-- The data step of the Harnack inequalities on a set `s ⊆ Ω`, such as a ball of radius `ρ`:
a bound `C₀ (t + (ρ^a ‖f‖_{Lʳ(s)} + ρ^b ‖F‖_{L^q(s)}) / λ)` from a ball estimate is at most
`C₀ (1 + ρ^a + ρ^b) (t + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)`. -/
private theorem mul_add_div_le_mul_one_add_mul_add {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {r q : ℝ≥0} {f : X → ℝ} {F : X → E} {s Ω : Set X}
    {C₀ ρ a b t lam : ℝ} (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (ht : 0 ≤ t) (hlam : 0 < lam) (hs : s ⊆ Ω)
    (hf : MemLp f r (μ.restrict Ω)) (hF : MemLp F q (μ.restrict Ω)) :
    C₀ * (t + (ρ ^ a * (eLpNorm f r (μ.restrict s)).toReal +
        ρ ^ b * (eLpNorm F q (μ.restrict s)).toReal) / lam) ≤
      C₀ * (1 + (ρ ^ a + ρ ^ b)) *
        (t + ((eLpNorm f r (μ.restrict Ω)).toReal + (eLpNorm F q (μ.restrict Ω)).toReal) /
          lam) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  simpa only [one_mul] using mul_add_le_add_mul_add zero_le_one (by positivity) ht
    (toReal_eLpNorm_add_div_nonneg hlam.le)
    (mul_toReal_eLpNorm_add_div_le (by positivity) (by positivity) hlam hs hf hF)

/-- Every point `z` of an open set `U` is the centre of a ball `B(z, m ρ(z)) ⊆ U`, `ρ(z) > 0`. -/
private theorem exists_forall_ball_mul_subset {X : Type*} [PseudoMetricSpace X] {U : Set X}
    (hU : IsOpen U) {m : ℝ} (hm : 0 < m) :
    ∃ ρ : X → ℝ, (∀ z ∈ U, 0 < ρ z) ∧ ∀ z ∈ U, ball z (m * ρ z) ⊆ U := by
  choose! ε hε hεU using Metric.isOpen_iff.1 hU
  exact ⟨fun z => ε z / m, fun z hz => div_pos (hε z hz) hm, fun z hz => by
    rw [mul_div_cancel₀ _ hm.ne']
    exact hεU z hz⟩

namespace IsUniformlyEllipticAE

/-! ### De Giorgi's estimates -/

/-- **De Giorgi's theorem on compact sets with lower-order terms and a right-hand side under
inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.24). Let `n ≥ 1` be the dimension and
fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ ∈ (0, 1]`, depending only on
`ratio`, `n` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, and let `0 < α < α₀` with `α ≤ 2 - n/r` and
`α ≤ 1 - n/q`. Let `K` be a compact subset of an open set `Ω`, and fix a bound `κ` for `β / λ` and
`γ / λ`. There is `C > 0`, depending only on these quantities, such that the following holds. Let
`a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive sense with constants
`λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b` and `c` be measurable with
`‖b‖ ≤ β ≤ κ λ` and `|c| ≤ γ ≤ κ λ` on `Ω`, `c` of either sign, let `f ∈ Lʳ(Ω)` and
`F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`. Then the precise representative of `u` is Hölder
continuous on `K` with exponent `α` and constant

`C (‖u‖_{L²(Ω)} + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)`.

The dependence of the constant on the distance from `K` to the complement of `Ω` is explicit in
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le` in this
namespace, and it cannot be avoided
(`TauCeti.PDE.not_exists_forall_holderOnWith_preciseRepresentative_of_isCompact`). -/
theorem exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∀ (κ : ℝ) {Omega : Opens (EuclideanSpace ℝ ι)} {K : Set (EuclideanSpace ℝ ι)},
    IsCompact K → K ⊆ Omega →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      HolderOnWith (C * (√(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
          ((eLpNorm f r (mu.restrict Omega)).toReal +
            (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
        (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
      (mu := mu) ratio
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq κ {Omega K} hK hKΩ => ?_⟩
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Omega.isOpen hKΩ
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn (max (κ * R) (κ * R ^ 2)) hα hαα₀ hαr hαq
  set A := R ^ (-(Fintype.card ι : ℝ) / 2)
  set M := R ^ (2 - (Fintype.card ι : ℝ) / r) + R ^ (1 - (Fintype.card ι : ℝ) / q)
  refine ⟨C * R ^ (-(α : ℝ)) * (A + M), by positivity, fun {lam Lam a b c beta gamma f F u} h
    hratio ha hb hc hbb hcb hβ hγ hf hF hu => ?_⟩
  obtain ⟨hσβ, hσγ⟩ := mul_le_max_mul_and_mul_sq_le_max_mul h.pos hR.le hβ hγ
  refine (hhol h hratio ha hb hc hbb hcb hf hF hu hR hRK hσβ hσγ).mono_const
    (Real.toNNReal_le_toNNReal ?_)
  have hdata := mul_toReal_eLpNorm_add_div_le (μ := mu) (s := (Omega : Set (EuclideanSpace ℝ ι)))
    (A := R ^ (2 - (Fintype.card ι : ℝ) / r)) (B := R ^ (1 - (Fintype.card ι : ℝ) / q))
    (by positivity) (by positivity) h.pos subset_rfl hf hF
  rw [mul_assoc (C * _)]
  exact mul_le_mul_of_nonneg_left (mul_add_le_add_mul_add (by positivity) (by positivity)
    (Real.sqrt_nonneg _) (toReal_eLpNorm_add_div_nonneg h.pos.le) hdata) (by positivity)

/-- **Continuity of weak solutions with lower-order terms and a right-hand side under
inverse-coercive ellipticity.** Let `n ≥ 1` be the dimension, let `r ≥ 1` with `r > n/2` and let
`q > 2` with `q > n`. Let `a` be measurable and uniformly elliptic on `Ω` in the inverse-coercive
sense, let `b` and `c` be measurable and bounded on `Ω`, `c` of either sign, let `f ∈ Lʳ(Ω)` and
`F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`. Then the precise representative of `u`, which agrees with
`u` almost everywhere on `Ω`, is continuous on `Ω`. -/
theorem continuousOn_preciseRepresentative_lowerOrder_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q)
    {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : W1p mu Omega 2}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hf : MemLp f r (mu.restrict Omega)) (hF : MemLp F q (mu.restrict Omega))
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ContinuousOn (preciseRepresentative mu (W1p.value u)) Omega := by
  obtain ⟨α₀, hα₀, -, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder_of_memLp_add_divergence
      (mu := mu) (Lam / lam)
  -- Any exponent below `α₀` and both Morrey gains will do.
  obtain ⟨α, hα, hαα₀, hαr, hαq⟩ :=
    exists_pos_lt_and_lt_two_sub_div_and_lt_one_sub_div hα₀ (Nat.cast_nonneg _) hrn hqn
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  obtain ⟨C, -, hhol⟩ := hhol hr hrn hq hqn hα hαα₀ hαr.le hαq.le
    (max (beta / lam) (gamma / lam)) (isCompact_closedBall x ε) hεΩ
  have hκ : ∀ t, t / lam ≤ max (beta / lam) (gamma / lam) →
      t ≤ max (beta / lam) (gamma / lam) * lam := fun t ht => (div_le_iff₀ h.pos).1 ht
  exact (((hhol h (div_mul_cancel₀ _ h.pos.ne').ge ha hb hc hb_bound hc_bound
    (hκ _ (le_max_left _ _)) (hκ _ (le_max_right _ _)) hf hF hu).continuousOn hα).continuousAt
      (closedBall_mem_nhds x hε)).continuousWithinAt

/-- **Local boundedness on compact sets with lower-order terms and a right-hand side under
inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.17). Let `n ≥ 1` be the dimension, let
`r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, let `K` be a compact subset of an open set `Ω`,
and fix a bound `ratio` for the ellipticity ratio and a bound `κ` for `β / λ` and `γ / λ`. There is
`C > 0`, depending only on `K`, `Ω`, `ratio`, `κ`, `n`, `r`, `q` and the normalization of the
additive Haar measure `mu`, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not
necessarily symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β ≤ κ λ` and `|c| ≤ γ ≤ κ λ` on
`Ω`, `c` of either sign, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`. Then the precise representative `ū` of `u`
satisfies, at every `x ∈ K`,

`|ū(x)| ≤ C (‖u‖_{L²(Ω)} + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)`. -/
theorem exists_abs_preciseRepresentative_le_mul_add_lowerOrder_of_isCompact [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (ratio κ : ℝ)
    {Omega : Opens (EuclideanSpace ℝ ι)} {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      ∀ x ∈ K, |preciseRepresentative mu (W1p.value u) x| ≤
        C * (√(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
          ((eLpNorm f r (mu.restrict Omega)).toReal +
            (eLpNorm F q (mu.restrict Omega)).toReal) / lam) := by
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Omega.isOpen hKΩ
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le (mu := mu)
      hr hrn hq hqn ratio (max (κ * R) (κ * R ^ 2))
  set A := R ^ (-(Fintype.card ι : ℝ) / 2)
  set M := R ^ (2 - (Fintype.card ι : ℝ) / r) + R ^ (1 - (Fintype.card ι : ℝ) / q)
  refine ⟨D * (A + M), by positivity, fun {lam Lam a b c beta gamma f F u} h hratio ha hb hc hbb
    hcb hβ hγ hf hF hu x hx => ?_⟩
  have hball : ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_thickening hx R).trans ((thickening_subset_cthickening R K).trans hRK)
  have hball' : ball x (R / 2) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (by linarith)).trans hball
  obtain ⟨hσβ, hσγ⟩ := mul_le_max_mul_and_mul_sq_le_max_mul h.pos hR.le hβ hγ
  have hsqrt : √(∫ y in ball x R, W1p.value u y ^ 2 ∂mu) ≤
      √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set (Lp.memLp (W1p.value u)).integrable_sq
      (.of_forall fun _ => sq_nonneg _) (.of_forall hball))
  -- The bound holds almost everywhere on `B(x, R/2)`, hence everywhere there by continuity.
  refine ContinuousOn.le_of_ae_le (μ := mu) isOpen_ball
    ((continuousOn_preciseRepresentative_lowerOrder_of_memLp_add_divergence hr hrn hq hqn h ha hb hc
      hbb hcb hf hF hu).mono hball').abs continuousOn_const ?_ x (mem_ball_self (by positivity))
  filter_upwards [hbound h hratio ha hb hc hbb hcb
    (hf.mono_measure (Measure.restrict_mono hball le_rfl))
    (hF.mono_measure (Measure.restrict_mono hball le_rfl)) hu hR hball hσβ hσγ,
    ae_restrict_of_ae_restrict_of_subset hball' (W1p.ae_eq_preciseRepresentative u)] with y hy hyu
  rw [← hyu, mul_assoc]
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) _).trans
    (mul_add_le_add_mul_add (by positivity) (by positivity) (Real.sqrt_nonneg _)
      (toReal_eLpNorm_add_div_nonneg h.pos.le)
      (mul_toReal_eLpNorm_add_div_le (by positivity) (by positivity) h.pos hball hf hF))

/-! ### The Harnack inequalities -/

/-- **Moser's Harnack inequality on compact sets, with lower-order terms and a right-hand side,
under inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.20, with the covering argument
of the proof of Theorem 2.5). Let `n ≥ 1` be the dimension, let `r ≥ 1` with `r > n/2`, let `q > 2`
with `q > n`, let `K` be a compact subset of a connected open set `Ω`, and fix a bound `ratio` for
the ellipticity ratio and a bound `κ` for `β / λ` and `γ / λ`. There is `C > 0`, depending only on
`K`, `Ω`, `ratio`, `κ`, `n`, `r`, `q` and the normalization of the additive Haar measure `mu`, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` in the
inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily symmetric, let `b`
and `c` be measurable with `‖b‖ ≤ β ≤ κ λ` and `0 ≤ c ≤ γ ≤ κ λ` on `Ω`, let `f ∈ Lʳ(Ω)` and
`F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with `u ≥ 0` almost everywhere. Then

`u(y) ≤ C (u(x) + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)` for almost every `x, y ∈ K`.

For every `x, y ∈ K` the same holds for the precise representative of `u`: see
`exists_preciseRepresentative_le_mul_add_lowerOrder_of_isCompact` in this namespace. -/
theorem exists_ae_ae_value_le_mul_value_add_lowerOrder_of_isCompact [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (ratio κ : ℝ)
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ᵐ x ∂mu.restrict K, ∀ᵐ y ∂mu.restrict K, W1p.value u y ≤
        C * (W1p.value u x + ((eLpNorm f r (mu.restrict Omega)).toReal +
          (eLpNorm F q (mu.restrict Omega)).toReal) / lam) := by
  choose C₀ hC₀ hH using
    exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence (mu := mu)
      hr hrn hq hqn ratio
  obtain ⟨ρ, hρ, hρΩ⟩ := exists_forall_ball_mul_subset Omega.isOpen four_pos
  -- The ball form on `B(z, ρ z)` holds with the constant `C₀ (σ z)`, and the data term there is at
  -- most `M z` times the one on `Ω`.
  let σ (z : EuclideanSpace ℝ ι) : ℝ := max (κ * ρ z) (κ * ρ z ^ 2)
  let M (z : EuclideanSpace ℝ ι) : ℝ :=
    ρ z ^ (2 - (Fintype.card ι : ℝ) / r) + ρ z ^ (1 - (Fintype.card ι : ℝ) / q)
  have hM (z) (hz : z ∈ (Omega : Set (EuclideanSpace ℝ ι))) : 0 ≤ M z := by
    have := hρ z hz
    positivity
  -- The chaining lemma is applied to all pairs `(u, N)` satisfying these comparisons.
  let S : Set ((EuclideanSpace ℝ ι → ℝ) × ℝ) := {p | 0 ≤ p.2 ∧
    ∀ z ∈ (Omega : Set (EuclideanSpace ℝ ι)), (∀ᵐ x ∂mu.restrict (ball z (ρ z)), 0 ≤ p.1 x) ∧
      ∀ᵐ x ∂mu.restrict (ball z (ρ z)), ∀ᵐ y ∂mu.restrict (ball z (ρ z)),
        p.1 y ≤ C₀ (σ z) * (1 + M z) * (p.1 x + p.2)}
  obtain ⟨C, hC, hKC⟩ := hΩ.exists_ae_ae_le_mul_add_of_locally (μ := mu)
    (g := fun p : S => (p : (EuclideanSpace ℝ ι → ℝ) × ℝ).1)
    (N := fun p : S => (p : (EuclideanSpace ℝ ι → ℝ) × ℝ).2) hK hKΩ (fun p => p.property.1)
    fun z hz =>
      ⟨ball z (ρ z), ball_mem_nhds z (hρ z hz), _, mul_nonneg (hC₀ (σ z)).le
        (add_nonneg zero_le_one (hM z hz)), fun p => p.property.2 z hz⟩
  refine ⟨C, hC, fun {lam Lam a b c beta gamma f F u} h hratio ha hb hc hbb hcb hβ hγ hc0 hf hF hu
    hu0 => ?_⟩
  set N := ((eLpNorm f r (mu.restrict Omega)).toReal +
    (eLpNorm F q (mu.restrict Omega)).toReal) / lam
  have hN : 0 ≤ N := toReal_eLpNorm_add_div_nonneg h.pos.le
  refine hKC ⟨(W1p.value u, N), hN, fun z hz => ?_⟩
  have hρz := hρ z hz
  have hball := hρΩ z hz
  have hu0' := ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball (by linarith)).trans hball) hu0 (s := ball z (ρ z))
  obtain ⟨hσβ, hσγ⟩ := mul_le_max_mul_and_mul_sq_le_max_mul h.pos hρz.le hβ hγ
  refine ⟨hu0', ?_⟩
  filter_upwards [hH (σ z) h hratio ha hb hc hbb hcb hc0
    (hf.mono_measure (Measure.restrict_mono hball le_rfl))
    (hF.mono_measure (Measure.restrict_mono hball le_rfl)) hu
    (ae_restrict_of_ae_restrict_of_subset hball hu0) hball hσβ hσγ, hu0'] with x hx hx0
  exact hx.mono fun y hy => hy.trans
    (mul_add_div_le_mul_one_add_mul_add (hC₀ (σ z)).le hρz hx0 h.pos hball hf hF)

/-- **Moser's Harnack inequality on compact sets for the continuous representative, with lower-order
terms and a right-hand side, under inverse-coercive ellipticity.** Under the hypotheses of
`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_isCompact`, the
precise representative `ū` of the nonnegative weak solution `u` satisfies

`ū(y) ≤ C (ū(x) + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)` for every `x, y ∈ K`,

that is, `sup_K ū ≤ C (inf_K ū + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)`. The constant depends on the
same quantities. Unlike the almost-everywhere form, this has content on compact sets of measure
zero, for instance for two points of `Ω`. -/
theorem exists_preciseRepresentative_le_mul_add_lowerOrder_of_isCompact [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (ratio κ : ℝ)
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ∀ x ∈ K, ∀ y ∈ K, preciseRepresentative mu (W1p.value u) y ≤
        C * (preciseRepresentative mu (W1p.value u) x +
          ((eLpNorm f r (mu.restrict Omega)).toReal +
            (eLpNorm F q (mu.restrict Omega)).toReal) / lam) := by
  -- Apply the almost-everywhere form on a compact neighbourhood of `K` in `Ω`.
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK Omega.isOpen hKΩ
  obtain ⟨C, hC, hH⟩ := exists_ae_ae_value_le_mul_value_add_lowerOrder_of_isCompact (mu := mu)
    hr hrn hq hqn ratio κ hΩ hL hLΩ
  refine ⟨C + 1, by positivity, fun {lam Lam a b c beta gamma f F u} h hratio ha hb hc hbb hcb hβ
    hγ hc0 hf hF hu hu0 x hx y hy => ?_⟩
  set N := ((eLpNorm f r (mu.restrict Omega)).toReal +
    (eLpNorm F q (mu.restrict Omega)).toReal) / lam
  have hN : 0 ≤ N := toReal_eLpNorm_add_div_nonneg h.pos.le
  have hint : interior L ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := interior_subset.trans hLΩ
  refine (le_add_of_nonneg_right hN).trans <| ContinuousOn.forall_le_mul_of_ae_ae (μ := mu)
    (B := interior L) (f := fun z => W1p.value u z + N)
    (g := fun z => preciseRepresentative mu (W1p.value u) z + N)
    (((continuousOn_preciseRepresentative_lowerOrder_of_memLp_add_divergence hr hrn hq hqn h ha hb
      hc hbb hcb hf hF hu).mono hint).add continuousOn_const) isOpen_interior ?_ ?_
    y (hKL hy) x (hKL hx)
  · exact (ae_restrict_of_ae_restrict_of_subset hint (W1p.ae_eq_preciseRepresentative u)).mono
      fun z hz => congrArg (· + N) hz
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset
      (hH h hratio ha hb hc hbb hcb hβ hγ hc0 hf hF hu hu0),
      ae_restrict_of_ae_restrict_of_subset hint hu0] with z hz hz0
    filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hz] with w hw
    linarith

/-- **Moser's weak Harnack inequality on compact sets, with lower-order terms and a right-hand
side, under inverse-coercive ellipticity** (Gilbarg–Trudinger, Theorem 8.18, with a covering
argument). Let `n ≥ 1` be the dimension, let `r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, let
`s > 0` with `(n - 2) s < n`, let `K` be a compact subset of a connected open set `Ω`, and fix a
bound `ratio` for the ellipticity ratio and a bound `κ` for `β / λ` and `γ / λ`. There is `C > 0`,
depending only on `K`, `Ω`, `ratio`, `κ`, `n`, `r`, `q`, `s` and the normalization of the additive
Haar measure `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on
`Ω` in the inverse-coercive sense with constants `λ, Λ`, `Λ ≤ ratio · λ`, not necessarily
symmetric, let `b` and `c` be measurable with `‖b‖ ≤ β ≤ κ λ` and `0 ≤ c ≤ γ ≤ κ λ` on `Ω`, let
`f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ f + ∂ᵢFⁱ`, that is `∫_Ω f v - ∫_Ω ⟪F, ∇v⟫ ≤ a(u, v)` for every
nonnegative `v ∈ H¹₀(Ω)`, with `u ≥ 0` almost everywhere. Then `u^s` is integrable on `K` and

`(⨍_K u^s)^{1/s} ≤ C (u(x) + (‖f‖_{Lʳ(Ω)} + ‖F‖_{L^q(Ω)}) / λ)` for almost every `x ∈ K`. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_isCompact [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (ratio κ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)} (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      beta ≤ κ * lam → gamma ≤ κ * lam →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
              energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      IntegrableOn (fun y => W1p.value u y ^ s) K mu ∧ ∀ᵐ x ∂mu.restrict K,
        (⨍ y in K, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + ((eLpNorm f r (mu.restrict Omega)).toReal +
            (eLpNorm F q (mu.restrict Omega)).toReal) / lam) := by
  choose C₀ hC₀ hH using
    exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) hr hrn hq hqn ratio (hs := hs) (hsn := hsn)
  obtain ⟨ρ, hρ, hρΩ⟩ := exists_forall_ball_mul_subset Omega.isOpen two_pos
  -- The ball form on `B(z, ρ z)` holds with the constant `C₀ (σ z)`, and the data term there is at
  -- most `M z` times the one on `Ω`.
  let σ (z : EuclideanSpace ℝ ι) : ℝ := max (κ * ρ z) (κ * ρ z ^ 2)
  let M (z : EuclideanSpace ℝ ι) : ℝ :=
    ρ z ^ (2 - (Fintype.card ι : ℝ) / r) + ρ z ^ (1 - (Fintype.card ι : ℝ) / q)
  have hM (z) (hz : z ∈ (Omega : Set (EuclideanSpace ℝ ι))) : 0 ≤ M z := by
    have := hρ z hz
    positivity
  -- The chaining lemma is applied to all pairs `(u, N)` satisfying these bounds.
  let S : Set ((EuclideanSpace ℝ ι → ℝ) × ℝ) := {p | 0 ≤ p.2 ∧
    ∀ z ∈ (Omega : Set (EuclideanSpace ℝ ι)), (∀ᵐ x ∂mu.restrict (ball z (ρ z)), 0 ≤ p.1 x) ∧
      IntegrableOn (fun x => p.1 x ^ s) (ball z (ρ z)) mu ∧ ∀ᵐ x ∂mu.restrict (ball z (ρ z)),
        (⨍ y in ball z (ρ z), p.1 y ^ s ∂mu) ^ s⁻¹ ≤ C₀ (σ z) * (1 + M z) * (p.1 x + p.2)}
  obtain ⟨C, hC, hKC⟩ := hΩ.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_locally (μ := mu)
    (v := fun p : S => (p : (EuclideanSpace ℝ ι → ℝ) × ℝ).1)
    (N := fun p : S => (p : (EuclideanSpace ℝ ι → ℝ) × ℝ).2) hs hK hKΩ (fun p => p.property.1)
    fun z hz =>
      ⟨ball z (ρ z), ball_mem_nhds z (hρ z hz), measure_ball_lt_top.ne, _, mul_nonneg (hC₀ (σ z)).le
        (add_nonneg zero_le_one (hM z hz)), fun p => p.property.2 z hz⟩
  refine ⟨C, hC, fun {lam Lam a b c beta gamma f F u} h hratio ha hb hc hbb hcb hβ hγ hc0 hf hF hu
    hu0 => ?_⟩
  set N := ((eLpNorm f r (mu.restrict Omega)).toReal +
    (eLpNorm F q (mu.restrict Omega)).toReal) / lam
  have hN : 0 ≤ N := toReal_eLpNorm_add_div_nonneg h.pos.le
  refine hKC ⟨(W1p.value u, N), hN, fun z hz => ?_⟩
  have hρz := hρ z hz
  have hball := hρΩ z hz
  have hu0' := ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball (by linarith)).trans hball) hu0 (s := ball z (ρ z))
  obtain ⟨hσβ, hσγ⟩ := mul_le_max_mul_and_mul_sq_le_max_mul h.pos hρz.le hβ hγ
  obtain ⟨hint, hae⟩ := hH (σ z) h hratio ha hb hc hbb hcb hc0
    (hf.mono_measure (Measure.restrict_mono hball le_rfl))
    (hF.mono_measure (Measure.restrict_mono hball le_rfl)) hu
    (ae_restrict_of_ae_restrict_of_subset hball hu0) hball hσβ hσγ
  refine ⟨hu0', hint, ?_⟩
  filter_upwards [hae, hu0'] with x hx hx0
  exact hx.trans (mul_add_div_le_mul_one_add_mul_add (hC₀ (σ z)).le hρz hx0 h.pos hball hf hF)

end IsUniformlyEllipticAE

end TauCeti.PDE
