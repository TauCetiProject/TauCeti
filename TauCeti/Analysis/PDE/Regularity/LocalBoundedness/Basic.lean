/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.DeGiorgiClass
import TauCeti.Analysis.PDE.Caccioppoli.Truncation
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Iteration

/-!
# Local boundedness of weak subsolutions (De Giorgi)

Let `a` be measurable and uniformly elliptic on `Ω ⊆ ℝⁿ` with constants `0 < λ ≤ Λ`, and let
`u ∈ H¹(Ω)` be a weak subsolution of the divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0` in `Ω`,

meaning `a(u, v) ≤ 0` for every nonnegative `v ∈ H¹₀(Ω)`. This file proves De Giorgi's local
boundedness theorem: on every ball `B(x₀, R) ⊆ Ω` and above every level `k`,

`u ≤ k + D R^{-n/2} ‖(u - k)⁺‖_{L²(B(x₀, R))}` almost everywhere on `B(x₀, R/2)`,

with `D` depending on `λ`, `Λ`, the dimension `n ≥ 1` and the normalization of the additive
Haar measure used for the `L²` norm. No regularity of the coefficients beyond measurability
is used. This is the first half of the De Giorgi–Nash–Moser theorem; Hölder continuity is the
second.

The `_of_local_subsolution` and `_of_local_solution` forms allow an ambient Sobolev function
while requiring the coefficient hypotheses and the weak equation only on the selected ball,
with no assumptions on the coefficients or equation outside that ball.

Weak subsolutions belong to De Giorgi's class `TauCeti.PDE.CaccioppoliAbove` at every level with
`A = (2Λ/λ)²` and `B = 0` (`TauCeti.PDE.UniformlyEllipticOn.caccioppoliAbove`). The abstract
De Giorgi classes and dyadic iteration live in
`TauCeti.Analysis.PDE.Regularity.LocalBoundedness.DeGiorgiClass` and
`TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Iteration`; the generalization to equations
with lower-order terms is in `TauCeti.Analysis.PDE.Regularity.LocalBoundedness.LowerOrder`.

The `L²` norm on the right can be replaced by any `Lᵖ` norm with `0 < p ≤ 2`, at the cost of
the scaling exponent `-n/2` becoming `-n/p`:

`u ≤ k + D R^{-n/p} ‖(u - k)⁺‖_{Lᵖ(B(x₀, R))}` almost everywhere on `B(x₀, R/2)`.

Small `p` is what Moser's proof of the Harnack inequality needs, where the supremum bound for
subsolutions is matched with an infimum bound for supersolutions through a small positive power.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.setIntegral_sq_mul_max_sub_sq_le`: the energy recursion for
  weak subsolutions.
* `TauCeti.PDE.UniformlyEllipticOn.caccioppoliAbove`: weak subsolutions belong to De Giorgi's
  class above every level.
* `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le`:
  local boundedness of weak subsolutions on a ball, under a Sobolev inequality with exponent
  `q > 2` and constant `S` on that ball, with a constant homogeneous in `S`.
* `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral`: the scale-invariant bound
  `u ≤ k + D R^{-n/2} ‖(u - k)⁺‖_{L²(B(x₀, R))}` in every dimension `n ≥ 1`.
* `TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral`: the two-sided bound
  `|u| ≤ D R^{-n/2} ‖u‖_{L²(B(x₀, R))}` for weak solutions.
* `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le`: local
  boundedness of weak subsolutions with the `Lᵖ` norm of `(u - k)⁺`, `0 < p ≤ 2`, on the right,
  under a Sobolev inequality on every ball inside `Ω`.
* `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow`: the bound
  `u ≤ k + D R^{-n/p} ‖(u - k)⁺‖_{Lᵖ(B(x₀, R))}` in every dimension `n ≥ 1`.
* `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution`: local
  boundedness in `Lᵖ` with coefficient and subsolution hypotheses only on `B(x₀, R)`.
* `TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_local_solution`: the
  two-sided local bound in `L²` with coefficient and solution hypotheses only on `B(x₀, R)`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali
  multipli regolari*, Mem. Accad. Sci. Torino (1957).
* Q. Han, F. Lin, *Elliptic Partial Differential Equations*, Chapter 4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 8.
-/

public section

noncomputable section

open MeasureTheory Matrix Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private theorem value_restrictL_ae_ball_half_and_setIntegral_comp_eq
    {Omega : Opens (EuclideanSpace ℝ ι)} (u : W1p mu Omega 2) {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
    (hball : Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (f : ℝ → ℝ) :
    let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    (W1p.value (W1p.restrictL (U := U) hball u) =ᵐ[mu.restrict (Metric.ball x₀ (R / 2))]
      W1p.value u) ∧
      ∫ x in Metric.ball x₀ R, f (W1p.value (W1p.restrictL (U := U) hball u) x) ∂mu =
        ∫ x in Metric.ball x₀ R, f (W1p.value u x) ∂mu := by
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hw : W1p.value (W1p.restrictL (U := U) hball u) =ᵐ[mu.restrict (Metric.ball x₀ R)]
      W1p.value u :=
    W1p.value_restrictL_ae (U := U) hball u
  have hhalf : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ R := fun x hx =>
    Metric.mem_ball.2 (by linarith [Metric.mem_ball.1 hx, @dist_nonneg _ _ x x₀])
  exact ⟨ae_restrict_of_ae_restrict_of_subset hhalf hw,
    integral_congr_ae (hw.mono fun _ hx => congrArg f hx)⟩

/-! ### Local boundedness of weak subsolutions and solutions in `L²` -/

section L2

variable {Omega : Opens (EuclideanSpace ℝ ι)} [DecidableEq ι]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- **De Giorgi's energy recursion for weak subsolutions.** Let `a` be measurable and uniformly
elliptic on `Ω` with constants `0 < λ ≤ Λ`, and suppose that `W^{1,2}_0(Ω)` satisfies a Sobolev
inequality `‖v‖_q ≤ S ‖∇v‖₂` for some exponent `q ≥ 2`. Let `u ∈ H¹(Ω)` be a weak subsolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0`, that is `a(u, v) ≤ 0` for every nonnegative `v ∈ H¹₀(Ω)`. Take levels
`k < l` with `(u - k)⁺ ∈ L²(Ω)`, and a smooth `ψ` compactly supported in `Ω` with
`‖∇ψ‖ ≤ G`. Then, writing `I = ∫_{Ω ∩ supp ψ} ((u - k)⁺)²`,

`∫_Ω ψ² ((u - l)⁺)² ≤ 2 (1 + (2Λ/λ)²) S² G² · I · (I / (l - k)²)^{1 - 2/q}`.

This is `TauCeti.PDE.setIntegral_sq_mul_max_sub_sq_le_of_caccioppoli` with the Caccioppoli
inequality for truncations of subsolutions. -/
theorem UniformlyEllipticOn.setIntegral_sq_mul_max_sub_sq_le
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {q : ℝ≥0∞} (hq : 2 ≤ q) {S : ℝ≥0}
    (hS : ∀ v ∈ w1p0Submodule mu Omega 2,
      eLpNorm (W1p.value v) q (mu.restrict Omega) ≤ S * ‖W1p.gradient v‖ₑ)
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0)
    {k l : ℝ} (hkl : k < l)
    (hwLp : MemLp (fun x => max (W1p.value u x - k) 0) 2 (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ ι))) {G : ℝ}
    (hG : ∀ x, ‖∇ ψ x‖ ≤ G) :
    ∫ x in Omega, ψ x ^ 2 * max (W1p.value u x - l) 0 ^ 2 ∂mu ≤
      2 * (1 + (2 * Lam / lam) ^ 2) * S ^ 2 * G ^ 2 *
        (∫ x in (Omega : Set (EuclideanSpace ℝ ι)) ∩ tsupport ψ,
          max (W1p.value u x - k) 0 ^ 2 ∂mu) *
        ((∫ x in (Omega : Set (EuclideanSpace ℝ ι)) ∩ tsupport ψ,
          max (W1p.value u x - k) 0 ^ 2 ∂mu) / (l - k) ^ 2) ^ (1 - 2 / q.toReal) := by
  have hcacc := h.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_of_nonpos ha hu
    (W1p.memLp_posPartAbove_of_le u hkl.le hwLp) hψ hcpt hts
  refine (setIntegral_sq_mul_max_sub_sq_le_of_caccioppoli hq hS hkl hwLp hψ hcpt hts hG
    (sq_nonneg (2 * Lam / lam)) (B := 0) ?_).trans_eq (by ring)
  simpa only [zero_mul, add_zero] using hcacc

/-- Weak subsolutions of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0` belong to De Giorgi's class above every level, with
`A = (2Λ/λ)²` and `B = 0`. -/
theorem UniformlyEllipticOn.caccioppoliAbove
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) (k : ℝ) :
    CaccioppoliAbove u k ((2 * Lam / lam) ^ 2) 0 := by
  refine .intro fun l _ hl ψ hψ hcpt hts => ?_
  rw [zero_mul, add_zero]
  exact h.setIntegral_sq_mul_norm_gradient_posPartAbove_sq_le_of_nonpos ha hu hl hψ hcpt hts

/-- **Local boundedness of weak subsolutions under a Sobolev inequality (De Giorgi).** Fix
ellipticity constants `λ, Λ` and an exponent `q > 2`, and let `α = 1 - 2/q`. There is `D > 0`,
depending only on these (and the dimension), such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a weak
subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0`, that is `a(u, v) ≤ 0` for every nonnegative `v ∈ H¹₀(Ω)`.
If `B(x₀, R) ⊆ Ω` and `‖v‖_q ≤ S ‖∇v‖₂` for every `v ∈ W^{1,2}_0(B(x₀, R))`, then for every
level `k`,

`u ≤ k + D S^{1/α} R^{-1/α} (∫_{B(x₀, R)} ((u - k)⁺)²)^{1/2}` almost everywhere on `B(x₀, R/2)`.

The Sobolev inequality is only needed on the ball itself, so `S` may depend on the ball, and `D`
does not depend on `S`. This is what makes the bound scale-invariant: on `B(x₀, R)` the Sobolev
inequality for sets of finite measure holds with `S` a multiple of `R ^ (1 - n (1/2 - 1/q))`,
and `S^{1/α} R^{-1/α}` is then a multiple of `R^{-n/2}`; in every dimension that bound is
`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral`.

No regularity of the coefficients beyond measurability, and no boundary condition on `u`, is
assumed. Restricting `u` to the ball, which has finite measure, makes `(u - k)⁺` square
integrable. -/
theorem exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le
    {q : ℝ≥0∞} (hq : 2 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {S : ℝ≥0} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ}, 0 < S →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      0 < R → Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ v ∈ w1p0Submodule mu ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2,
        eLpNorm (W1p.value v) q (mu.restrict (Metric.ball x₀ R)) ≤ S * ‖W1p.gradient v‖ₑ) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * (S : ℝ) ^ (1 - 2 / q.toReal)⁻¹ * R ^ (-(1 - 2 / q.toReal)⁻¹) *
          √(∫ x in Metric.ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hmain⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_memLp (mu := mu) hq
  refine ⟨D * (1 + (2 * Lam / lam) ^ 2) ^ (2 * (1 - 2 / q.toReal))⁻¹, by positivity,
    fun {S Omega a u k x₀ R} _ h ha hu _ hball hS => ?_⟩
  set U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have : IsFiniteMeasure (mu.restrict U) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨hw, hint⟩ := value_restrictL_ae_ball_half_and_setIntegral_comp_eq u hball
    fun t => max (t - k) 0 ^ 2
  have hbound := hmain (sq_nonneg (2 * Lam / lam)) le_rfl le_rfl hS
    ((h.mono_set hball).caccioppoliAbove (ha.mono_measure (Measure.restrict_mono hball le_rfl))
      (energyFormH1_restrictL_nonpos hU hu) k).caccioppoliAboveLinear
    ((Lp.memLp _).sub (memLp_const k)).pos_part subset_rfl
  filter_upwards [hbound, hw] with x hx hwx
  rw [mul_zero, add_zero, zero_mul, add_zero] at hx
  rwa [← hwx, ← hint]

/-- **Local boundedness of weak subsolutions (De Giorgi).** In every dimension `n ≥ 1` there is
`D > 0`, depending on `λ`, `Λ`, the dimension and the normalization of the additive Haar measure
`mu`, such that for every measurable, uniformly elliptic `a` on `Ω` with constants `λ, Λ`, every
weak subsolution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0`, every level `k` and every ball
`B(x₀, R) ⊆ Ω`,

`u ≤ k + D R^{-n/2} (∫_{B(x₀, R)} ((u - k)⁺)²)^{1/2}` almost everywhere on `B(x₀, R/2)`.

This is `TauCeti.PDE.exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_of_caccioppoli`
with the Caccioppoli inequality for truncations of subsolutions, which holds at every level with
`A = (2Λ/λ)²` and `B = 0`. -/
theorem exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral [Nonempty ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      0 < R → Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in Metric.ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hmain⟩ :=
    exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_of_caccioppoli (mu := mu)
  refine ⟨D * (1 + (2 * Lam / lam) ^ 2) ^ Fintype.card ι, by positivity,
    fun {Omega a u k x₀ R} h ha hu hR hball => ?_⟩
  have hU : (⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega :=
    hball
  have hbound := hmain (k := k) hball (sq_nonneg (2 * Lam / lam)) le_rfl hR
    ((h.mono_set hball).caccioppoliAbove (ha.mono_measure (Measure.restrict_mono hball le_rfl))
      (energyFormH1_restrictL_nonpos hU hu) k)
  rwa [zero_mul, add_zero] at hbound

/-- **Local boundedness of weak solutions (De Giorgi).** In every dimension `n ≥ 1` there is
`D > 0`, depending on `λ`, `Λ`, the dimension and the normalization of the additive Haar measure
`mu`, such that for every measurable, uniformly elliptic `a` on `Ω` with constants `λ, Λ`, every
weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = 0`, that is `a(u, v) = 0` for every `v ∈ H¹₀(Ω)`,
and every ball `B(x₀, R) ⊆ Ω`,

`|u| ≤ D R^{-n/2} ‖u‖_{L²(B(x₀, R))}` almost everywhere on `B(x₀, R/2)`.

This is the two-sided form of `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral`,
obtained by applying it at the level `0` to the weak subsolutions `u` and `-u`. -/
theorem exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral [Nonempty ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      0 < R → Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in Metric.ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := lam) (Lam := Lam)
  refine ⟨D, hD, fun {Omega a u x₀ R} h ha hu hR hball => ?_⟩
  -- `-u` is a weak solution too.
  have hu' : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (-u) (v : W1p mu Omega 2) = 0 := fun v => by
    rw [energyFormH1_neg_left, hu v, neg_zero]
  exact ae_abs_value_le_mul_sqrt_setIntegral_of_ae_value_le (by positivity) hball
    (by simpa only [zero_add, sub_zero] using
      hbound (k := 0) h ha (fun v _ => (hu v).le) hR hball)
    (by simpa only [zero_add, sub_zero] using
      hbound (k := 0) h ha (fun v _ => (hu' v).le) hR hball)

end L2

/-! ### Local boundedness in terms of `Lᵖ` norms -/

section SubsolutionLp

variable [DecidableEq ι] {lam Lam : ℝ}

/-- **Local boundedness of weak subsolutions in `Lᵖ` under a Sobolev inequality (De Giorgi).**
Fix ellipticity constants `λ, Λ`, an exponent `q > 2`, a constant `S` and `0 < p ≤ 2`. There is
`D > 0`, depending only on these (and the dimension), such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, suppose that `‖v‖_q ≤ S ‖∇v‖₂`
for every `v ∈ W^{1,2}_0(B)` and every ball `B ⊆ Ω`, and let `u ∈ H¹(Ω)` be a weak subsolution
of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0`. Then for every level `k` and every ball `B(x₀, R) ⊆ Ω`,

`u ≤ k + D R^{-2/(α p)} (∫_{B(x₀, R)} ((u - k)⁺)ᵖ)^{1/p}` almost everywhere on `B(x₀, R/2)`,

where `α = 1 - 2/q`. It follows from
`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le`
on every ball inside `Ω`, which is why the Sobolev inequality is assumed on all of them. -/
theorem exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le {q : ℝ≥0∞}
    (hq : 2 < q) (S : ℝ≥0) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ y s, Metric.ball y s ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ v ∈ w1p0Submodule mu ⟨Metric.ball y s, Metric.isOpen_ball⟩ 2,
          eLpNorm (W1p.value v) q (mu.restrict (Metric.ball y s)) ≤ S * ‖W1p.gradient v‖ₑ) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(2 * (1 - 2 / q.toReal)⁻¹ / p)) *
          (∫ x in Metric.ball x₀ R, max (W1p.value u x - k) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le (mu := mu)
      (lam := lam) (Lam := Lam) hq
  -- Enlarge `S` to the positive constant `S + 1`.
  obtain ⟨C, hC, hmain⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_ball (mu := mu)
      (-(1 - 2 / q.toReal)⁻¹) (D * ((S + 1 : ℝ≥0) : ℝ) ^ (1 - 2 / q.toReal)⁻¹)
      (by positivity) hp hp2
  refine ⟨C, hC, fun {Omega a u k x₀ R} h ha hS hu hball => ?_⟩
  have := hmain (u := u) (k := k) hball fun y s hs hsub =>
    hbound (S := S + 1) (by positivity) h ha hu hs (hsub.trans hball) fun v hv =>
      (hS y s (hsub.trans hball) v hv).trans (by gcongr; exact le_self_add)
  rwa [mul_neg, neg_div] at this

/-- **Local boundedness of weak subsolutions in `Lᵖ` (De Giorgi).** Let `0 < p ≤ 2`. In every
dimension `n ≥ 1` there is `D > 0`, depending on `λ`, `Λ`, `p`, the dimension and the
normalization of the additive Haar measure `mu`, such that for every measurable, uniformly
elliptic `a` on `Ω` with constants `λ, Λ`, every weak subsolution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0`, every level `k` and every ball `B(x₀, R) ⊆ Ω`,

`u ≤ k + D R^{-n/p} (∫_{B(x₀, R)} ((u - k)⁺)ᵖ)^{1/p}` almost everywhere on `B(x₀, R/2)`.

At `p = 2` this is `TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral`; small
`p` is the form in which local boundedness enters Moser's Harnack inequality. -/
theorem exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow [Nonempty ι] {p : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in Metric.ball x₀ R, max (W1p.value u x - k) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨C, hC, hmain⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_ball (mu := mu)
      (-(Fintype.card ι : ℝ) / 2) D hD.le hp hp2
  refine ⟨C, hC, fun {Omega a u k x₀ R} h ha hu hball => ?_⟩
  have := hmain (u := u) (k := k) hball fun y s hs hsub => hbound h ha hu hs (hsub.trans hball)
  rwa [show 2 * (-(Fintype.card ι : ℝ) / 2) / p = -(Fintype.card ι : ℝ) / p by ring] at this

/-- **Local boundedness with hypotheses only on the ball.** For every `0 < p ≤ 2` and every
positive dimension,
the coefficients need be elliptic and measurable only on `B(x₀, R)`, and the restriction of
`u` to that ball need be a weak subsolution only there. The bound applies to the original
ambient-domain representative of `u`; its constant is independent of the radius. -/
theorem exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution
    [Nonempty ι] {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
      (hball : Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι))),
      let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
      let uU : W1p mu U 2 := W1p.restrictL hball u
      UniformlyEllipticOn (Metric.ball x₀ R) a lam Lam →
      AEStronglyMeasurable a (mu.restrict (Metric.ball x₀ R)) →
      (∀ v : W1p0 mu U 2,
        (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) →
          energyFormH1 a 0 0 uU (v : W1p mu U 2) ≤ 0) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in Metric.ball x₀ R, max (W1p.value u x - k) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow (mu := mu)
      (lam := lam) (Lam := Lam) hp hp2
  refine ⟨D, hD, ?_⟩
  intro Omega a u k x₀ R hball U uU h ha hu
  obtain ⟨hw, hint⟩ := value_restrictL_ae_ball_half_and_setIntegral_comp_eq u hball
    fun t => max (t - k) 0 ^ p
  filter_upwards [hbound (u := uU) (k := k) h ha hu Subset.rfl, hw] with x hx hwx
  rwa [← hwx, ← hint]

/-- **The two-sided local bound with hypotheses only on the ball.** A weak solution after
restriction to `B(x₀, R)` satisfies the scale-invariant absolute-value estimate on its half
ball, without ellipticity, measurability or the equation being required outside the ball. -/
theorem exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_local_solution
    [Nonempty ι] :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
      (hball : Metric.ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι))),
      let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
      let uU : W1p mu U 2 := W1p.restrictL hball u
      UniformlyEllipticOn (Metric.ball x₀ R) a lam Lam →
      AEStronglyMeasurable a (mu.restrict (Metric.ball x₀ R)) →
      (∀ v : W1p0 mu U 2, energyFormH1 a 0 0 uU (v : W1p mu U 2) = 0) →
      ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in Metric.ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := lam) (Lam := Lam)
  refine ⟨D, hD, ?_⟩
  intro Omega a u x₀ R hball U uU h ha hu
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 (by linarith : R / 2 ≤ 0)]
  obtain ⟨hw, hint⟩ := value_restrictL_ae_ball_half_and_setIntegral_comp_eq u hball (· ^ 2)
  filter_upwards [hbound (u := uU) h ha hu hR Subset.rfl, hw] with x hx hwx
  rwa [← hwx, ← hint]

end SubsolutionLp

end PDE

end TauCeti
