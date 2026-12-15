/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ReifenbergSpreading
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.MeasureTheory.Covering.LevelSetDecay.MaximalFunction
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The global `W^{1,p}` estimate on Reifenberg-flat domains, `p > 2`

Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat
(`Set.IsReifenbergFlat`), let `a` be measurable and uniformly elliptic on `Ω` with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, with mean oscillation at most `δ λ`
relative to `Ω` on every ball of radius at most `R₀`, and let `u ∈ H¹₀(Ω)` be a weak solution of
the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`,

with `G ∈ Lᵖ(Ω)`, `2 < p < ∞` (so `G ∈ L²(Ω)`, `Ω` having finite measure). This file proves that
`∇u ∈ Lᵖ(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} + |Ω|^(1/p) |B(0, R₀)|^(-1/2) ‖∇u‖_{L²(Ω)})`

(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat`), and, by the energy
estimate,

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖G‖_{Lᵖ(Ω)}`

(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`), where `C` and
`δ > 0` depend only on `n`, `p`, `λ` and `Λ`: the scale `R₀` and the measure of `Ω` enter only
through the dimensionless factors displayed. Nothing is assumed about the integrability of `∇u`
beyond `L²`: the membership `∇u ∈ Lᵖ(Ω)` is part of the conclusion. This is the theorem of Byun and
Wang for coefficients of small mean oscillation on Reifenberg-flat domains. A domain with `C¹`
graph boundary and compact frontier is `(δ, R)`-Reifenberg flat for every `δ > 0` and some `R > 0`
(`Set.HasC1GraphBoundary.exists_isReifenbergFlat`), so the estimates apply to such a domain of
finite measure whenever the coefficients have mean oscillation at most `δ λ` below some radius.
The mean oscillation hypothesis at level `δ` implies it at every larger level
(`TauCeti.PDE.forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le`).

## Normalization by the ellipticity constant

Dividing `a` and `G` by `λ` does not change the weak solutions. It turns the ellipticity constants
into `1, Λ / λ` and the mean oscillation bound `δ λ` into `δ`
(`TauCeti.PDE.forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le_of_le_mul`; all the
coefficient hypotheses together are normalized by the `TauCeti.PDE` lemma
`uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul`). So
both estimates hold with `C` and `δ` depending on `λ` and `Λ` only through a bound `ratio` for
`Λ / λ`, once the datum enters as `‖G‖_{Lᵖ(Ω)} / λ`:

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} / λ + |Ω|^(1/p) |B(0, R₀)|^(-1/2) ‖∇u‖_{L²(Ω)})`

(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul`) and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖G‖_{Lᵖ(Ω)} / λ`

(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat_of_le_mul`).

## The argument

Let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)` be the centred maximal functions of the squared
gradient and datum, extended by zero outside `Ω`, and let `q = p / 2 > 1`.

* **Spreading.** On a Reifenberg-flat domain the level sets of `f` spread at every ball centred
  in `Ω` of radius at most `R₀ / 80`
  (`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat`): for some
  `N > 1`, if `f(y) ≤ t` and `g(y) ≤ δ λ² t` at a point `y` of the ball, then `{f > N t}` fills
  less than a fraction `ε` of it. Read at the heights `t = Nᵏ s`, this is the spreading
  hypothesis of the `Lᵖ` bound of the covering lemma (`TauCeti.setLIntegral_rpow_le_of_forall_ball`)
  for the rescaled functions `f / s` and `g / (δ λ² s)`, with `S = Ω`, whose density at its
  points is that of a Reifenberg-flat set
  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_of_le_half`). The
  maximal-function form of this bound is
  `TauCeti.setLIntegral_enorm_rpow_le_of_forall_measure_lt`.
* **Normalization.** By the maximal inequality of weak type `(1, 1)`, `|{f > N s}|` is at most
  `4ⁿ⁺¹ ‖∇u‖²_{L²(Ω)} / (N s)`, which is below `ε |B(0, R₀ / 80)|` for
  `s = c ‖∇u‖²_{L²(Ω)} / |B(0, R₀)|` with `c` depending only on `n` and `ε`. The covering lemma
  then bounds `∫_Ω f^q` by `C (s^q |Ω| + ∫_Ω g^q)`
  (`TauCeti.eLpNorm_le_of_forall_setLIntegral_le` carries out the normalization).
* **Back to the gradient.** Lebesgue's differentiation theorem gives `‖∇u‖² ≤ f` almost everywhere
  on `Ω` (`TauCeti.ae_enorm_le_maximalFunction`), and the strong-type maximal inequality bounds
  `∫ g^q` by a multiple of `‖G‖ᵖ_{Lᵖ(Ω)}` (`TauCeti.lintegral_rpow_maximalFunction_le`). Taking
  `p`-th roots gives the first estimate, and the energy estimate
  `‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)}` the second.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5 and its proof.
* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The choice `ε = 8^{-(n+1)} / (2 · 4ⁿ⁺¹ m)` of the covering fraction gives
`4ⁿ⁺¹ ε c⁻¹ m = 1/2 < 1` for the density `c = 8^{-(n+1)}`. -/
private theorem four_pow_mul_ofReal_div_ofReal_mul_lt_one (n : ℕ) {m : ℝ} (hm : 0 < m) :
    4 ^ (n + 1) * ENNReal.ofReal ((1 / 8) ^ (n + 1) / (2 * 4 ^ (n + 1) * m)) /
      ENNReal.ofReal ((1 / 8) ^ (n + 1)) * ENNReal.ofReal m < 1 := by
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
  field_simp
  norm_num

/-- **The small mean oscillation hypothesis is monotone in `δ`.** If on every ball of radius at
most `R₀` some constant matrix `A`, uniformly elliptic on `Ω` with constants `λ, Λ`, has
`⨍_B 1_Ω ‖a - A‖ ≤ δ λ`, with `0 ≤ λ`, then the same holds with any `δ' ≥ δ` in place of `δ`. -/
theorem forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Omega : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam Lam R₀ δ δ' : ℝ} (hlam : 0 ≤ lam) (hδ : δ ≤ δ')
    (hosc : ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix ι ι ℝ,
      UniformlyEllipticOn Omega (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, Omega.indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) :
    ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix ι ι ℝ,
      UniformlyEllipticOn Omega (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, Omega.indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ' * lam :=
  fun z ρ hρ hρR => (hosc z ρ hρ hρR).imp fun _ hA =>
    ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_right hδ hlam)⟩

/-- **The small mean oscillation hypothesis, normalized by `λ`.** If on every ball of radius at
most `R₀` some constant matrix `A`, uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`,
has `⨍_B 1_Ω ‖a - A‖ ≤ δ λ`, then on every such ball the matrix `λ⁻¹ A` is uniformly elliptic on
`Ω` with constants `1, ratio` and has `⨍_B 1_Ω ‖λ⁻¹ a - λ⁻¹ A‖ ≤ δ`. -/
theorem forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le_of_le_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Omega : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam ratio R₀ δ : ℝ} (hratio : Lam ≤ ratio * lam)
    (hosc : ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix ι ι ℝ,
      UniformlyEllipticOn Omega (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, Omega.indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) :
    ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix ι ι ℝ,
      UniformlyEllipticOn Omega (fun _ => A) 1 ratio ∧
        ⨍ w in ball z ρ, Omega.indicator
          (fun w => ‖matrixBilinearForm ((lam⁻¹ • a) w) - matrixBilinearForm A‖) w ≤ δ := by
  intro z ρ hρ hρR
  obtain ⟨A, hA, havg⟩ := hosc z ρ hρ hρR
  have hlam := hA.pos
  refine ⟨lam⁻¹ • A, hA.inv_smul_of_le_mul hratio, ?_⟩
  have hnorm : ∀ w, ‖matrixBilinearForm ((lam⁻¹ • a) w) - matrixBilinearForm (lam⁻¹ • A)‖ =
      lam⁻¹ * ‖matrixBilinearForm (a w) - matrixBilinearForm A‖ := fun w => by
    -- Compute the norms in `EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι`, where `norm_smul` is
    -- available; for bilinear forms the scalar-multiplication classes are slow to infer.
    rw [norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub,
      norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub, Pi.smul_apply, ← map_sub, ← map_sub,
      ← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  simp only [hnorm, indicator_const_mul, average_const_mul]
  rw [inv_mul_le_iff₀ hlam, mul_comm]
  exact havg

/-- **The coefficient hypotheses, normalized by `λ`.** If `a` is uniformly elliptic on `Ω` with
constants `λ ≤ Λ ≤ ratio · λ`, `μ`-a.e. strongly measurable, and on every ball of radius at most
`R₀` has mean oscillation at most `δ λ` relative to some constant matrix uniformly elliptic on `Ω`
with the same constants, then `λ⁻¹ a` satisfies the same hypotheses with constants `1, ratio` and
mean oscillation at most `δ · 1`. These are the hypotheses of the global estimates at `λ = 1`. -/
theorem uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Omega : Set (EuclideanSpace ℝ ι)}
    {μ : Measure (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam Lam ratio R₀ δ : ℝ} (ha : UniformlyEllipticOn Omega a lam Lam)
    (hratio : Lam ≤ ratio * lam) (ham : AEStronglyMeasurable a μ)
    (hosc : ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix ι ι ℝ,
      UniformlyEllipticOn Omega (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, Omega.indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) :
    UniformlyEllipticOn Omega (lam⁻¹ • a) 1 ratio ∧ AEStronglyMeasurable (lam⁻¹ • a) μ ∧
      ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix ι ι ℝ,
        UniformlyEllipticOn Omega (fun _ => A) 1 ratio ∧
          ⨍ w in ball z ρ, Omega.indicator
            (fun w => ‖matrixBilinearForm ((lam⁻¹ • a) w) - matrixBilinearForm A‖) w ≤ δ * 1 :=
  ⟨ha.inv_smul_of_le_mul hratio, ham.const_smul lam⁻¹, by
    simpa only [mul_one] using
      forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le_of_le_mul hratio hosc⟩

/-- Dividing the coefficient matrix and the datum by `λ ≠ 0` does not change the weak solutions
of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `H¹₀(Ω)`. -/
private theorem energyFormH1_inv_smul_eq {lam : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    (v : W1p0 volume Omega 2) :
    energyFormH1 (lam⁻¹ • a) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
      ∫ x in Omega, ⟪(lam⁻¹ • G) x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ := by
  have h := energyFormH1_smul_coefficients a 0 0 lam⁻¹ (u : W1p volume Omega 2)
    (v : W1p volume Omega 2)
  rw [smul_zero, smul_zero] at h
  simp only [h, hu v, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains, `2 < p < ∞`.** Let `2 < p < ∞` and
`0 < λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the
following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat for
some `R₀ > 0`. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, with mean
oscillation at most `δ λ` relative to `Ω` on every ball `B` of radius at most `R₀`: some constant
matrix `A_B`, uniformly elliptic on `Ω` with the same constants, has `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`.
Let `G ∈ Lᵖ(Ω)` and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. Then
`∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} + |Ω|^(1/p) |B(0, R₀)|^(-1/2) ‖∇u‖_{L²(Ω)})`.

The coefficients need not be symmetric or continuous, and nothing is assumed about the
integrability of `∇u` beyond `L²`. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      0 < R₀ → (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
          C * (eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) +
            volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^ p.toReal⁻¹ *
              volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ^ (-2⁻¹ : ℝ) *
                eLpNorm (W1p.gradient (u : W1p volume Omega 2)) 2
                  (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
  have hp2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hp_top).2 hp
  set q := p.toReal / 2 with hq_def
  have hq : 1 < q := by rw [hq_def, lt_div_iff₀ two_pos]; linarith
  have h2q : 2 * q = p.toReal := by rw [hq_def]; ring
  obtain ⟨N, hN, hNt, hspread⟩ :=
    exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat (n := n) (Lam := Lam) hlam
  have hNq : 1 < N ^ q := ENNReal.one_lt_rpow hN (by linarith)
  have hNq' : N ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt
  have hNr : 0 < (N ^ q).toReal := ENNReal.toReal_pos (zero_lt_one.trans hNq).ne' hNq'
  -- The covering fraction `ε`, chosen so that `θ = 4ⁿ⁺¹ ε 8ⁿ⁺¹ N^q = 1/2`.
  set ε : ℝ := (1 / 8) ^ (n + 1) / (2 * 4 ^ (n + 1) * (N ^ q).toReal)
  have hε : 0 < ε := by positivity
  have hθ : 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) * N ^ q < 1 := by
    simpa only [ENNReal.ofReal_toReal hNq'] using four_pow_mul_ofReal_div_ofReal_mul_lt_one n hNr
  obtain ⟨δ, hδ, hspread⟩ := hspread ε hε
  set D := ENNReal.ofReal (δ * lam ^ 2)
  have hD : D ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- The constant of the covering argument, which depends only on `n`, `p`, `λ` and `Λ`.
  set K := (1 + N ^ q * (1 - 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) *
    N ^ q)⁻¹ * (1 + 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) * N ^ q *
      (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)) * max 1 (maximalFunctionConst (n + 1) q)
  have hC : K ^ p.toReal⁻¹ * (1 + (4 ^ (n + 1) * ENNReal.ofReal (80 ^ (n + 1)) /
      ENNReal.ofReal ε) ^ (2⁻¹ : ℝ)) ≠ ⊤ := by
    have h1 := ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2 hNq)).ne'
    have h2 := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ).ne'
    have h3 := ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (p := q) hD.bot_lt ENNReal.ofReal_ne_top).ne'
    simp only [K]
    finiteness
  refine ⟨(K ^ p.toReal⁻¹ * (1 + (4 ^ (n + 1) * ENNReal.ofReal (80 ^ (n + 1)) /
    ENNReal.ofReal ε) ^ (2⁻¹ : ℝ))).toNNReal, min δ (1 / 2), lt_min hδ (by norm_num),
    fun {Omega a G u R₀} ha ham hfin hu hR₀ hflat hosc hGp => ?_⟩
  have hS := Omega.isOpen.measurableSet
  -- `G ∈ L²(Ω)`, since `Ω` has finite measure and `2 < p`.
  have hG2 := have := isFiniteMeasure_restrict.2 hfin; hGp.mono_exponent hp.le
  have hbound := eLpNorm_le_of_forall_setLIntegral_le hS (Lp.memLp _) hG2.aestronglyMeasurable
    (one_le_two.trans hp.le) hp_top hε hR₀ (by norm_num : (0 : ℝ) < 80) fun s hs hs' hIs => by
      -- The covering argument at the normalization `s`, at scales up to `R₀ / 80`.
      simpa only [h2q, finrank_euclideanSpace_fin] using
        setLIntegral_enorm_rpow_le_of_forall_measure_lt hS (Lp.aestronglyMeasurable _)
        hG2.aestronglyMeasurable two_pos hq hN hNt hD ENNReal.ofReal_ne_top hs hs'
        (by rwa [finrank_euclideanSpace_fin]) (fun x hx r hr =>
          hflat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem_of_le_half volume
            (le_min hδ.le (by norm_num)) (min_le_right _ _) hx hr.1 (by linarith [hr.2]))
        (mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' (measure_ball_pos volume _ (by linarith)).ne')
        ENNReal.ofReal_ne_top hIs fun hx hr hy hf hg => hspread ha ham hfin hG2 hu
          (hflat.mono (min_le_left _ _) le_rfl)
          (forall_exists_uniformlyEllipticOn_and_setAverage_le_of_le hlam.le (min_le_left _ _) hosc)
          hx (by linarith) hy hf hg
  rw [finrank_euclideanSpace_fin, ← ENNReal.coe_toNNReal hC] at hbound
  -- The right side is finite, so `∇u ∈ Lᵖ(Ω)`.
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans hp).ne').2
    (hbound.trans_lt (ENNReal.mul_lt_top (by finiteness)
    (ENNReal.add_lt_top.2 ⟨hGp.eLpNorm_lt_top, ?_⟩))), hbound⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin)
    (ENNReal.rpow_ne_top_of_nonneg' (measure_ball_pos volume _ hR₀) measure_ball_lt_top.ne).lt_top)
    (Lp.eLpNorm_lt_top _)

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains by the datum alone.** Under the
hypotheses of `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat`, with
constants `C` and `δ > 0` depending only on `n`, `p`, `λ` and `Λ`, the gradient of the weak solution
`u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` lies in `Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖G‖_{Lᵖ(Ω)}`.

The energy estimate `‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)}` removes `‖∇u‖_{L²(Ω)}` from the
right side of the first estimate. -/
theorem exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat {p : ℝ≥0∞} (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      0 < R₀ → (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
          C * (1 + (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
            volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat (n := n) hp hp_top (Lam := Lam) hlam
  have hp2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hp_top).2 hp
  have hlam' : 1 + (ENNReal.ofReal lam)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlam).ne'⟩
  refine ⟨C * (1 + (ENNReal.ofReal lam)⁻¹).toNNReal, δ, hδ, ?_⟩
  intro Omega a G u R₀ ha ham hfin hu hR₀ hflat hosc hGp
  obtain ⟨hmem, hle⟩ := h ha ham hfin hu hR₀ hflat hosc hGp
  refine ⟨hmem, hle.trans ?_⟩
  set μΩ := volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)
  set Gp := eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  -- `|Ω|^(1/p) |B(0, R₀)|^(-1/2) |Ω|^(1/2 - 1/p) = (|Ω| / |B(0, R₀)|)^(1/2)`.
  have hpow :
      μΩ ^ p.toReal⁻¹ * V ^ (-2⁻¹ : ℝ) * μΩ ^ (2⁻¹ - p.toReal⁻¹) = (μΩ / V) ^ (2⁻¹ : ℝ) := by
    rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
      (sub_nonneg.2 (inv_anti₀ two_pos hp2.le)), show p.toReal⁻¹ + (2⁻¹ - p.toReal⁻¹) = 2⁻¹ by ring,
      ENNReal.div_rpow_of_nonneg _ _ (by norm_num), div_eq_mul_inv, ENNReal.rpow_neg]
  calc C * (Gp + μΩ ^ p.toReal⁻¹ * V ^ (-2⁻¹ : ℝ) *
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) 2 (volume.restrict Omega))
      ≤ C * (Gp + μΩ ^ p.toReal⁻¹ * V ^ (-2⁻¹ : ℝ) *
          (μΩ ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹ * Gp)) := by
        gcongr
        exact ha.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule ham hfin u.property
          (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 hu) hp.le hGp
    _ = C * ((1 + (ENNReal.ofReal lam)⁻¹ * (μΩ / V) ^ (2⁻¹ : ℝ)) * Gp) := by rw [← hpow]; ring
    _ ≤ C * ((1 + (ENNReal.ofReal lam)⁻¹) * (1 + (μΩ / V) ^ (2⁻¹ : ℝ)) * Gp) := by
        gcongr
        calc 1 + (ENNReal.ofReal lam)⁻¹ * (μΩ / V) ^ (2⁻¹ : ℝ)
            ≤ 1 + (ENNReal.ofReal lam)⁻¹ * (μΩ / V) ^ (2⁻¹ : ℝ) +
                ((μΩ / V) ^ (2⁻¹ : ℝ) + (ENNReal.ofReal lam)⁻¹) := le_self_add
          _ = _ := by ring
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hlam']; ring

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains, normalized by the ellipticity
constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C` and `δ > 0`, depending only on
`n`, `p` and `ratio`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and
`(δ, R₀)`-Reifenberg flat for some `R₀ > 0`. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ ≤ Λ ≤ ratio · λ`, with mean oscillation at most `δ λ` relative to `Ω` on every
ball `B` of radius at most `R₀`: some constant matrix `A_B`, uniformly elliptic on `Ω` with the same
constants, has `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Let `G ∈ Lᵖ(Ω)` and let `u ∈ H¹₀(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. Then `∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (‖G‖_{Lᵖ(Ω)} / λ + |Ω|^(1/p) |B(0, R₀)|^(-1/2) ‖∇u‖_{L²(Ω)})`.

Compare `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat`, whose constants
depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      0 < R₀ → (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
          C * (eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) /
              ENNReal.ofReal lam +
            volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^ p.toReal⁻¹ *
              volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ^ (-2⁻¹ : ℝ) *
                eLpNorm (W1p.gradient (u : W1p volume Omega 2)) 2
                  (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat (n := n) hp hp_top (Lam := ratio)
      one_pos
  refine ⟨C, δ, hδ, fun {Omega a G u R₀ lam Lam} ha hratio ham hfin hu hR₀ hflat hosc hGp => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  rw [← eLpNorm_inv_smul_of_pos ha.pos]
  exact h ha' ham' hfin (energyFormH1_inv_smul_eq hu) hR₀ hflat hosc' (hGp.const_smul lam⁻¹)

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains by the datum alone, normalized by
the ellipticity constant.** Let `2 < p < ∞` and fix `ratio`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and `ratio`, such that under the hypotheses of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat_of_le_mul`, with ellipticity
constants `λ ≤ Λ ≤ ratio · λ`, the gradient of the weak solution `u ∈ H¹₀(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` lies in `Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖G‖_{Lᵖ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`, whose constants
depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      0 < R₀ → (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
          C * (1 + (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
            volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) /
                ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat (n := n) hp hp_top
      (Lam := ratio) one_pos
  refine ⟨C, δ, hδ, fun {Omega a G u R₀ lam Lam} ha hratio ham hfin hu hR₀ hflat hosc hGp => ?_⟩
  obtain ⟨ha', ham', hosc'⟩ :=
    uniformlyEllipticOn_inv_smul_and_aestronglyMeasurable_and_forall_setAverage_le_of_le_mul ha
      hratio ham hosc
  rw [mul_div_assoc, ← eLpNorm_inv_smul_of_pos ha.pos]
  exact h ha' ham' hfin (energyFormH1_inv_smul_eq hu) hR₀ hflat hosc' (hGp.const_smul lam⁻¹)

end PDE

end TauCeti
