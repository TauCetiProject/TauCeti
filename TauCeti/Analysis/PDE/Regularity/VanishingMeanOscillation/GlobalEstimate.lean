/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ReifenbergSpreading
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.MeasureTheory.Covering.LevelSetDecay
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# The global `W^{1,p}` estimate on Reifenberg-flat domains for small-BMO coefficients

Let `u ∈ H¹₀(Ω)` be a weak solution of the divergence-form Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω ⊆ ℝ^{n+1}`, `u = 0` on `∂Ω`,

on an open set `Ω` of finite measure, with measurable coefficients `a`, uniformly elliptic on `Ω`
with constants `0 < λ ≤ Λ`, neither symmetric nor continuous in general. This file proves the
theorem of Byun and Wang: for `2 < p < ∞` there are `δ > 0` and `C`, depending only on `n`, `λ`,
`Λ` and `p`, such that if `Ω` is `(δ, R₀)`-Reifenberg flat (`Set.IsReifenbergFlat`) and `a` has
mean oscillation at most `δ λ` relative to `Ω` on every ball of radius at most `R₀`, that is
`⨍_{B} 1_Ω ‖a - A_B‖ ≤ δ λ` for a constant elliptic matrix `A_B`, then every `G ∈ Lᵖ(Ω)` gives
`∇u ∈ Lᵖ(Ω)` with

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + |Ω| / |B(0, R₀)|)^(1/2) ‖G‖_{Lᵖ(Ω)}`

(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat`). The factor
`(|Ω| / |B(0, R₀)|)^(1/2)` is the only dependence on the domain: the estimate is invariant under
dilations of `(Ω, R₀)`, and on a bounded domain the constant depends on `Ω` only through its
measure and the flatness scale `R₀`. No regularity of the coefficients beyond small mean
oscillation and no smoothness of the boundary is needed: a Reifenberg-flat domain may have a
fractal boundary, and a bounded domain with `C¹` boundary is Reifenberg flat at small scales for
every `δ > 0` (`Set.HasC1GraphBoundary.exists_isReifenbergFlat`).

## The argument

Let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)` be the centred maximal functions
(`TauCeti.maximalFunction`) of the squared gradient and datum, extended by zero outside `Ω`, and
`d = n + 1`.

* **Spreading.** At every ball `B(x, r)` with `x ∈ Ω` and `80 r ≤ R₀`, if some `y ∈ B(x, r)` has
  `f(y) ≤ t` and `g(y) ≤ δ λ² t`, then `|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`
  (`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat`). Here `N > 1`
  depends only on `n`, `λ` and `Λ`, and `ε` is chosen so that `θ = 4ᵈ ε 8ᵈ N^(p/2) < 1`.
* **Covering.** A Reifenberg-flat domain has density at least `8⁻ᵈ` at its points
  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem`), so the covering
  lemma of Byun and Wang at the height `t₀`
  (`TauCeti.setLIntegral_rpow_le_of_forall_measure_inter_ball_lt`) bounds
  `∫_Ω f^(p/2)` by `t₀^(p/2) |Ω|` and `∫_Ω (g / (δ λ²))^(p/2)`, provided `|{f > N t₀}|` is below
  `ε |B(0, R₀/80)|`.
* **The height.** By the weak type `(1, 1)` maximal inequality
  (`TauCeti.measure_lt_maximalFunction_le`), this holds for `t₀` a multiple of
  `‖∇u‖²_{L²(Ω)} / |B(0, R₀/80)|`. The energy estimate `λ ‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)}` and Hölder's
  inequality bound `t₀^(p/2) |Ω|` by a multiple of `(|Ω| / |B(0, R₀)|)^(p/2) ‖G‖ᵖ_{Lᵖ(Ω)}`.
* **Integration.** Lebesgue's differentiation theorem gives `‖∇u‖² ≤ f` almost everywhere on `Ω`
  (`TauCeti.ae_enorm_le_maximalFunction`), and the strong type `(p/2, p/2)` maximal inequality
  (`TauCeti.lintegral_rpow_maximalFunction_le`) bounds `∫ g^(p/2)` by a multiple of
  `‖G‖ᵖ_{Lᵖ(Ω)}`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5 and its proof.
* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The integral of `‖1_S F‖²` for `F ∈ L²(S)` is `‖F‖²_{L²(S)}`. -/
private theorem lintegral_enorm_indicator_rpow_two {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : MeasurableSet S) (F : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2 (volume.restrict S)) :
    ∫⁻ x, ‖S.indicator F x‖ₑ ^ (2 : ℝ) = eLpNorm F 2 (volume.restrict S) ^ 2 := by
  simp_rw [eNorm_indicator_rpow S F (zero_lt_two' ℝ)]
  rw [lintegral_indicator hS]
  simp only [ENNReal.rpow_two]
  exact (eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable F)).symm

/-- **The covering step at the height `t₀`.** Let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)`. If the
level sets of `f` spread at every ball `B(x, r)` with `x ∈ Ω` and `80 r ≤ R₀`, relative to the
level sets of `g / D`, on a `(δ, R₀)`-Reifenberg-flat `Ω` with `δ ≤ 1/2`, and
`|{f > N t₀}| < ε |B(0, R₀/80)|` with `θ = 4ᵈ ε 8ᵈ Nᵠ < 1`, then
`∫_Ω ‖∇u‖^(2q) ≤ t₀ᵠ |Ω| + Nᵠ (1 - θ)⁻¹ (t₀ᵠ |Ω| + θ (1 - N⁻ᵠ)⁻¹ D⁻ᵠ C_q ∫_Ω ‖G‖^(2q))`, with
`C_q` the constant of the strong type `(q, q)` maximal inequality. -/
private theorem setLIntegral_enorm_gradient_rpow_le_of_isReifenbergFlat
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p0 volume Omega 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {N t₀ D : ℝ≥0∞} {ε δ R₀ q : ℝ} (hN : 1 < N) (hq : 1 < q) (ht₀ : t₀ ≠ 0) (ht₀' : t₀ ≠ ∞)
    (hD : D ≠ 0) (hD' : D ≠ ∞) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hθ : 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) * N ^ q < 1)
    (hflat : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀)
    (hsmall : volume {x | N * t₀ < maximalFunction volume
        (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) x} <
      ENNReal.ofReal ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80)))
    (hspread : ∀ (x y : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (t : ℝ≥0∞),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) → 80 * r ≤ R₀ → y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ D * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x r)) :
    ∫⁻ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ₑ ^ (2 * q) ≤
      t₀ ^ q * volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) +
        N ^ q * (1 - 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) *
          N ^ q)⁻¹ * (t₀ ^ q * volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) +
          4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) * N ^ q *
            (1 - (N ^ q)⁻¹)⁻¹ * (D⁻¹ ^ q * (maximalFunctionConst (n + 1) q *
              ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q)))) := by
  set S := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hS : MeasurableSet S := Omega.isOpen.measurableSet
  have hq0 : 0 < q := zero_lt_one.trans hq
  set hu := fun z => ‖S.indicator (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)
  set hG2 := fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)
  have hum : AEMeasurable hu volume := ((aestronglyMeasurable_indicator_iff hS).2
    (Lp.aestronglyMeasurable _)).eNorm.pow_const _
  have hGm : AEMeasurable hG2 volume :=
    ((aestronglyMeasurable_indicator_iff hS).2 hG.aestronglyMeasurable).eNorm.pow_const _
  have key := setLIntegral_rpow_le_of_forall_measure_inter_ball_lt (μ := volume) (S := S)
    (R := R₀ / 80) (c := ENNReal.ofReal ((1 / 8) ^ (n + 1))) (t := t₀) (p := q)
    (f := maximalFunction volume hu) (g := fun x => D⁻¹ * maximalFunction volume hG2 x)
    (measurable_maximalFunction _ _).aemeasurable
    ((measurable_maximalFunction _ _).const_mul _).aemeasurable hq0 hN ht₀ ht₀'
    (by rwa [finrank_euclideanSpace_fin])
    (fun x hx r hr => by
      have h := hflat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem volume hδ
        (by linarith) hx hr.1 (by linarith [hr.1, hr.2])
      rw [finrank_euclideanSpace_fin] at h
      exact le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by norm_num) (by linarith) _)) zero_le) h)
    ((measure_mono inter_subset_right).trans_lt hsmall)
    fun s x hx r hr y hy hfy hgy => (measure_mono (inter_subset_inter_left _
      inter_subset_right)).trans_lt (hspread x y r s hx (by linarith [hr.2]) hy.1 hfy
        ((ENNReal.inv_mul_le_iff hD hD').1 hgy))
  -- Lebesgue's differentiation theorem: `‖∇u‖² ≤ f` almost everywhere.
  have hleft : ∫⁻ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ₑ ^ (2 * q) ≤
      ∫⁻ x in S, maximalFunction volume hu x ^ q := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (ae_enorm_le_maximalFunction
      (μ := volume) (f := hu) (by simpa only [eNorm_eq_self] using hum))] with x hx hle
    simp only [eNorm_eq_self, hu] at hle
    rw [indicator_of_mem hx] at hle
    rw [ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow hle hq0.le
  -- The strong type `(q, q)` maximal inequality for `g`.
  have hright : ∫⁻ x in S, (D⁻¹ * maximalFunction volume hG2 x) ^ q ≤
      D⁻¹ ^ q * (maximalFunctionConst (n + 1) q * ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q)) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.inv_ne_top.2 hD))]
    gcongr
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have hM := lintegral_rpow_maximalFunction_le volume (f := hG2)
      (by simpa only [eNorm_eq_self] using hGm) hq
    simp only [eNorm_eq_self, hG2, ← ENNReal.rpow_mul,
      eNorm_indicator_rpow S G (by positivity : (0 : ℝ) < 2 * q), lintegral_indicator hS,
      finrank_euclideanSpace_fin] at hM
    exact hM
  rw [finrank_euclideanSpace_fin] at key
  exact hleft.trans (key.trans (by gcongr))

/-- **The height of the covering step.** For `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` with
`G ∈ L²(Ω)`, the energy estimate `λ ‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)}` and Hölder's inequality give, for
`q ≥ 1`, `(‖∇u‖²_{L²(Ω)})^q |Ω| ≤ λ^(-2q) |Ω|^q ∫_Ω ‖G‖^(2q)`. -/
private theorem lintegral_enorm_indicator_gradient_rpow_two_rpow_mul_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ)) ^ q *
        volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      ENNReal.ofReal lam⁻¹ ^ (2 * q) * volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^ q *
        ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q) := by
  have hS : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Omega.isOpen.measurableSet
  have hlam := ha.pos
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  -- The energy estimate `λ ‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)}`.
  have hest := ha.mul_norm_gradient_sub_le ham (u := (u : W1p volume Omega 2)) (w := 0)
    (by simp) (fun v => energyFormH1_zero_left _ _ _ _) (G := hG.toLp _) fun v => by
      rw [hu v, L2.inner_def]
      exact integral_congr_ae (hG.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [sub_zero, Lp.norm_def, Lp.norm_toLp, ← le_div_iff₀' hlam, div_eq_inv_mul] at hest
  have hE : eLpNorm (W1p.gradient (u : W1p volume Omega 2)) 2 (volume.restrict Omega) ≤
      ENNReal.ofReal lam⁻¹ * eLpNorm G 2 (volume.restrict Omega) := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← ENNReal.ofReal_toReal hG.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hest
  -- In squared form, `‖∇u‖²_{L²(Ω)} ≤ λ⁻² ∫_Ω ‖G‖²`.
  have hI : ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal lam⁻¹ ^ (2 : ℝ) * ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_enorm_indicator_rpow_two hS]
    simp only [ENNReal.rpow_two]
    rw [← eLpNorm_two_sq_eq_lintegral hG.aestronglyMeasurable, ← mul_pow]
    gcongr
  -- Hölder's inequality `(∫_Ω ‖G‖²)^q ≤ |Ω|^(q - 1) ∫_Ω ‖G‖^(2q)`, and `|Ω|^(q - 1) |Ω| = |Ω|^q`.
  have hH := rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict Omega)
    (u := fun x => ‖G x‖ₑ ^ (2 : ℝ)) hq
  simp only [Measure.restrict_apply_univ, ← ENNReal.rpow_mul] at hH
  have hpow : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^ (q - 1) *
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^ q := by
    conv_rhs => rw [show q = q - 1 + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
  calc _ ≤ (ENNReal.ofReal lam⁻¹ ^ (2 : ℝ) * ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 : ℝ)) ^ q *
        volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by gcongr
    _ ≤ ENNReal.ofReal lam⁻¹ ^ (2 * q) * (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^
          (q - 1) * ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q)) *
        volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.rpow_mul]
      gcongr
    _ = _ := by rw [← hpow]; ring

/-- If `∇u = 0` almost everywhere on `Ω`, in the form `∫ ‖1_Ω ∇u‖² = 0`, then `∫_Ω ‖∇u‖ʳ = 0` for
every `r > 0`. -/
private theorem setLIntegral_enorm_gradient_rpow_eq_zero
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p0 volume Omega 2}
    (hI : ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ) = 0) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ₑ ^ r = 0 := by
  have hS : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Omega.isOpen.measurableSet
  rw [← lintegral_zero (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ((lintegral_eq_zero_iff'
    (((aestronglyMeasurable_indicator_iff hS).2 (Lp.aestronglyMeasurable _)).eNorm.pow_const
      _)).1 hI)] with x hx h0
  simp only [Pi.zero_apply, indicator_of_mem hx] at h0 ⊢
  rw [((ENNReal.rpow_eq_zero_iff.1 h0).resolve_right fun h => absurd h.2 (by norm_num)).1,
    ENNReal.zero_rpow_of_pos hr]

/-- **The smallness at the height `t₀`.** With `f = M(‖1_Ω ∇u‖²)`, `I = ∫ ‖1_Ω ∇u‖² ≠ 0` and
`V = |B(0, R₀/80)|`, the height `t₀ = 2 · 4ᵈ I / (N ε V)` has `|{f > N t₀}| < ε V`, by the weak type
`(1, 1)` maximal inequality. -/
private theorem volume_setOf_mul_lt_maximalFunction_lt
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p0 volume Omega 2} {N : ℝ≥0∞}
    {ε R₀ : ℝ} (hN : 1 < N) (hNtop : N ≠ ⊤) (hε : 0 < ε) (hR₀ : 0 < R₀)
    (hI : ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ) ≠ 0) :
    volume {x | N * (2 * 4 ^ (n + 1) / (N * ENNReal.ofReal ε) *
        (∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ)) /
        volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))) <
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) x} <
      ENNReal.ofReal ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80)) := by
  set I := ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ) with hIdef
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))
  have hItop : I ≠ ⊤ := by
    rw [hIdef, lintegral_enorm_indicator_rpow_two Omega.isOpen.measurableSet]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _)
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (div_pos hR₀ (by norm_num))).ne'
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  have hNε : N * ENNReal.ofReal ε ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans hN).ne' (ENNReal.ofReal_pos.2 hε).ne'
  have hNεtop : N * ENNReal.ofReal ε ≠ ⊤ := ENNReal.mul_ne_top hNtop ENNReal.ofReal_ne_top
  have h4 : (4 : ℝ≥0∞) ^ (n + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  -- The product `N ε V t₀` is `2 · 4ᵈ I`.
  have hprod : ENNReal.ofReal ε * V * (N * (2 * 4 ^ (n + 1) / (N * ENNReal.ofReal ε) * I / V)) =
      4 ^ (n + 1) * I + 4 ^ (n + 1) * I := by
    calc _ = 2 * 4 ^ (n + 1) * I * ((N * ENNReal.ofReal ε) * (N * ENNReal.ofReal ε)⁻¹) *
          (V * V⁻¹) := by
          simp only [div_eq_mul_inv]
          ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel hNε hNεtop, ENNReal.mul_inv_cancel hV0 hVtop]
        ring
  have ht₀ : N * (2 * 4 ^ (n + 1) / (N * ENNReal.ofReal ε) * I / V) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hI (add_eq_zero.1 hprod.symm).1
  refine (measure_lt_maximalFunction_le volume _).trans_lt ?_
  simp only [eNorm_eq_self, finrank_euclideanSpace_fin, ← hIdef]
  rw [ENNReal.div_lt_iff (Or.inl ht₀) (Or.inl (ENNReal.mul_ne_top hNtop
    (ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h4) hNε) hItop) hV0))), hprod]
  exact ENNReal.lt_add_right (ENNReal.mul_ne_top h4 hItop)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hI)

/-- **The height of the covering step, bounded by the datum.** With `I = ∫ ‖1_Ω ∇u‖²`,
`V = |B(0, R₀/80)|` and `q ≥ 1`, the energy estimate gives
`(K I / V)ᵠ |Ω| ≤ Kᵠ λ^(-2q) 80^(dq) (|Ω| / |B(0, R₀)|)ᵠ ∫_Ω ‖G‖^(2q)`. -/
private theorem rpow_mul_volume_le_mul_div_volume_ball_rpow
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    {q R₀ : ℝ} (hq : 1 ≤ q) (K : ℝ≥0∞) :
    (K * (∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ)) /
        volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))) ^ q *
        volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      K ^ q * ENNReal.ofReal lam⁻¹ ^ (2 * q) * ENNReal.ofReal (80 ^ (n + 1)) ^ q *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ q *
        ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  set I := ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ)
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))
  set W := volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  -- `|B(0, R₀)| = 80ᵈ |B(0, R₀/80)|`.
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) =
      ENNReal.ofReal (80 ^ (n + 1)) * V := by
    have h := Measure.addHaar_ball_mul_of_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (by norm_num : (0 : ℝ) < 80) (R₀ / 80)
    rwa [show (80 : ℝ) * (R₀ / 80) = R₀ by ring, finrank_euclideanSpace_fin] at h
  have hZ : W / V = ENNReal.ofReal (80 ^ (n + 1)) *
      (W / volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) := by
    rw [hball, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
  calc (K * I / V) ^ q * W = K ^ q * (I ^ q * W) * (V ^ q)⁻¹ := by
        rw [ENNReal.div_rpow_of_nonneg (K * I) V hq0, ENNReal.mul_rpow_of_nonneg K I hq0,
          div_eq_mul_inv]
        ring
    _ ≤ K ^ q * (ENNReal.ofReal lam⁻¹ ^ (2 * q) * W ^ q *
        ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q)) * (V ^ q)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (lintegral_enorm_indicator_gradient_rpow_two_rpow_mul_le ha ham hG hu hq) zero_le) zero_le
    _ = K ^ q * ENNReal.ofReal lam⁻¹ ^ (2 * q) * (W / V) ^ q *
        ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q) := by
        rw [ENNReal.div_rpow_of_nonneg W V hq0, div_eq_mul_inv]
        ring
    _ = _ := by
        rw [hZ, ENNReal.mul_rpow_of_nonneg _ _ hq0]
        ring

/-- **The global estimate at fixed constants.** Let `N > 1`, `ε > 0`, `q > 1`, `0 ≤ δ ≤ 1/2`,
`0 < D < ∞` and `θ = 4ᵈ ε 8ᵈ Nᵠ < 1`. If the level sets of `M(‖1_Ω ∇u‖²)` spread at every ball
`B(x, r)` with `x ∈ Ω` and `80 r ≤ R₀`, relative to those of `M(‖1_Ω G‖²) / D`, on a
`(δ, R₀)`-Reifenberg-flat `Ω`, then `∫_Ω ‖∇u‖^(2q) ≤ K (1 + |Ω| / |B(0, R₀)|)ᵠ ∫_Ω ‖G‖^(2q)`, with
`K` depending only on `n`, `λ`, `N`, `ε`, `q`, `D` and `θ`. -/
private theorem setLIntegral_enorm_gradient_rpow_le_mul_rpow_mul
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    {N D θ : ℝ≥0∞} {ε δ R₀ q : ℝ} (hN : 1 < N) (hNtop : N ≠ ⊤) (hε : 0 < ε) (hq : 1 < q)
    (hD : D ≠ 0) (hD' : D ≠ ∞) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hR₀ : 0 < R₀)
    (hθ : 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) * N ^ q = θ)
    (hθ1 : θ < 1) (hflat : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀)
    (hspread : ∀ (x y : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (t : ℝ≥0∞),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) → 80 * r ≤ R₀ → y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ D * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x r)) :
    ∫⁻ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ₑ ^ (2 * q) ≤
      ((1 + N ^ q * (1 - θ)⁻¹) * ((2 * 4 ^ (n + 1) / (N * ENNReal.ofReal ε)) ^ q *
          ENNReal.ofReal lam⁻¹ ^ (2 * q) * ENNReal.ofReal (80 ^ (n + 1)) ^ q) +
        N ^ q * (1 - θ)⁻¹ * (θ * (1 - (N ^ q)⁻¹)⁻¹) * (D⁻¹ ^ q * maximalFunctionConst (n + 1) q)) *
        (1 + volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ q *
        ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q) := by
  set I := ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient (u : W1p volume Omega 2)) x‖ₑ ^ (2 : ℝ) with hIdef
  set Z := volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
    volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))
  set K := 2 * 4 ^ (n + 1) / (N * ENNReal.ofReal ε)
  -- If `∇u = 0` on `Ω` there is nothing to prove.
  rcases eq_or_ne I 0 with hI | hI
  · rw [setLIntegral_enorm_gradient_rpow_eq_zero hI (by linarith)]
    exact zero_le
  -- The covering step at the height `t₀ = K I / V`, whose smallness hypothesis holds.
  have hItop : I ≠ ⊤ := by
    rw [hIdef, lintegral_enorm_indicator_rpow_two Omega.isOpen.measurableSet]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top _)
  have hK0 : K ≠ 0 := (ENNReal.div_pos (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))
    (ENNReal.mul_ne_top hNtop ENNReal.ofReal_ne_top)).ne'
  have hKtop : K ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    (mul_ne_zero (zero_lt_one.trans hN).ne' (ENNReal.ofReal_pos.2 hε).ne')
  have h1 := setLIntegral_enorm_gradient_rpow_le_of_isReifenbergFlat hG hN hq
    (ENNReal.div_pos (mul_ne_zero hK0 hI) measure_ball_lt_top.ne).ne'
    (ENNReal.div_ne_top (ENNReal.mul_ne_top hKtop hItop)
      (measure_ball_pos volume _ (div_pos hR₀ (by norm_num))).ne')
    hD hD' hδ hδ2 (hθ ▸ hθ1) hflat (volume_setOf_mul_lt_maximalFunction_lt hN hNtop hε hR₀ hI)
    hspread
  rw [hθ] at h1
  -- The height is bounded by the datum, and `1 ≤ (1 + Z)ᵠ`.
  have ht₀ := rpow_mul_volume_le_mul_div_volume_ball_rpow ha ham hG hu hq.le (R₀ := R₀) K
  have hZ1 : 1 ≤ (1 + Z) ^ q := ENNReal.one_le_rpow le_self_add (zero_lt_one.trans hq)
  calc _ ≤ _ := h1
    _ = (1 + N ^ q * (1 - θ)⁻¹) * ((K * I / V) ^ q *
          volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) +
        N ^ q * (1 - θ)⁻¹ * (θ * (1 - (N ^ q)⁻¹)⁻¹) * (D⁻¹ ^ q * maximalFunctionConst (n + 1) q) *
          ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q) := by ring
    _ ≤ (1 + N ^ q * (1 - θ)⁻¹) * (K ^ q * ENNReal.ofReal lam⁻¹ ^ (2 * q) *
          ENNReal.ofReal (80 ^ (n + 1)) ^ q * (1 + Z) ^ q * ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q)) +
        N ^ q * (1 - θ)⁻¹ * (θ * (1 - (N ^ q)⁻¹)⁻¹) * (D⁻¹ ^ q * maximalFunctionConst (n + 1) q) *
          ((1 + Z) ^ q * ∫⁻ x in Omega, ‖G x‖ₑ ^ (2 * q)) :=
      add_le_add (mul_le_mul_of_nonneg_left (ht₀.trans (by gcongr; exact le_add_self)) zero_le)
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left' hZ1) zero_le)
    _ = _ := by ring

/-- A fraction `ε > 0` with `θ = 4ᵈ ε 8ᵈ M < 1`, for a finite `M`. -/
private theorem exists_pos_four_pow_mul_ofReal_div_mul_lt_one {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧
      4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) * M < 1 := by
  have hT : 0 < 1 / M * ENNReal.ofReal ((1 / 8) ^ (n + 1)) / 4 ^ (n + 1) :=
    ENNReal.div_pos (ENNReal.mul_pos (ENNReal.div_pos one_ne_zero hM).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne').ne' (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  obtain ⟨ε, -, hε0, hεT⟩ := ENNReal.lt_iff_exists_real_btwn.1 hT
  exact ⟨ε, ENNReal.ofReal_pos.1 hε0, ENNReal.mul_lt_of_lt_div
    (ENNReal.div_lt_of_lt_mul (ENNReal.mul_lt_of_lt_div' hεT))⟩

/-- **The global estimate in integrated form.** For `2 < p < ∞` there are `δ > 0` and `K < ∞`,
depending only on `n`, `λ`, `Λ` and `p`, such that under the hypotheses of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat`, with `G ∈ L²(Ω)`,
`∫_Ω ‖∇u‖ᵖ ≤ K (1 + |Ω| / |B(0, R₀)|)^(p/2) ∫_Ω ‖G‖ᵖ`. -/
private theorem exists_setLIntegral_enorm_gradient_rpow_le_of_isReifenbergFlat {lam Lam : ℝ}
    (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ : ℝ}, 0 < R₀ →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∫⁻ x in Omega, ‖W1p.gradient (u : W1p volume Omega 2) x‖ₑ ^ p.toReal ≤
        K * (1 + volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ (p.toReal / 2) *
          ∫⁻ x in Omega, ‖G x‖ₑ ^ p.toReal := by
  -- `N` from the spreading of level sets, `q = p/2`, then `ε` with `θ < 1`, then `δ`.
  obtain ⟨N, hN, hNtop, hspr⟩ :=
    exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat (n := n) (Lam := Lam) hlam
  have hP : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).2 hp
  have hq : 1 < p.toReal / 2 := by linarith
  have hq0 : 0 < p.toReal / 2 := zero_lt_one.trans hq
  have hNq : N ^ (p.toReal / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le hNtop
  obtain ⟨ε, hε, hθ⟩ := exists_pos_four_pow_mul_ofReal_div_mul_lt_one (n := n) hNq
  obtain ⟨δ, hδ, hspr⟩ := hspr ε hε
  set θ := 4 ^ (n + 1) * ENNReal.ofReal ε / ENNReal.ofReal ((1 / 8) ^ (n + 1)) *
    N ^ (p.toReal / 2) with hθdef
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hD : ENNReal.ofReal (min δ (1 / 2) * lam ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hδ' (pow_pos hlam 2))).ne'
  -- The constant is finite.
  have hK₁ : N ^ (p.toReal / 2) * (1 - θ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hNq (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ).ne')
  refine ⟨min δ (1 / 2), hδ', (1 + N ^ (p.toReal / 2) * (1 - θ)⁻¹) *
    ((2 * 4 ^ (n + 1) / (N * ENNReal.ofReal ε)) ^ (p.toReal / 2) *
      ENNReal.ofReal lam⁻¹ ^ p.toReal * ENNReal.ofReal (80 ^ (n + 1)) ^ (p.toReal / 2)) +
    N ^ (p.toReal / 2) * (1 - θ)⁻¹ * (θ * (1 - (N ^ (p.toReal / 2))⁻¹)⁻¹) *
      ((ENNReal.ofReal (min δ (1 / 2) * lam ^ 2))⁻¹ ^ (p.toReal / 2) *
        maximalFunctionConst (n + 1) (p.toReal / 2)), ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hK₁⟩) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.div_ne_top (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
        (mul_ne_zero (zero_lt_one.trans hN).ne' (ENNReal.ofReal_pos.2 hε).ne')))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK₁ (ENNReal.mul_ne_top (ne_top_of_lt hθ)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.2
        (ENNReal.one_lt_rpow hN hq0))).ne')))
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.inv_ne_top.2 hD))
        (maximalFunctionConst_ne_top _ _))⟩, ?_⟩
  intro Omega a G u R₀ hR₀ ha ham hfin hG hu hflat hosc
  -- The spreading at `δ' = min δ (1/2)`, from the one at `δ`.
  have h2q : 2 * (p.toReal / 2) = p.toReal := by ring
  have key := setLIntegral_enorm_gradient_rpow_le_mul_rpow_mul ha ham hG hu hN hNtop hε hq hD
    ENNReal.ofReal_ne_top hδ'.le (min_le_right _ _) hR₀ hθdef.symm hθ hflat
    fun x y r t hx hr hy hfy hgy => hspr ha ham hfin hG hu (hflat.mono (min_le_left _ _) le_rfl)
      (fun z ρ hρ hρR => (hosc z ρ hρ hρR).imp fun A hA => ⟨hA.1, hA.2.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hlam.le)⟩) hx hr hy hfy
      (hgy.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg lam))) zero_le))
  rwa [h2q] at key

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains for small-BMO coefficients**
(Byun–Wang). Let `2 < p < ∞` and `0 < λ ≤ Λ`. There are `δ > 0` and `C`, depending only on `n`,
`λ`, `Λ` and `p`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and
`(δ, R₀)`-Reifenberg flat, `R₀ > 0`; let `a` be measurable and uniformly elliptic on `Ω` with
constants `λ, Λ`, with mean oscillation at most `δ λ` relative to `Ω` on every ball of radius at
most `R₀`: `⨍_{B(z, ρ)} 1_Ω ‖a - A‖ ≤ δ λ` for some constant matrix `A`, elliptic on `Ω` with the
same constants.
Let `G ∈ Lᵖ(Ω)` and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly, that is
`∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω ⟪G, ∇v⟫` for every `v ∈ H¹₀(Ω)`. Then `∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + |Ω| / |B(0, R₀)|)^(1/2) ‖G‖_{Lᵖ(Ω)}`.

This is Byun and Wang's Theorem 1.5 for the equation without lower-order terms, with the
dependence of their constant on the domain made explicit. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_isReifenbergFlat {lam Lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ : ℝ}, 0 < R₀ →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp (W1p.gradient (u : W1p volume Omega 2)) p
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
          C * (1 + volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
            volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ (1 / 2 : ℝ) *
            eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  obtain ⟨δ, hδ, K, hK, hint⟩ :=
    exists_setLIntegral_enorm_gradient_rpow_le_of_isReifenbergFlat (n := n) (Lam := Lam) hlam hp
      hp_top
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨δ, hδ, (K ^ (1 / p.toReal)).toNNReal, ?_⟩
  intro Omega a G u R₀ hR₀ ha ham hfin hG hu hflat hosc
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hfin
  have hJ := hint hR₀ ha ham hfin (hG.mono_exponent hp.le) hu hflat hosc
  have hZ : 1 + volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
      volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.div_ne_top hfin (measure_ball_pos volume _ hR₀).ne'⟩
  have hle : eLpNorm (W1p.gradient (u : W1p volume Omega 2)) p
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≤
        (K ^ (1 / p.toReal)).toNNReal * (1 + volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) /
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)) ^ (1 / 2 : ℝ) *
            eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG.aestronglyMeasurable]
    refine (ENNReal.rpow_le_rpow hJ (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
    congr 3
    field_simp
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hZ)) hG.eLpNorm_lt_top), hle⟩

end PDE

end TauCeti
