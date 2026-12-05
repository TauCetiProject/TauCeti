/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ReifenbergSpreading
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.MeasureTheory.Covering.LevelSetDecay

/-!
# The global `W^{1,p}` estimate on Reifenberg-flat domains, `p > 2`

Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat
(`Set.IsReifenbergFlat`), let `a` be measurable and uniformly elliptic on `Ω` with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, with mean oscillation at most `δ λ`
relative to `Ω` on every ball of radius at most `R₀`, and let `u ∈ H¹₀(Ω)` be a weak solution of
the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`,

with `G ∈ L²(Ω)`. For `2 < p < ∞` this file proves that `G ∈ Lᵖ(Ω)` implies `∇u ∈ Lᵖ(Ω)`, with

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
(`Set.HasC1GraphBoundary.exists_isReifenbergFlat`), so the estimates apply to it whenever the
coefficients have mean oscillation at most `δ λ` below some radius.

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
  (`Set.IsReifenbergFlat.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem`).
* **Normalization.** By the maximal inequality of weak type `(1, 1)`, `|{f > N s}|` is at most
  `4ⁿ⁺¹ ‖∇u‖²_{L²(Ω)} / (N s)`, which is below `ε |B(0, R₀ / 80)|` for
  `s = c ‖∇u‖²_{L²(Ω)} / |B(0, R₀)|` with `c` depending only on `n` and `ε`. The covering lemma
  then bounds `∫_Ω f^q` by `C (s^q |Ω| + ∫_Ω g^q)`.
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

/-- **The spreading hypothesis of the covering lemma at the rescaled heights.** Suppose that the
level sets of `f` spread at every height `t` and every ball `B(x, r)` with `x ∈ S` and `r ≤ R`: if
`f(y) ≤ t` and `g(y) ≤ D t` at some `y ∈ B(x, r)`, then `{f > N t}` fills less than a fraction `ε`
of `B(x, r)`. Then a ball `B(x, r)`, `x ∈ S`, `0 < r ≤ R`, which `S ∩ {f / s > N^{k+1}}` fills to a
fraction at least `ε` has its part in `S` inside `{f / s > Nᵏ} ∪ {g / (D s) > Nᵏ}`. -/
private theorem subset_union_of_forall_volume_lt {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} {N D s ε : ℝ≥0∞} {R : ℝ} (hD : D ≠ 0)
    (hD' : D ≠ ∞) (hs : s ≠ 0) (hs' : s ≠ ∞)
    (hspread : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {t : ℝ≥0∞}, x ∈ S → r ≤ R →
      y ∈ ball x r → f y ≤ t → g y ≤ D * t →
        volume ({z | N * t < f z} ∩ ball x r) < ε * volume (ball x r))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ S) (r : ℝ) (hr : r ∈ Ioc 0 R)
    (hfill : ε * volume (ball x r) ≤ volume (S ∩ {y | N ^ (k + 1) < f y / s} ∩ ball x r)) :
    ball x r ∩ S ⊆ {y | N ^ k < f y / s} ∪ {y | N ^ k < g y / (D * s)} := by
  intro y hy
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  -- At `y`, `f(y) ≤ t` and `g(y) ≤ D t` for `t = Nᵏ s`.
  have hf : f y ≤ N ^ k * s := (ENNReal.div_le_iff hs hs').1 hcon.1
  have hg : g y ≤ D * (N ^ k * s) :=
    ((ENNReal.div_le_iff (mul_ne_zero hD hs) (ENNReal.mul_ne_top hD' hs')).1 hcon.2).trans_eq
      (by ring)
  refine (hspread hx hr.2 hy.1 hf hg).not_ge (hfill.trans (measure_mono fun z hz => ⟨?_, hz.2⟩))
  have hz' : N ^ (k + 1) * s < f z :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hs) (Or.inl hs')).1 hz.1.2
  exact hz'.trans_eq' (by ring)

/-- **The smallness hypothesis of the covering lemma.** If `4ⁿ⁺¹ ∫ h ≤ s K` for `s` and `K` finite
and nonzero, then the set where the maximal function `M h` exceeds `N s`, `N > 1`, has measure
less than `K`, by the maximal inequality of weak type `(1, 1)`. -/
private theorem volume_inter_lt_of_le_mul {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} {N s K : ℝ≥0∞} (hN : 1 < N) (hNt : N ≠ ∞)
    (hs : s ≠ 0) (hs' : s ≠ ∞) (hK : K ≠ 0) (hK' : K ≠ ∞) (hI : 4 ^ (n + 1) * ∫⁻ z, h z ≤ s * K) :
    volume (S ∩ {y | N < maximalFunction volume h y / s}) < K := by
  have hNs : N * s ≠ 0 := mul_ne_zero (zero_lt_one.trans hN).ne' hs
  have hNs' : N * s ≠ ∞ := ENNReal.mul_ne_top hNt hs'
  calc volume (S ∩ {y | N < maximalFunction volume h y / s})
      ≤ volume {y | N * s < maximalFunction volume h y} :=
        measure_mono fun y hy => (ENNReal.lt_div_iff_mul_lt (Or.inl hs) (Or.inl hs')).1 hy.2
    _ ≤ 4 ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) * (∫⁻ z, ‖h z‖ₑ) / (N * s) :=
        measure_lt_maximalFunction_le volume h
    _ < K := by
        simp only [finrank_euclideanSpace_fin, eNorm_eq_self]
        rw [ENNReal.div_lt_iff (Or.inl hNs) (Or.inl hNs')]
        calc 4 ^ (n + 1) * ∫⁻ z, h z ≤ 1 * (s * K) := by rw [one_mul]; exact hI
          _ < N * (s * K) := ENNReal.mul_lt_mul_left (mul_ne_zero hs hK)
              (ENNReal.mul_ne_top hs' hK') hN
          _ = K * (N * s) := by ring

/-- **The covering argument, rescaled.** Let `S` have density at least `c` at its points below the
scale `R`, let `N > 1` with `θ = 4ⁿ⁺¹ ε c⁻¹ N^q < 1`, and suppose that the level sets of the maximal
function `f = M h` spread at every height `t` and every ball centred in `S` of radius at most `R`,
given `g ≤ D t` as well as `f ≤ t` at a point of the ball. If `4ⁿ⁺¹ ∫ h ≤ s ε |B(0, R)|`, then

`∫_S f^q ≤ (1 + A (1 + B D^{-q})) (s^q |S| + ∫_S g^q)`

with `A = N^q (1 - θ)⁻¹` and `B = θ (1 - N^{-q})⁻¹`: the `Lᵖ` bound of the covering lemma for
`f / s` and `g / (D s)`, multiplied back by `s^q`. -/
private theorem setLIntegral_maximalFunction_rpow_le_of_forall_volume_lt
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {h g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞}
    {N D s ε c : ℝ≥0∞} {R q : ℝ} (hg : Measurable g) (hq : 0 < q) (hN : 1 < N) (hNt : N ≠ ∞)
    (hD : D ≠ 0) (hD' : D ≠ ∞) (hs : s ≠ 0) (hs' : s ≠ ∞) (hθ : 4 ^ (n + 1) * ε / c * N ^ q < 1)
    (hdens : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * volume (ball x r) ≤ volume (ball x r ∩ S))
    (hK : ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ≠ 0) (hε : ε ≠ ∞)
    (hI : 4 ^ (n + 1) * ∫⁻ z, h z ≤
      s * (ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)))
    (hspread : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {t : ℝ≥0∞}, x ∈ S → r ≤ R →
      y ∈ ball x r → maximalFunction volume h y ≤ t → g y ≤ D * t →
        volume ({z | N * t < maximalFunction volume h z} ∩ ball x r) < ε * volume (ball x r)) :
    ∫⁻ z in S, maximalFunction volume h z ^ q ≤
      (1 + N ^ q * (1 - 4 ^ (n + 1) * ε / c * N ^ q)⁻¹ *
        (1 + 4 ^ (n + 1) * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)) *
          (s ^ q * volume S + ∫⁻ z in S, g z ^ q) := by
  have hσ : s ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hs) hs').ne'
  have hσ' : s ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le hs'
  have hDσ : (D * s) ^ q ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (mul_ne_zero hD hs)) (ENNReal.mul_ne_top hD' hs')).ne'
  -- The `Lᵖ` bound of the covering lemma for `f / s` and `g / (D s)`.
  have hcov := setLIntegral_rpow_le_of_forall_ball (μ := volume) (S := S) (R := R) (c := c)
    (ε := ε) (N := N) (p := q) (f := fun z => maximalFunction volume h z / s)
    (g := fun z => g z / (D * s)) ((measurable_maximalFunction volume h).div_const s).aemeasurable
    (hg.div_const _).aemeasurable hq hN (by rwa [finrank_euclideanSpace_fin]) hdens
    (volume_inter_lt_of_le_mul hN hNt hs hs' hK (ENNReal.mul_ne_top hε measure_ball_lt_top.ne) hI)
    fun k x hx _ r hr hfill => subset_union_of_forall_volume_lt hD hD' hs hs' hspread k x hx r hr
      hfill
  -- `∫_S (φ / b)^q = (∫_S φ^q) (b^q)⁻¹` for the two rescaled functions.
  have hdiv (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) {b : ℝ≥0∞} (hb : b ^ q ≠ 0) :
      ∫⁻ z in S, (φ z / b) ^ q = (∫⁻ z in S, φ z ^ q) * (b ^ q)⁻¹ := by
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hq.le, div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hb)
  beta_reduce at hcov
  rw [hdiv _ hσ, hdiv _ hDσ, finrank_euclideanSpace_fin, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 hD) hD').ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hq.le hD'))] at hcov
  set A := N ^ q * (1 - 4 ^ (n + 1) * ε / c * N ^ q)⁻¹
  set B := 4 ^ (n + 1) * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹
  set Y := ∫⁻ z in S, g z ^ q
  -- Multiply the bound back by `s^q`.
  calc ∫⁻ z in S, maximalFunction volume h z ^ q
      = (∫⁻ z in S, maximalFunction volume h z ^ q) * (s ^ q)⁻¹ * s ^ q := by
        rw [mul_assoc, ENNReal.inv_mul_cancel hσ hσ', mul_one]
    _ ≤ (volume S + A * (volume S + B * (Y * ((D ^ q)⁻¹ * (s ^ q)⁻¹)))) * s ^ q := by gcongr
    _ = s ^ q * volume S + A * (s ^ q * volume S) + A * B * (D ^ q)⁻¹ * Y * ((s ^ q)⁻¹ * s ^ q) :=
        by ring
    _ = s ^ q * volume S + A * (s ^ q * volume S) + A * B * (D ^ q)⁻¹ * Y := by
        rw [ENNReal.inv_mul_cancel hσ hσ', mul_one]
    _ ≤ (s ^ q * volume S + Y) + A * (s ^ q * volume S + Y) +
          A * B * (D ^ q)⁻¹ * (s ^ q * volume S + Y) := by
        gcongr
        exacts [le_self_add, le_self_add, le_add_self]
    _ = _ := by ring

/-- **The gradient is dominated by the maximal function of its square.** For `F` a.e. strongly
measurable on a measurable set `S` and `q ≥ 0`,
`∫_S ‖F‖^{2q} ≤ ∫_S M(‖1_S F‖²)^q`, since `‖1_S F‖² ≤ M(‖1_S F‖²)` almost everywhere by Lebesgue's
differentiation theorem. -/
private theorem setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : MeasurableSet S)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : AEStronglyMeasurable F (volume.restrict S)) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ z in S, ‖F z‖ₑ ^ (2 * q) ≤
      ∫⁻ z in S, maximalFunction volume (fun z => ‖S.indicator F z‖ₑ ^ (2 : ℝ)) z ^ q := by
  have hm : AEMeasurable (fun z => ‖‖S.indicator F z‖ₑ ^ (2 : ℝ)‖ₑ) volume := by
    simp only [eNorm_eq_self]
    exact ((aestronglyMeasurable_indicator_iff hS).2 hF).eNorm.pow_const _
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_enorm_le_maximalFunction (μ := volume) hm),
    ae_restrict_mem hS] with z hle hz
  rw [eNorm_eq_self, indicator_of_mem hz] at hle
  rw [ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow hle hq

/-- **The maximal inequality for the squared datum.** For `G` a.e. strongly measurable on a
measurable set `S` and `q > 1`, `∫_S M(‖1_S G‖²)^q ≤ C ∫_S ‖G‖^{2q}` with the constant
`C = TauCeti.maximalFunctionConst (n + 1) q` of the strong-type maximal inequality. -/
private theorem setLIntegral_maximalFunction_rpow_le_mul_setLIntegral_enorm_rpow
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : MeasurableSet S)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : AEStronglyMeasurable G (volume.restrict S)) {q : ℝ} (hq : 1 < q) :
    ∫⁻ z in S, maximalFunction volume (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) z ^ q ≤
      maximalFunctionConst (n + 1) q * ∫⁻ z in S, ‖G z‖ₑ ^ (2 * q) := by
  have hm : AEMeasurable (fun z => ‖‖S.indicator G z‖ₑ ^ (2 : ℝ)‖ₑ) volume := by
    simp only [eNorm_eq_self]
    exact ((aestronglyMeasurable_indicator_iff hS).2 hG).eNorm.pow_const _
  calc _ ≤ ∫⁻ z, maximalFunction volume (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) z ^ q :=
        setLIntegral_le_lintegral _ _
    _ ≤ maximalFunctionConst (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) q *
          ∫⁻ z, ‖‖S.indicator G z‖ₑ ^ (2 : ℝ)‖ₑ ^ q :=
        lintegral_rpow_maximalFunction_le volume hm hq
    _ = maximalFunctionConst (n + 1) q * ∫⁻ z in S, ‖G z‖ₑ ^ (2 * q) := by
        rw [finrank_euclideanSpace_fin, ← lintegral_indicator hS]
        congr 1
        refine lintegral_congr fun z => ?_
        rw [eNorm_eq_self, ← ENNReal.rpow_mul, eNorm_indicator_eq_indicator_eNorm]
        have h2q : (0 : ℝ) < 2 * q := by positivity
        by_cases hz : z ∈ S <;> simp [hz, ENNReal.zero_rpow_of_pos h2q]

/-- **The `Lᵖ` bound for the gradient from the covering argument.** Under the hypotheses of the
rescaled covering argument for `h = ‖1_S F‖²` and `g = M(‖1_S G‖²)`,
`∫_S ‖F‖^{2q} ≤ K (s^q |S| + ∫_S ‖G‖^{2q})` with `K = (1 + A (1 + B D^{-q})) max(1, C_M)`, where
`C_M` is the constant of the strong-type maximal inequality. -/
private theorem setLIntegral_enorm_rpow_le_of_forall_volume_lt
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : MeasurableSet S)
    {F G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : AEStronglyMeasurable F (volume.restrict S))
    (hG : AEStronglyMeasurable G (volume.restrict S)) {N D s ε c : ℝ≥0∞} {R q : ℝ} (hq : 1 < q)
    (hN : 1 < N) (hNt : N ≠ ∞) (hD : D ≠ 0) (hD' : D ≠ ∞) (hs : s ≠ 0) (hs' : s ≠ ∞)
    (hθ : 4 ^ (n + 1) * ε / c * N ^ q < 1)
    (hdens : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * volume (ball x r) ≤ volume (ball x r ∩ S))
    (hK : ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R) ≠ 0) (hε : ε ≠ ∞)
    (hI : 4 ^ (n + 1) * ∫⁻ z, ‖S.indicator F z‖ₑ ^ (2 : ℝ) ≤
      s * (ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)))
    (hspread : ∀ {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {t : ℝ≥0∞}, x ∈ S → r ≤ R →
      y ∈ ball x r → maximalFunction volume (fun z => ‖S.indicator F z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) y ≤ D * t →
        volume ({z | N * t < maximalFunction volume (fun z => ‖S.indicator F z‖ₑ ^ (2 : ℝ)) z} ∩
          ball x r) < ε * volume (ball x r)) :
    ∫⁻ z in S, ‖F z‖ₑ ^ (2 * q) ≤
      (1 + N ^ q * (1 - 4 ^ (n + 1) * ε / c * N ^ q)⁻¹ *
        (1 + 4 ^ (n + 1) * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)) *
          max 1 (maximalFunctionConst (n + 1) q) *
            (s ^ q * volume S + ∫⁻ z in S, ‖G z‖ₑ ^ (2 * q)) := by
  set K := 1 + N ^ q * (1 - 4 ^ (n + 1) * ε / c * N ^ q)⁻¹ *
    (1 + 4 ^ (n + 1) * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)
  calc ∫⁻ z in S, ‖F z‖ₑ ^ (2 * q)
      ≤ ∫⁻ z in S, maximalFunction volume (fun z => ‖S.indicator F z‖ₑ ^ (2 : ℝ)) z ^ q :=
        setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow hS hF (by linarith)
    _ ≤ K * (s ^ q * volume S +
          ∫⁻ z in S, maximalFunction volume (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) z ^ q) :=
        setLIntegral_maximalFunction_rpow_le_of_forall_volume_lt (measurable_maximalFunction _ _)
          (by linarith) hN hNt hD hD' hs hs' hθ hdens hK hε hI hspread
    _ ≤ K * (max 1 (maximalFunctionConst (n + 1) q) * (s ^ q * volume S) +
          max 1 (maximalFunctionConst (n + 1) q) * ∫⁻ z in S, ‖G z‖ₑ ^ (2 * q)) := by
        gcongr K * ?_
        refine add_le_add (le_mul_of_one_le_left' (le_max_left _ _)) ?_
        exact (setLIntegral_maximalFunction_rpow_le_mul_setLIntegral_enorm_rpow hS hG hq).trans
          (by gcongr; exact le_max_right _ _)
    _ = _ := by ring

/-- **Taking `p`-th roots.** If `X ≤ C ((κ I / V)^(p/2) |S| + J)` with `p ≥ 1`, then
`X^(1/p) ≤ C^(1/p) (1 + κ^(1/2)) (J^(1/p) + |S|^(1/p) V^(-1/2) I^(1/2))`. -/
private theorem rpow_inv_le_of_le_mul {X J I V κ μS C : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (h : X ≤ C * ((κ * (I * V⁻¹)) ^ (p / 2) * μS + J)) :
    X ^ p⁻¹ ≤ C ^ p⁻¹ * (1 + κ ^ (2⁻¹ : ℝ)) *
      (J ^ p⁻¹ + μS ^ p⁻¹ * V ^ (-2⁻¹ : ℝ) * I ^ (2⁻¹ : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hexp : p / 2 * p⁻¹ = 2⁻¹ := by field_simp
  calc X ^ p⁻¹ ≤ (C * ((κ * (I * V⁻¹)) ^ (p / 2) * μS + J)) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow h (inv_nonneg.2 hp0.le)
    _ = C ^ p⁻¹ * ((κ * (I * V⁻¹)) ^ (p / 2) * μS + J) ^ p⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le)
    _ ≤ C ^ p⁻¹ * (((κ * (I * V⁻¹)) ^ (p / 2) * μS) ^ p⁻¹ + J ^ p⁻¹) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (inv_nonneg.2 hp0.le) (inv_le_one_of_one_le₀ hp)
    _ = C ^ p⁻¹ * (κ ^ (2⁻¹ : ℝ) * (μS ^ p⁻¹ * V ^ (-2⁻¹ : ℝ) * I ^ (2⁻¹ : ℝ)) + J ^ p⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul, hexp,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ENNReal.rpow_neg]
        ring
    _ ≤ C ^ p⁻¹ * ((1 + κ ^ (2⁻¹ : ℝ)) *
          (J ^ p⁻¹ + μS ^ p⁻¹ * V ^ (-2⁻¹ : ℝ) * I ^ (2⁻¹ : ℝ))) := by
        gcongr
        calc κ ^ (2⁻¹ : ℝ) * (μS ^ p⁻¹ * V ^ (-2⁻¹ : ℝ) * I ^ (2⁻¹ : ℝ)) + J ^ p⁻¹
            ≤ (J ^ p⁻¹ + μS ^ p⁻¹ * V ^ (-2⁻¹ : ℝ) * I ^ (2⁻¹ : ℝ)) + κ ^ (2⁻¹ : ℝ) *
                (J ^ p⁻¹ + μS ^ p⁻¹ * V ^ (-2⁻¹ : ℝ) * I ^ (2⁻¹ : ℝ)) := by
              rw [add_comm]
              gcongr
              exacts [le_self_add, le_add_self]
          _ = _ := by ring
    _ = _ := by ring

/-- The choice `ε = 8^{-(n+1)} / (2 · 4ⁿ⁺¹ m)` of the covering fraction gives
`4ⁿ⁺¹ ε c⁻¹ m = 1/2 < 1` for the density `c = 8^{-(n+1)}`. -/
private theorem four_pow_mul_ofReal_div_ofReal_mul_lt_one {m : ℝ} (hm : 0 < m) :
    4 ^ (n + 1) * ENNReal.ofReal ((1 / 8) ^ (n + 1) / (2 * 4 ^ (n + 1) * m)) /
      ENNReal.ofReal ((1 / 8) ^ (n + 1)) * ENNReal.ofReal m < 1 := by
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
  field_simp
  norm_num

/-- A `(δ, R)`-Reifenberg-flat subset of `ℝ^{n+1}` with `0 ≤ δ ≤ 1/2` has density at least
`8^{-(n+1)}` at each of its points and every scale up to `2 R`. -/
private theorem ofReal_mul_volume_ball_le_volume_ball_inter_of_isReifenbergFlat
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {δ R : ℝ} (h : Ω.IsReifenbergFlat δ R)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Ω) {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ENNReal.ofReal ((1 / 8) ^ (n + 1)) * volume (ball x r) ≤ volume (ball x r ∩ Ω) := by
  refine le_trans ?_ (h.ofReal_mul_measure_ball_le_measure_ball_inter_of_mem volume hδ0
    (by linarith) hx hr hrR)
  rw [finrank_euclideanSpace_fin]
  gcongr ENNReal.ofReal (?_ ^ _) * _
  linarith

/-- **Normalizing and taking `p`-th roots.** Let `2 < p < ∞`, `ε > 0` and `R₀ > 0`, let
`F ∈ L²(S)` and `I = ‖1_S F‖²_{L²}`, and suppose that

`∫_S ‖F‖ᵖ ≤ K (s^(p/2) |S| + ∫_S ‖G‖ᵖ)`

for every `s ∈ (0, ∞)` with `4ⁿ⁺¹ I ≤ s ε |B(0, R₀ / 80)|`. Then, with `κ = 4ⁿ⁺¹ 80ⁿ⁺¹ / ε`,

`‖F‖_{Lᵖ(S)} ≤ K^(1/p) (1 + κ^(1/2)) (‖G‖_{Lᵖ(S)} + |S|^(1/p) |B(0, R₀)|^(-1/2) ‖F‖_{L²(S)})`,

by the choice `s = κ I / |B(0, R₀)|`, for which `4ⁿ⁺¹ I = s ε |B(0, R₀ / 80)|`. -/
private theorem eLpNorm_le_of_forall_setLIntegral_le {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : MeasurableSet S) {F G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : AEStronglyMeasurable F (volume.restrict S)) (hF2 : MemLp F 2 (volume.restrict S))
    (hG : AEStronglyMeasurable G (volume.restrict S)) {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    {K : ℝ≥0∞} {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀)
    (hX : ∀ s : ℝ≥0∞, s ≠ 0 → s ≠ ∞ → 4 ^ (n + 1) * ∫⁻ z, ‖S.indicator F z‖ₑ ^ (2 : ℝ) ≤
      s * (ENNReal.ofReal ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))) →
        ∫⁻ z in S, ‖F z‖ₑ ^ p.toReal ≤
          K * (s ^ (p.toReal / 2) * volume S + ∫⁻ z in S, ‖G z‖ₑ ^ p.toReal)) :
    eLpNorm F p (volume.restrict S) ≤ K ^ p.toReal⁻¹ *
      (1 + (4 ^ (n + 1) * ENNReal.ofReal (80 ^ (n + 1)) / ENNReal.ofReal ε) ^ (2⁻¹ : ℝ)) *
        (eLpNorm G p (volume.restrict S) + volume S ^ p.toReal⁻¹ *
          volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀) ^ (-2⁻¹ : ℝ) *
            eLpNorm F 2 (volume.restrict S)) := by
  set κ := 4 ^ (n + 1) * ENNReal.ofReal (80 ^ (n + 1)) / ENNReal.ofReal ε
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀)
  set I := ∫⁻ z, ‖S.indicator F z‖ₑ ^ (2 : ℝ)
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ hR₀).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hI2 : eLpNorm F 2 (volume.restrict S) = I ^ (2⁻¹ : ℝ) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((aestronglyMeasurable_indicator_iff hS).2 hF)]
    norm_num [I]
  rcases eq_or_ne I 0 with hI0 | hI0
  · -- If `F = 0` almost everywhere on `S`, there is nothing to prove.
    have hF0 : F =ᵐ[volume.restrict S] 0 := (eLpNorm_eq_zero_iff two_ne_zero).1
      (by rw [hI2, hI0, ENNReal.zero_rpow_of_pos (by norm_num)])
    rw [eLpNorm_congr_ae hF0, eLpNorm_zero]
    exact bot_le
  have hIt : I ≠ ⊤ := by
    have hI : I = eLpNorm F 2 (volume.restrict S) ^ (2 : ℝ) := by
      rw [hI2, ← ENNReal.rpow_mul]; norm_num
    rw [hI]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF2.ne
  -- The normalization `s = κ I / |B(0, R₀)|`, with `4ⁿ⁺¹ I = s ε |B(0, R₀ / 80)|`.
  have hV : V = ENNReal.ofReal (80 ^ (n + 1)) *
      volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80)) := by
    have h := Measure.addHaar_ball_mul volume (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (by norm_num : (0 : ℝ) ≤ 80) (R₀ / 80)
    rwa [show (80 : ℝ) * (R₀ / 80) = R₀ by ring, finrank_euclideanSpace_fin] at h
  have hIs : 4 ^ (n + 1) * I ≤ κ * (I * V⁻¹) *
      (ENNReal.ofReal ε * volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80))) := by
    refine le_of_eq ?_
    calc 4 ^ (n + 1) * I = 4 ^ (n + 1) * I * ((ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal ε) *
          (V⁻¹ * V) := by
          rw [ENNReal.inv_mul_cancel hε0 ENNReal.ofReal_ne_top, ENNReal.inv_mul_cancel hV0 hVt]
          ring
      _ = 4 ^ (n + 1) * I * ((ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal ε) * (V⁻¹ *
          (ENNReal.ofReal (80 ^ (n + 1)) *
            volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / 80)))) := by rw [← hV]
      _ = _ := by simp only [κ, div_eq_mul_inv]; ring
  have hs : κ * (I * V⁻¹) ≠ 0 := mul_ne_zero
    (ENNReal.div_ne_zero.2 ⟨by positivity, ENNReal.ofReal_ne_top⟩)
    (mul_ne_zero hI0 (ENNReal.inv_ne_zero.2 hVt))
  have hs' : κ * (I * V⁻¹) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.div_ne_top (by finiteness) hε0)
    (ENNReal.mul_ne_top hIt (ENNReal.inv_ne_top.2 hV0))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG, hI2, one_div]
  exact rpow_inv_le_of_le_mul (by simpa using ENNReal.toReal_mono hp_top (one_le_two.trans hp.le))
    (hX _ hs hs' hIs)

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains, `2 < p < ∞`.** Let `2 < p < ∞` and
`0 < λ`. There are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the
following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat for
some `R₀ > 0`. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, with mean
oscillation at most `δ λ` relative to `Ω` on every ball `B` of radius at most `R₀`: some constant
matrix `A_B`, uniformly elliptic on `Ω` with the same constants, has `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`.
Let `G ∈ L²(Ω) ∩ Lᵖ(Ω)` and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. Then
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
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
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
    simpa only [ENNReal.ofReal_toReal hNq'] using
      four_pow_mul_ofReal_div_ofReal_mul_lt_one (n := n) hNr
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
    have h3 := ENNReal.inv_ne_top.2
      (ENNReal.rpow_pos (p := q) (pos_iff_ne_zero.2 hD) ENNReal.ofReal_ne_top).ne'
    simp only [K]
    finiteness
  refine ⟨(K ^ p.toReal⁻¹ * (1 + (4 ^ (n + 1) * ENNReal.ofReal (80 ^ (n + 1)) /
    ENNReal.ofReal ε) ^ (2⁻¹ : ℝ))).toNNReal, min δ (1 / 2), lt_min hδ (by norm_num),
    fun {Omega a G u R₀} ha ham hfin hG2 hu hR₀ hflat hosc hGp => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  have hS : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Omega.isOpen.measurableSet
  have hbound := eLpNorm_le_of_forall_setLIntegral_le hS (Lp.aestronglyMeasurable _)
    (Lp.memLp _) hG2.aestronglyMeasurable hp hp_top (K := K) hε hR₀ fun s hs hs' hIs => by
      -- The covering argument at the normalization `s`, at scales up to `R₀ / 80`.
      simpa only [h2q] using setLIntegral_enorm_rpow_le_of_forall_volume_lt hS
        (Lp.aestronglyMeasurable _) hG2.aestronglyMeasurable hq hN hNt hD ENNReal.ofReal_ne_top hs
        hs' hθ (fun x hx r hr => ofReal_mul_volume_ball_le_volume_ball_inter_of_isReifenbergFlat
          hflat (le_min hδ.le (by norm_num)) (min_le_right _ _) hx hr.1 (by linarith [hr.2]))
        (mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' (measure_ball_pos volume _ (by linarith)).ne')
        ENNReal.ofReal_ne_top hIs fun hx hr hy hf hg => hspread ha ham hfin hG2 hu
          (hflat.mono (min_le_left _ _) le_rfl) (fun z ρ hρ hρR => (hosc z ρ hρ hρR).imp
            fun A hA => ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlam.le)⟩)
          hx (by linarith) hy hf hg
  -- The right side is finite, so `∇u ∈ Lᵖ(Ω)`.
  refine ⟨hbound.trans_lt (ENNReal.mul_lt_top (by finiteness)
    (ENNReal.add_lt_top.2 ⟨hGp.eLpNorm_lt_top, ?_⟩)), hbound⟩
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
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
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
  intro Omega a G u R₀ ha ham hfin hG2 hu hR₀ hflat hosc hGp
  obtain ⟨hmem, hle⟩ := h ha ham hfin hG2 hu hR₀ hflat hosc hGp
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

end PDE

end TauCeti
