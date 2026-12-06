/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.LevelSetDecay
public import TauCeti.MeasureTheory.Integral.MaximalFunction.SetLIntegral

/-!
# Decay of the level sets of a maximal function

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension `n`.
This file specializes the `Lᵖ` bound of the Byun–Wang covering lemma
(`TauCeti.setLIntegral_rpow_le_of_forall_ball`) to the situation of the Caffarelli–Peral and
Byun–Wang `W^{1,p}` estimates: the function whose level sets spread is a maximal function
`f = M h`, and the spreading holds at every height `t` rather than only at the powers of `N`.

* **The spreading at the rescaled heights** (`TauCeti.subset_union_of_forall_measure_lt`). If the
  level sets of `f` spread at every height `t` given `g ≤ D t` as well as `f ≤ t` at a point of
  the ball, then the level sets of `f / s` spread at the heights `Nᵏ` relative to `g / (D s)`, as
  the covering lemma requires.
* **The rescaled covering argument**
  (`TauCeti.setLIntegral_maximalFunction_rpow_le_of_forall_measure_lt`). If moreover
  `4ⁿ ∫ h ≤ s ε μ(B(0, R))`, then `∫_S (M h)^q ≤ K (s^q μ S + ∫_S g^q)` with an explicit `K`.
* **The bound for a function and a datum**
  (`TauCeti.setLIntegral_enorm_rpow_le_of_forall_measure_lt`). For `h = ‖1_S F‖^r` and
  `g = M(‖1_S G‖^r)`, the maximal inequalities turn the previous bound into
  `∫_S ‖F‖^{rq} ≤ K' (s^q μ S + ∫_S ‖G‖^{rq})`.
* **Normalization** (`TauCeti.eLpNorm_le_of_forall_setLIntegral_le`). If the bound
  `∫_S ‖F‖ᵖ ≤ K (s^(p/2) μ S + ∫_S ‖G‖ᵖ)` holds for every `s` with
  `4ⁿ ‖F‖²_{L²(S)} ≤ s ε μ(B(0, ρ))`, then the choice `s = 4ⁿ ‖F‖²_{L²(S)} / (ε μ(B(0, ρ)))` gives
  `‖F‖_{Lᵖ(S)} ≤ C (‖G‖_{Lᵖ(S)} + μ(S)^(1/p) μ(B(0, R₀))^(-1/2) ‖F‖_{L²(S)})`, `R₀ = a ρ`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, proof of Theorem 1.5.
* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace TauCeti

section Spreading

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- **The spreading hypothesis of the covering lemma at the rescaled heights.** Suppose that the
level sets of `f` spread at every height `t` and every ball `B(x, r)` with `x ∈ S` and `r ≤ R`: if
`f(y) ≤ t` and `g(y) ≤ D t` at some `y ∈ B(x, r)`, then `{f > N t}` fills less than a fraction `ε`
of `B(x, r)`. Then a ball `B(x, r)`, `x ∈ S`, `r ≤ R`, which `S ∩ {f / s > N^{k+1}}` fills to a
fraction at least `ε` has its part in `S` inside `{f / s > Nᵏ} ∪ {g / (D s) > Nᵏ}`. -/
theorem subset_union_of_forall_measure_lt {S : Set X} {f g : X → ℝ≥0∞} {N D s ε : ℝ≥0∞} {R : ℝ}
    (hD : D ≠ 0) (hD' : D ≠ ∞) (hs : s ≠ 0) (hs' : s ≠ ∞)
    (hspread : ∀ {x y : X} {r : ℝ} {t : ℝ≥0∞}, x ∈ S → r ≤ R → y ∈ ball x r → f y ≤ t →
      g y ≤ D * t → μ ({z | N * t < f z} ∩ ball x r) < ε * μ (ball x r))
    (k : ℕ) {x : X} (hx : x ∈ S) {r : ℝ} (hr : r ≤ R)
    (hfill : ε * μ (ball x r) ≤ μ (S ∩ {y | N ^ (k + 1) < f y / s} ∩ ball x r)) :
    ball x r ∩ S ⊆ {y | N ^ k < f y / s} ∪ {y | N ^ k < g y / (D * s)} := by
  intro y hy
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  -- At `y`, `f(y) ≤ t` and `g(y) ≤ D t` for `t = Nᵏ s`.
  have hf : f y ≤ N ^ k * s := (ENNReal.div_le_iff hs hs').1 hcon.1
  have hg : g y ≤ D * (N ^ k * s) :=
    ((ENNReal.div_le_iff (mul_ne_zero hD hs) (ENNReal.mul_ne_top hD' hs')).1 hcon.2).trans_eq
      (by ring)
  refine (hspread hx hr hy.1 hf hg).not_ge (hfill.trans (measure_mono fun z hz => ⟨?_, hz.2⟩))
  have hz' : N ^ (k + 1) * s < f z :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hs) (Or.inl hs')).1 hz.1.2
  exact hz'.trans_eq' (by ring)

end Spreading

section Haar

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup V]

/-- **The covering argument for a maximal function, rescaled.** Let `S` have density at least `c`
at its points below the scale `R`, let `N > 1` with `θ = 4ⁿ ε c⁻¹ N^q < 1`, `n` the dimension, and
suppose that the level sets of the maximal function `f = M h` spread at every height `t` and every
ball centred in `S` of radius at most `R`, given `g ≤ D t` as well as `f ≤ t` at a point of the
ball. If `4ⁿ ∫ h ≤ s ε μ(B(0, R))`, then

`∫_S f^q ≤ (1 + A (1 + B D^{-q})) (s^q μ S + ∫_S g^q)`

with `A = N^q (1 - θ)⁻¹` and `B = θ (1 - N^{-q})⁻¹`: the `Lᵖ` bound of the covering lemma
`TauCeti.setLIntegral_rpow_le_of_forall_ball` for `f / s` and `g / (D s)`, multiplied back by
`s^q`. -/
theorem setLIntegral_maximalFunction_rpow_le_of_forall_measure_lt {S : Set E} {h g : E → ℝ≥0∞}
    {N D s ε c : ℝ≥0∞} {R q : ℝ} (hg : AEMeasurable g (μ.restrict S)) (hq : 0 < q) (hN : 1 < N)
    (hNt : N ≠ ∞) (hD : D ≠ 0) (hD' : D ≠ ∞) (hs : s ≠ 0) (hs' : s ≠ ∞)
    (hθ : 4 ^ finrank ℝ E * ε / c * N ^ q < 1)
    (hdens : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hK : ε * μ (ball (0 : E) R) ≠ 0) (hε : ε ≠ ∞)
    (hI : 4 ^ finrank ℝ E * ∫⁻ z, h z ∂μ ≤ s * (ε * μ (ball (0 : E) R)))
    (hspread : ∀ {x y : E} {r : ℝ} {t : ℝ≥0∞}, x ∈ S → r ≤ R → y ∈ ball x r →
      maximalFunction μ h y ≤ t → g y ≤ D * t →
        μ ({z | N * t < maximalFunction μ h z} ∩ ball x r) < ε * μ (ball x r)) :
    ∫⁻ z in S, maximalFunction μ h z ^ q ∂μ ≤
      (1 + N ^ q * (1 - 4 ^ finrank ℝ E * ε / c * N ^ q)⁻¹ *
        (1 + 4 ^ finrank ℝ E * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)) *
          (s ^ q * μ S + ∫⁻ z in S, g z ^ q ∂μ) := by
  have hσ : s ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hs) hs').ne'
  have hσ' : s ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le hs'
  have hDσ : (D * s) ^ q ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (mul_ne_zero hD hs)) (ENNReal.mul_ne_top hD' hs')).ne'
  -- The `Lᵖ` bound of the covering lemma for `f / s` and `g / (D s)`.
  have hcov := setLIntegral_rpow_le_of_forall_ball (μ := μ) (S := S) (R := R) (c := c)
    (ε := ε) (N := N) (p := q) (f := fun z => maximalFunction μ h z / s)
    (g := fun z => g z / (D * s)) ((measurable_maximalFunction μ h).div_const s).aemeasurable
    (hg.div_const _) hq hN hθ hdens
    ((measure_mono inter_subset_right).trans_lt (measure_setOf_lt_maximalFunction_div_lt hN hNt hs
      hs' hK (ENNReal.mul_ne_top hε measure_ball_lt_top.ne) hI))
    fun k x hx _ r hr hfill => subset_union_of_forall_measure_lt hD hD' hs hs' hspread k hx hr.2
      hfill
  -- `∫_S (φ / b)^q = (∫_S φ^q) (b^q)⁻¹` for the two rescaled functions.
  have hdiv (φ : E → ℝ≥0∞) {b : ℝ≥0∞} (hb : b ^ q ≠ 0) :
      ∫⁻ z in S, (φ z / b) ^ q ∂μ = (∫⁻ z in S, φ z ^ q ∂μ) * (b ^ q)⁻¹ := by
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hq.le, div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hb)
  beta_reduce at hcov
  rw [hdiv _ hσ, hdiv _ hDσ, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.2 hD) hD').ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hq.le hD'))] at hcov
  set A := N ^ q * (1 - 4 ^ finrank ℝ E * ε / c * N ^ q)⁻¹
  set B := 4 ^ finrank ℝ E * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹
  set Y := ∫⁻ z in S, g z ^ q ∂μ
  -- Multiply the bound back by `s^q`.
  calc ∫⁻ z in S, maximalFunction μ h z ^ q ∂μ
      = (∫⁻ z in S, maximalFunction μ h z ^ q ∂μ) * (s ^ q)⁻¹ * s ^ q := by
        rw [mul_assoc, ENNReal.inv_mul_cancel hσ hσ', mul_one]
    _ ≤ (μ S + A * (μ S + B * (Y * ((D ^ q)⁻¹ * (s ^ q)⁻¹)))) * s ^ q := by gcongr
    _ = s ^ q * μ S + A * (s ^ q * μ S) + A * B * (D ^ q)⁻¹ * Y * ((s ^ q)⁻¹ * s ^ q) := by ring
    _ = s ^ q * μ S + A * (s ^ q * μ S) + A * B * (D ^ q)⁻¹ * Y := by
        rw [ENNReal.inv_mul_cancel hσ hσ', mul_one]
    _ ≤ (s ^ q * μ S + Y) + A * (s ^ q * μ S + Y) + A * B * (D ^ q)⁻¹ * (s ^ q * μ S + Y) := by
        gcongr
        exacts [le_self_add, le_self_add, le_add_self]
    _ = _ := by ring

/-- **The covering argument for a function and a datum.** Let `r > 0` and `q > 1`. Under the
hypotheses of `TauCeti.setLIntegral_maximalFunction_rpow_le_of_forall_measure_lt` for
`h = ‖1_S F‖^r` and `g = M(‖1_S G‖^r)`,

`∫_S ‖F‖^{rq} ≤ K (s^q μ S + ∫_S ‖G‖^{rq})`

with `K = (1 + A (1 + B D^{-q})) max(1, C_M)`, where `C_M = TauCeti.maximalFunctionConst n q` is
the constant of the strong-type maximal inequality: the maximal function dominates `‖1_S F‖^r`,
and the strong-type inequality bounds `∫_S g^q`. -/
theorem setLIntegral_enorm_rpow_le_of_forall_measure_lt {S : Set E} (hS : MeasurableSet S)
    {F G : E → V} (hF : AEStronglyMeasurable F (μ.restrict S))
    (hG : AEStronglyMeasurable G (μ.restrict S)) {N D s ε c : ℝ≥0∞} {R r q : ℝ} (hr : 0 < r)
    (hq : 1 < q) (hN : 1 < N) (hNt : N ≠ ∞) (hD : D ≠ 0) (hD' : D ≠ ∞) (hs : s ≠ 0)
    (hs' : s ≠ ∞) (hθ : 4 ^ finrank ℝ E * ε / c * N ^ q < 1)
    (hdens : ∀ x ∈ S, ∀ ρ ∈ Ioc 0 R, c * μ (ball x ρ) ≤ μ (ball x ρ ∩ S))
    (hK : ε * μ (ball (0 : E) R) ≠ 0) (hε : ε ≠ ∞)
    (hI : 4 ^ finrank ℝ E * ∫⁻ z, ‖S.indicator F z‖ₑ ^ r ∂μ ≤ s * (ε * μ (ball (0 : E) R)))
    (hspread : ∀ {x y : E} {ρ : ℝ} {t : ℝ≥0∞}, x ∈ S → ρ ≤ R → y ∈ ball x ρ →
      maximalFunction μ (fun z => ‖S.indicator F z‖ₑ ^ r) y ≤ t →
      maximalFunction μ (fun z => ‖S.indicator G z‖ₑ ^ r) y ≤ D * t →
        μ ({z | N * t < maximalFunction μ (fun z => ‖S.indicator F z‖ₑ ^ r) z} ∩ ball x ρ) <
          ε * μ (ball x ρ)) :
    ∫⁻ z in S, ‖F z‖ₑ ^ (r * q) ∂μ ≤
      (1 + N ^ q * (1 - 4 ^ finrank ℝ E * ε / c * N ^ q)⁻¹ *
        (1 + 4 ^ finrank ℝ E * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)) *
          max 1 (maximalFunctionConst (finrank ℝ E) q) *
            (s ^ q * μ S + ∫⁻ z in S, ‖G z‖ₑ ^ (r * q) ∂μ) := by
  set K := 1 + N ^ q * (1 - 4 ^ finrank ℝ E * ε / c * N ^ q)⁻¹ *
    (1 + 4 ^ finrank ℝ E * ε / c * N ^ q * (1 - (N ^ q)⁻¹)⁻¹ * (D ^ q)⁻¹)
  set C := max 1 (maximalFunctionConst (finrank ℝ E) q)
  calc ∫⁻ z in S, ‖F z‖ₑ ^ (r * q) ∂μ
      ≤ ∫⁻ z in S, maximalFunction μ (fun z => ‖S.indicator F z‖ₑ ^ r) z ^ q ∂μ :=
        setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow hS hF (by linarith)
    _ ≤ K * (s ^ q * μ S +
          ∫⁻ z in S, maximalFunction μ (fun z => ‖S.indicator G z‖ₑ ^ r) z ^ q ∂μ) :=
        setLIntegral_maximalFunction_rpow_le_of_forall_measure_lt
          (measurable_maximalFunction _ _).aemeasurable (by linarith) hN hNt hD hD' hs hs' hθ hdens
          hK hε hI hspread
    _ ≤ K * (C * (s ^ q * μ S) + C * ∫⁻ z in S, ‖G z‖ₑ ^ (r * q) ∂μ) := by
        gcongr K * ?_
        refine add_le_add (le_mul_of_one_le_left' (le_max_left _ _)) ?_
        exact (setLIntegral_maximalFunction_rpow_le_mul_setLIntegral_enorm_rpow hS hG hr hq).trans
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

/-- **Normalizing and taking `p`-th roots.** Let `1 ≤ p < ∞`, `ε > 0`, `R₀ > 0` and `a > 0`, let
`F ∈ L²(S)` and `I = ‖1_S F‖²_{L²}`, and suppose that

`∫_S ‖F‖ᵖ ≤ K (s^(p/2) μ S + ∫_S ‖G‖ᵖ)`

for every `s ∈ (0, ∞)` with `4ⁿ I ≤ s ε μ(B(0, R₀ / a))`, `n` the dimension. Then, with
`κ = 4ⁿ aⁿ / ε`,

`‖F‖_{Lᵖ(S)} ≤ K^(1/p) (1 + κ^(1/2)) (‖G‖_{Lᵖ(S)} + μ(S)^(1/p) μ(B(0, R₀))^(-1/2) ‖F‖_{L²(S)})`,

by the choice `s = κ I / μ(B(0, R₀))`, for which `4ⁿ I = s ε μ(B(0, R₀ / a))`. -/
theorem eLpNorm_le_of_forall_setLIntegral_le {S : Set E} (hS : MeasurableSet S) {F G : E → V}
    (hF2 : MemLp F 2 (μ.restrict S)) (hG : AEStronglyMeasurable G (μ.restrict S)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {K : ℝ≥0∞} {ε R₀ a : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀)
    (ha : 0 < a)
    (hX : ∀ s : ℝ≥0∞, s ≠ 0 → s ≠ ∞ → 4 ^ finrank ℝ E * ∫⁻ z, ‖S.indicator F z‖ₑ ^ (2 : ℝ) ∂μ ≤
      s * (ENNReal.ofReal ε * μ (ball (0 : E) (R₀ / a))) →
        ∫⁻ z in S, ‖F z‖ₑ ^ p.toReal ∂μ ≤
          K * (s ^ (p.toReal / 2) * μ S + ∫⁻ z in S, ‖G z‖ₑ ^ p.toReal ∂μ)) :
    eLpNorm F p (μ.restrict S) ≤ K ^ p.toReal⁻¹ *
      (1 + (4 ^ finrank ℝ E * ENNReal.ofReal (a ^ finrank ℝ E) / ENNReal.ofReal ε) ^ (2⁻¹ : ℝ)) *
        (eLpNorm G p (μ.restrict S) + μ S ^ p.toReal⁻¹ * μ (ball (0 : E) R₀) ^ (-2⁻¹ : ℝ) *
          eLpNorm F 2 (μ.restrict S)) := by
  set κ := 4 ^ finrank ℝ E * ENNReal.ofReal (a ^ finrank ℝ E) / ENNReal.ofReal ε
  set V := μ (ball (0 : E) R₀)
  set I := ∫⁻ z, ‖S.indicator F z‖ₑ ^ (2 : ℝ) ∂μ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hV0 : V ≠ 0 := (measure_ball_pos μ _ hR₀).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hI2 : eLpNorm F 2 (μ.restrict S) = I ^ (2⁻¹ : ℝ) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((aestronglyMeasurable_indicator_iff hS).2 hF2.aestronglyMeasurable)]
    norm_num [I]
  rcases eq_or_ne I 0 with hI0 | hI0
  · -- If `F = 0` almost everywhere on `S`, there is nothing to prove.
    have hF0 : F =ᵐ[μ.restrict S] 0 := (eLpNorm_eq_zero_iff two_ne_zero).1
      (by rw [hI2, hI0, ENNReal.zero_rpow_of_pos (by norm_num)])
    rw [eLpNorm_congr_ae hF0, eLpNorm_zero]
    exact bot_le
  have hIt : I ≠ ⊤ := by
    have hI : I = eLpNorm F 2 (μ.restrict S) ^ (2 : ℝ) := by
      rw [hI2, ← ENNReal.rpow_mul]; norm_num
    rw [hI]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF2.eLpNorm_ne_top
  -- The normalization `s = κ I / μ(B(0, R₀))`, with `4ⁿ I = s ε μ(B(0, R₀ / a))`.
  have hV : V = ENNReal.ofReal (a ^ finrank ℝ E) * μ (ball (0 : E) (R₀ / a)) := by
    have h := Measure.addHaar_ball_mul_of_pos μ (0 : E) ha (R₀ / a)
    rwa [show a * (R₀ / a) = R₀ by field_simp] at h
  have hIs : 4 ^ finrank ℝ E * I ≤ κ * (I * V⁻¹) *
      (ENNReal.ofReal ε * μ (ball (0 : E) (R₀ / a))) := by
    refine le_of_eq ?_
    calc 4 ^ finrank ℝ E * I = 4 ^ finrank ℝ E * I * ((ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal ε) *
          (V⁻¹ * V) := by
          rw [ENNReal.inv_mul_cancel hε0 ENNReal.ofReal_ne_top, ENNReal.inv_mul_cancel hV0 hVt]
          ring
      _ = 4 ^ finrank ℝ E * I * ((ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal ε) * (V⁻¹ *
          (ENNReal.ofReal (a ^ finrank ℝ E) * μ (ball (0 : E) (R₀ / a)))) := by rw [← hV]
      _ = _ := by simp only [κ, div_eq_mul_inv]; ring
  have hs : κ * (I * V⁻¹) ≠ 0 := mul_ne_zero
    (ENNReal.div_ne_zero.2 ⟨mul_ne_zero (by positivity) (ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.ofReal_ne_top⟩)
    (mul_ne_zero hI0 (ENNReal.inv_ne_zero.2 hVt))
  have hs' : κ * (I * V⁻¹) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.div_ne_top (by finiteness) hε0)
    (ENNReal.mul_ne_top hIt (ENNReal.inv_ne_top.2 hV0))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG, hI2, one_div]
  exact rpow_inv_le_of_le_mul (by simpa using ENNReal.toReal_mono hp_top hp) (hX _ hs hs' hIs)

end Haar

end TauCeti
