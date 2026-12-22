/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Embedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.ChainRule

/-!
# The integrability improvement of Brezis and Kato on a closed manifold

Let `M` be a closed manifold of dimension `n > 2` with a smooth Riemannian metric, Riemannian volume
`dV` and Sobolev space `H¹(M)` (`TauCeti.Manifold.SobolevH1`), and let `V ∈ L^{n/2}(M)`. This file
proves that every weak solution `w ∈ H¹(M)` of the Schrödinger equation `Δ⁺w = V w`, that is

`D(w, v) = ∫ V w v dV` for every `v ∈ H¹(M)`,

lies in `L^q(M)` for every `q < ∞`
(`TauCeti.Manifold.SobolevH1.memLp_toLp_of_dirichletForm_eq`). The exponent `n/2` is critical: the
Sobolev embedding `H¹(M) ⊆ L^{2n/(n-2)}(M)` makes the potential term finite, but gives no further
integrability of `w`. The point is that the potential is not small in `L^{n/2}` but has small
`L^{n/2}` norm above a level: `V = (|V| - L)⁺ + min(|V|, L)` up to sign.

For a weak solution `w` of the Yamabe equation `aₙ Δ⁺w + Scal w = λ |w|^{pₙ-2} w`, with
`pₙ = 2n/(n-2)`, the potential `V = (λ |w|^{pₙ-2} - Scal) / aₙ` lies in `L^{n/2}` exactly because
`w ∈ L^{pₙ}`. So this is the integrability improvement that starts the regularity bootstrap of
the Yamabe equation: once `w ∈ L^q` for some `q > pₙ`, the right side lies in `Lʳ` for some
`r > n/2`, and linear elliptic theory applies.

## The argument

For `s ≥ 0` and a level `K > 0`, let `F` and `G` be the truncated powers with `F' = min(|t|, K)^s`
and `G' = F'²`, so that `F(t)` is `t |t|^s / (s + 1)` for `|t| ≤ K`, `t G(t) ≤ 4^{s+1} F(t)²`, and
`F` and `G` are Lipschitz. Testing the equation against `G ∘ w`, the chain rule inequality on
`H¹(M)` (`TauCeti.Manifold.SobolevH1.exists_toLp_ae_eq_comp_and_dirichletForm_le`) gives

`D(F ∘ w, F ∘ w) ≤ D(w, G ∘ w) = ∫ V w (G ∘ w) ≤ 4^{s+1} ∫ |V| (F ∘ w)²`.

Split `|V| ≤ (|V| - L)⁺ + L` with `‖(|V| - L)⁺‖_{n/2} ≤ δ`. By Hölder and the Sobolev inequality
`‖F ∘ w‖²_{2n/(n-2)} ≤ A (D(F ∘ w, F ∘ w) + ‖F ∘ w‖²₂)`, choosing `4^{s+1} δ A ≤ 1/2` absorbs the
critical term, and `‖F ∘ w‖²_{2n/(n-2)} ≤ C ∫ |w|^{2(s+1)}` with `C` independent of `K`. Letting
`K → ∞` (Fatou's lemma) gives `w ∈ L^{(s+1) 2n/(n-2)}` whenever `w ∈ L^{2(s+1)}`. Starting from
`w ∈ L²` and iterating, the exponents `2 (n/(n-2))^k` tend to infinity.

## Main results

* `TauCeti.Manifold.SobolevH1.memLp_toLp_of_dirichletForm_eq`: a weak solution `w ∈ H¹(M)` of
  `Δ⁺w = V w` with `V ∈ L^{n/2}(M)` lies in `L^q(M)` for every `q < ∞`.

## References

* H. Brezis and T. Kato, *Remarks on the Schrödinger operator with singular complex potentials*,
  J. Math. Pures Appl. 58 (1979), 137–151.
* N. S. Trudinger, *Remarks concerning the conformal deformation of Riemannian structures on
  compact manifolds*, Ann. Scuola Norm. Sup. Pisa 22 (1968), 265–274.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §4,
  Theorem 4.1.
-/

public section

open Bornology Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

/-! ### Truncated powers on the line -/

section Truncation

variable {s K : ℝ}

/-- The truncated power `min(|τ|, K) ^ s`. -/
private def truncPow (s K τ : ℝ) : ℝ := min |τ| K ^ s

/-- `F(t) = ∫₀ᵗ min(|τ|, K) ^ s dτ`, which is `t |t| ^ s / (s + 1)` for `|t| ≤ K` and grows
linearly beyond. -/
private def truncF (s K t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, truncPow s K τ

/-- `G(t) = ∫₀ᵗ min(|τ|, K) ^ (2 s) dτ`, so that `G' = F'²`. -/
private def truncG (s K t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, truncPow s K τ ^ 2

private theorem continuous_truncPow (hs : 0 ≤ s) : Continuous (truncPow s K) :=
  (continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr hs

private theorem truncPow_nonneg (hK : 0 ≤ K) (τ : ℝ) : 0 ≤ truncPow s K τ :=
  Real.rpow_nonneg (le_min (abs_nonneg _) hK) _

private theorem truncPow_le (hs : 0 ≤ s) (hK : 0 ≤ K) (τ : ℝ) : truncPow s K τ ≤ K ^ s :=
  Real.rpow_le_rpow (le_min (abs_nonneg _) hK) (min_le_right _ _) hs

private theorem truncPow_le_truncPow (hs : 0 ≤ s) (hK : 0 ≤ K) {τ t : ℝ} (h : |τ| ≤ |t|) :
    truncPow s K τ ≤ truncPow s K t :=
  Real.rpow_le_rpow (le_min (abs_nonneg _) hK) (min_le_min_right _ h) hs

private theorem truncPow_le_abs_rpow (hs : 0 ≤ s) (hK : 0 ≤ K) (τ : ℝ) :
    truncPow s K τ ≤ |τ| ^ s :=
  Real.rpow_le_rpow (le_min (abs_nonneg _) hK) (min_le_left _ _) hs

private theorem truncPow_neg (τ : ℝ) : truncPow s K (-τ) = truncPow s K τ := by
  simp [truncPow]

/-- Halving the argument loses at most the factor `2 ^ s`. -/
private theorem truncPow_le_two_rpow_mul_truncPow_half (hs : 0 ≤ s) (hK : 0 ≤ K) (t : ℝ) :
    truncPow s K t ≤ 2 ^ s * truncPow s K (t / 2) := by
  have hm : min |t| K ≤ 2 * min |t / 2| K := by
    rw [abs_div, abs_two, mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
    exact le_min (by linarith [min_le_left |t| K]) ((min_le_right _ _).trans (by linarith))
  rw [truncPow, truncPow, ← Real.mul_rpow (zero_le_two : (0 : ℝ) ≤ 2) (le_min (abs_nonneg _) hK)]
  exact Real.rpow_le_rpow (le_min (abs_nonneg _) hK) hm hs

private theorem deriv_truncF (hs : 0 ≤ s) : deriv (truncF s K) = truncPow s K :=
  funext fun t ↦ Continuous.deriv_integral _ (continuous_truncPow hs) 0 t

private theorem deriv_truncG (hs : 0 ≤ s) : deriv (truncG s K) = fun τ ↦ truncPow s K τ ^ 2 :=
  funext fun t ↦ Continuous.deriv_integral _ ((continuous_truncPow hs).pow 2) 0 t

private theorem contDiff_truncF (hs : 0 ≤ s) : ContDiff ℝ 1 (truncF s K) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦
    ((continuous_truncPow hs).integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt,
    deriv_truncF hs ▸ continuous_truncPow hs⟩

private theorem contDiff_truncG (hs : 0 ≤ s) : ContDiff ℝ 1 (truncG s K) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦
    (((continuous_truncPow hs).pow 2).integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt,
    deriv_truncG hs ▸ (continuous_truncPow hs).pow 2⟩

/-- An interval integral `∫₀ᵗ φ` of an even function is odd in `t`. -/
private theorem intervalIntegral_neg_of_even {φ : ℝ → ℝ} (hφ : ∀ τ, φ (-τ) = φ τ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..-t, φ τ = -∫ τ in (0 : ℝ)..t, φ τ := by
  rw [← intervalIntegral.integral_symm, ← neg_zero, ← intervalIntegral.integral_comp_neg]
  simp_rw [hφ, neg_zero]

private theorem truncF_neg (t : ℝ) : truncF s K (-t) = -truncF s K t :=
  intervalIntegral_neg_of_even truncPow_neg t

private theorem truncG_neg (t : ℝ) : truncG s K (-t) = -truncG s K t :=
  intervalIntegral_neg_of_even (fun τ ↦ by rw [truncPow_neg]) t

/-- On `[0, t]`, `F(t) ≤ t min(t, K) ^ s` and `G(t) ≤ t min(t, K) ^ (2 s)`. -/
private theorem truncF_le_and_truncG_le (hs : 0 ≤ s) (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    truncF s K t ≤ t * truncPow s K t ∧ truncG s K t ≤ t * truncPow s K t ^ 2 := by
  have hmono (τ : ℝ) (hτ : τ ∈ Icc 0 t) : truncPow s K τ ≤ truncPow s K t :=
    truncPow_le_truncPow hs hK (by rw [abs_of_nonneg hτ.1, abs_of_nonneg ht]; exact hτ.2)
  constructor
  · simpa [truncF] using intervalIntegral.integral_mono_on (μ := volume) ht
      ((continuous_truncPow hs).intervalIntegrable _ _) intervalIntegrable_const hmono
  · simpa [truncG] using intervalIntegral.integral_mono_on (μ := volume) ht
      (((continuous_truncPow hs).pow 2).intervalIntegrable _ _) intervalIntegrable_const
      fun τ hτ ↦ pow_le_pow_left₀ (truncPow_nonneg hK τ) (hmono τ hτ) 2

/-- On `[0, t]`, `F(t) ≥ (t / 2) min(t / 2, K) ^ s`, from the integral over `[t / 2, t]`. -/
private theorem half_mul_truncPow_half_le_truncF (hs : 0 ≤ s) (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    t / 2 * truncPow s K (t / 2) ≤ truncF s K t := by
  have hint (a b : ℝ) :=
    (continuous_truncPow (K := K) hs).intervalIntegrable (μ := volume) a b
  rw [truncF, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (t / 2)) (hint (t / 2) t)]
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..t / 2, truncPow s K τ :=
    intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ truncPow_nonneg hK τ
  have h2 : (t - t / 2) * truncPow s K (t / 2) ≤ ∫ τ in t / 2..t, truncPow s K τ := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      intervalIntegrable_const
      (hint (t / 2) t) fun τ hτ ↦ truncPow_le_truncPow hs hK (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hτ.1])]; exact hτ.1)
  linarith

/-- `|F(t)| ≤ |t| ^ (s + 1)`. -/
private theorem abs_truncF_le (hs : 0 ≤ s) (hK : 0 ≤ K) (t : ℝ) :
    |truncF s K t| ≤ |t| ^ (s + 1) := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [truncF_neg] using this (-t) (by linarith)
  have h0 := half_mul_truncPow_half_le_truncF hs hK ht
  have h1 := (truncF_le_and_truncG_le hs hK ht).1
  have h2 : truncPow s K t ≤ t ^ s := by
    simpa [abs_of_nonneg ht] using truncPow_le_abs_rpow hs hK t
  rw [abs_of_nonneg ((mul_nonneg (by linarith) (truncPow_nonneg hK _)).trans h0),
    abs_of_nonneg ht, Real.rpow_add_one' ht (by linarith), mul_comm (t ^ s)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 ht)

/-- `0 ≤ t G(t) ≤ (2 ^ (s + 1)) ² F(t)²`. -/
private theorem mul_truncG_le (hs : 0 ≤ s) (hK : 0 ≤ K) (t : ℝ) :
    0 ≤ t * truncG s K t ∧ t * truncG s K t ≤ (2 ^ (s + 1)) ^ 2 * truncF s K t ^ 2 := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [truncF_neg, truncG_neg] using this (-t) (by linarith)
  obtain ⟨-, hG⟩ := truncF_le_and_truncG_le hs hK ht
  have hG0 : 0 ≤ truncG s K t := intervalIntegral.integral_nonneg ht fun τ _ ↦ sq_nonneg _
  refine ⟨mul_nonneg ht hG0, ?_⟩
  -- `t G(t) ≤ (t min(t, K) ^ s)²` and `t min(t, K) ^ s ≤ 2 ^ (s + 1) F(t)`.
  have ha : t * truncPow s K t ≤ 2 ^ (s + 1) * truncF s K t := by
    have h := half_mul_truncPow_half_le_truncF hs hK ht
    have h2 := truncPow_le_two_rpow_mul_truncPow_half hs hK t
    rw [Real.rpow_add_one two_ne_zero]
    nlinarith [truncPow_nonneg (s := s) hK (t / 2), Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s]
  have hpos : 0 ≤ t * truncPow s K t := mul_nonneg ht (truncPow_nonneg hK t)
  calc t * truncG s K t ≤ t * (t * truncPow s K t ^ 2) := mul_le_mul_of_nonneg_left hG ht
    _ = (t * truncPow s K t) ^ 2 := by ring
    _ ≤ (2 ^ (s + 1) * truncF s K t) ^ 2 := pow_le_pow_left₀ hpos ha 2
    _ = _ := by ring

/-- For `|t| ≤ K`, `|t| ^ (s + 1) ≤ 2 ^ (s + 1) |F(t)|`. -/
private theorem abs_rpow_le_mul_abs_truncF (hs : 0 ≤ s) (hK : 0 ≤ K) {t : ℝ} (htK : |t| ≤ K) :
    |t| ^ (s + 1) ≤ 2 ^ (s + 1) * |truncF s K t| := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [truncF_neg] using this (t := -t) (by simpa using htK) (by linarith)
  have h := half_mul_truncPow_half_le_truncF hs hK ht
  have hK2 : |t / 2| ≤ K := by rw [abs_div, abs_two]; linarith [abs_nonneg t]
  rw [truncPow, min_eq_left hK2, abs_of_nonneg (by linarith : 0 ≤ t / 2)] at h
  have heq : t / 2 * (t / 2) ^ s = t ^ (s + 1) / 2 ^ (s + 1) := by
    rw [mul_comm, ← Real.rpow_add_one' (by positivity) (by linarith),
      Real.div_rpow ht (zero_le_two : (0 : ℝ) ≤ 2)]
  rw [abs_of_nonneg ht, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ t / 2 * (t / 2) ^ s).trans h)]
  rw [heq, div_le_iff₀ (by positivity), mul_comm] at h
  exact h


/-- **Passing to the limit in the truncation level.** If `‖F_k ∘ w‖_p ^ p ≤ B` for the truncated
powers `F_k` at every level `k`, then `w ∈ L^{(s + 1) p}`, by Fatou's lemma, since
`|t| ^ (s + 1) ≤ 2 ^ (s + 1) |F_k(t)|` once `k ≥ |t|`. -/
private theorem memLp_of_forall_lintegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw : AEStronglyMeasurable w μ) {s p B : ℝ} (hs : 0 ≤ s) (hp : 0 < p)
    (hB : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (|truncF s k (w x)| ^ p) ∂μ ≤ ENNReal.ofReal B) :
    MemLp w (ENNReal.ofReal ((s + 1) * p)) μ := by
  have hq : 0 < (s + 1) * p := mul_pos (by linarith) hp
  set C : ℝ := 2 ^ ((s + 1) * p)
  have hpt (x : X) : ENNReal.ofReal (|w x| ^ ((s + 1) * p)) ≤
      liminf (fun k : ℕ ↦ ENNReal.ofReal (C * |truncF s k (w x)| ^ p)) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop ⌈|w x|⌉₊] with k hk
    refine ENNReal.ofReal_le_ofReal ?_
    have h := abs_rpow_le_mul_abs_truncF hs k.cast_nonneg (Nat.le_of_ceil_le hk)
    have hC : C = (2 ^ (s + 1)) ^ p := Real.rpow_mul zero_le_two _ _
    rw [Real.rpow_mul (abs_nonneg _), hC, ← Real.mul_rpow (by positivity) (abs_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) h hp.le
  have hmeas (k : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (C * |truncF s k (w x)| ^ p)) μ :=
    ((Continuous.comp_aestronglyMeasurable (continuous_const.mul ((continuous_abs.comp
      (contDiff_truncF (K := k) hs).continuous).rpow_const fun _ ↦ Or.inr hp.le))
        hw).aemeasurable).ennreal_ofReal
  have hlin :
      ∫⁻ x, ENNReal.ofReal (|w x| ^ ((s + 1) * p)) ∂μ ≤ ENNReal.ofReal C * ENNReal.ofReal B :=
    (lintegral_mono hpt).trans <| (lintegral_liminf_le' hmeas).trans <|
      liminf_le_of_frequently_le' <| .of_forall fun k ↦ by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (hB k)
  have hint : Integrable (fun x ↦ ‖w x‖ ^ (ENNReal.ofReal ((s + 1) * p)).toReal) μ := by
    rw [ENNReal.toReal_ofReal hq.le]
    refine ⟨(hw.norm.aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)]
    simp_rw [Real.norm_eq_abs]
    exact hlin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact (integrable_norm_rpow_iff hw (ENNReal.ofReal_ne_zero_iff.2 hq) ENNReal.ofReal_ne_top).1 hint

end Truncation

/-! ### Small tails of an `Lʳ` function -/

/-- For `V ∈ Lʳ` with `0 < r < ∞`, the part `(|V| - L)⁺` of `|V|` above a level `L` has small
`Lʳ` norm once `L` is large. -/
private theorem exists_integral_max_abs_sub_rpow_rpow_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V : X → ℝ} {r : ℝ} (hr : 0 < r) (hV : MemLp V (ENNReal.ofReal r) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ MemLp (fun x ↦ max (|V x| - L) 0) (ENNReal.ofReal r) μ ∧
      (∫ x, max (|V x| - L) 0 ^ r ∂μ) ^ (1 / r) ≤ δ := by
  have hmeas (L : ℝ) : AEStronglyMeasurable (fun x ↦ max (|V x| - L) 0) μ :=
    ((continuous_abs.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hV.aestronglyMeasurable
  have hle (L : ℝ) (hL : 0 ≤ L) (x : X) : max (|V x| - L) 0 ≤ |V x| :=
    max_le (by linarith) (abs_nonneg _)
  have hbound := hV.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hbound
  -- Dominated convergence along the levels `L = k`.
  have hlim : Tendsto (fun k : ℕ ↦ ∫ x, max (|V x| - k) 0 ^ r ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun (k : ℕ) x ↦ max (|V x| - k) 0 ^ r)
      (f := fun _ ↦ 0) (fun x ↦ ‖V x‖ ^ r)
      (fun k ↦ ((hmeas k).aemeasurable.pow_const r).aestronglyMeasurable) hbound
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _), Real.norm_eq_abs]
        exact Real.rpow_le_rpow (le_max_right _ _) (hle k k.cast_nonneg x) hr.le)
      (.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop ⌈|V x|⌉₊] with k hk
        rw [max_eq_right (by linarith [Nat.le_of_ceil_le hk]), Real.zero_rpow hr.ne'])
    rwa [integral_zero] at this
  obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds (Real.rpow_pos_of_pos hδ r))).exists
  refine ⟨k, k.cast_nonneg, MemLp.of_le hV (hmeas k) (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact hle k k.cast_nonneg x), ?_⟩
  calc _ ≤ (δ ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (le_max_right _ _) _) hk
          (by positivity)
    _ = δ := by rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hr.ne', Real.rpow_one]

/-! ### The Brezis–Kato step -/

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "ν" => riemannianVolume I M

/-- The Hölder exponents `n / 2` and `n / (n - 2)` are conjugate for `n > 2`. -/
private theorem holderConjugate_div_two {n : ℝ} (hn : 2 < n) :
    (n / 2).HolderConjugate (n / (n - 2)) :=
  (Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 (by field_simp)

omit [T2Space M] in
/-- The square of `h ∈ H¹(M)` lies in `L^{n/(n-2)}`, since `h ∈ L^{2n/(n-2)}`. -/
private theorem memLp_toLp_sq (hn : 2 < Module.finrank ℝ E) (h : SobolevH1 I M) :
    MemLp (fun x ↦ toLp h x ^ 2)
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) ν := by
  have hsq := (memLp_toLp hn le_rfl h).norm_rpow_div (q := 2) (Or.inr two_ne_zero)
    ENNReal.ofNat_ne_top
  rw [show 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) =
      2 * ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) by ring,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] at hsq
  exact hsq.congr_norm (by fun_prop) (.of_forall fun x ↦ by simp)

omit [T2Space M] in
/-- Undoing the exponent `2 / p` of a bound on `‖h‖²_{Lᵖ}`, `p = 2n/(n-2)`, as a lower integral. -/
private theorem lintegral_ofReal_abs_toLp_rpow_le (hn : 2 < Module.finrank ℝ E)
    {h : SobolevH1 I M} {B : ℝ}
    (hB : (∫ x, |toLp h x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) ∂ν) ^
      (2 / (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) ≤ B) :
    ∫⁻ x, ENNReal.ofReal
        (|toLp h x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) ∂ν ≤
      ENNReal.ofReal
        (B ^ ((2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) / 2)) := by
  set p : ℝ := 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)
  have hn' : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hp : 2 < p := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hmem := (memLp_toLp hn le_rfl h).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.2 (by linarith)) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at hmem
  have hI0 : 0 ≤ ∫ x, |toLp h x| ^ p ∂ν := integral_nonneg fun _ ↦ by positivity
  have hI : ∫ x, |toLp h x| ^ p ∂ν = ((∫ x, |toLp h x| ^ p ∂ν) ^ (2 / p)) ^ (p / 2) := by
    rw [← Real.rpow_mul hI0, div_mul_div_comm, mul_comm, div_self (by positivity), Real.rpow_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (by simpa using hmem)
    (.of_forall fun _ ↦ by positivity), hI]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hB (by positivity))

omit [T2Space M] in
/-- The potential term in the weak equation tested against `G ∘ w`. If the values of `h` and `g`
are `F ∘ w` and `G ∘ w` for the truncated powers `F` and `G` at level `K`, then
`∫ V w (G ∘ w) ≤ c (δ S + L ‖F ∘ w‖²₂)`, with `c = 4 ^ (s + 1)`, `δ` the `L^{n/2}` norm of
`(|V| - L)⁺` and `S = ‖F ∘ w‖²_{L^{2n/(n-2)}}`. -/
private theorem integral_mul_toLp_le (hn : 2 < Module.finrank ℝ E) {V : M → ℝ}
    {s K L δ : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hVL : MemLp (fun x ↦ max (|V x| - L) 0) (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 2)) ν)
    (hδ : (∫ x, max (|V x| - L) 0 ^ ((Module.finrank ℝ E : ℝ) / 2 : ℝ) ∂ν) ^
      (1 / ((Module.finrank ℝ E : ℝ) / 2 : ℝ)) ≤ δ)
    {w h g : SobolevH1 I M} (hh : toLp h =ᵐ[ν] (fun x ↦ truncF s K (toLp w x)))
    (hg : toLp g =ᵐ[ν] (fun x ↦ truncG s K (toLp w x))) :
    ∫ x, V x * toLp w x * toLp g x ∂ν ≤ (2 ^ (s + 1)) ^ 2 * (δ *
      (∫ x, |toLp h x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) ∂ν) ^
        (2 / (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) +
      L * ∫ x, toLp h x ^ 2 ∂ν) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn' : (2 : ℝ) < n := by simp only [n]; exact_mod_cast hn
  set c : ℝ := (2 ^ (s + 1)) ^ 2
  -- The square of `F ∘ w` lies in `L^{n/(n-2)}`, since `F ∘ w ∈ L^{2n/(n-2)}`.
  have hcrit : (2 * n / (n - 2)) = 2 * (n / (n - 2)) := by ring
  have hsq' := memLp_toLp_sq hn h
  have hconj := holderConjugate_div_two hn'
  have : (ENNReal.ofReal (n / 2)).HolderConjugate (ENNReal.ofReal (n / (n - 2))) :=
    ENNReal.holderConjugate_iff.2 hconj.inv_add_inv_ennreal
  -- Hölder: `∫ (|V| - L)⁺ (F ∘ w)² ≤ δ S`.
  have hHolder : ∫ x, max (|V x| - L) 0 * toLp h x ^ 2 ∂ν ≤ δ *
      (∫ x, |toLp h x| ^ (2 * n / (n - 2)) ∂ν) ^ (2 / (2 * n / (n - 2))) := by
    have := integral_mul_norm_le_Lp_mul_Lq hconj hVL hsq'
    simp only [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (sq_nonneg _)] at this
    refine this.trans (mul_le_mul hδ (le_of_eq ?_) (by positivity) ((Real.rpow_nonneg
      (integral_nonneg fun x ↦ Real.rpow_nonneg (le_max_right _ _) _) _).trans hδ))
    rw [hcrit, show 2 / (2 * (n / (n - 2))) = 1 / (n / (n - 2)) by field_simp]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  -- Pointwise, `|V w (G ∘ w)| ≤ c ((|V| - L)⁺ + L) (F ∘ w)²`.
  have hpt : ∀ᵐ x ∂ν, |V x * toLp w x * toLp g x| ≤
      c * (max (|V x| - L) 0 * toLp h x ^ 2 + L * toLp h x ^ 2) := by
    filter_upwards [hh, hg] with x hhx hgx
    obtain ⟨h0, h1⟩ := mul_truncG_le hs hK (toLp w x)
    rw [mul_assoc, abs_mul, hgx, abs_of_nonneg h0, hhx, ← add_mul]
    calc |V x| * (toLp w x * truncG s K (toLp w x)) ≤
          (max (|V x| - L) 0 + L) * (c * truncF s K (toLp w x) ^ 2) :=
          mul_le_mul (by linarith [le_max_left (|V x| - L) 0]) h1 h0
            (by linarith [le_max_right (|V x| - L) 0, le_max_left (|V x| - L) 0, abs_nonneg (V x)])
      _ = _ := by ring
  have hi1 : Integrable (fun x ↦ max (|V x| - L) 0 * toLp h x ^ 2) ν := hVL.integrable_mul hsq'
  have hi2 : Integrable (fun x ↦ L * toLp h x ^ 2) ν :=
    (Lp.memLp (toLp h)).integrable_sq.const_mul L
  have hint : Integrable
      (fun x ↦ c * (max (|V x| - L) 0 * toLp h x ^ 2 + L * toLp h x ^ 2)) ν :=
    (hi1.add hi2).const_mul c
  calc ∫ x, V x * toLp w x * toLp g x ∂ν ≤ ∫ x, |V x * toLp w x * toLp g x| ∂ν :=
        (le_abs_self _).trans (abs_integral_le_integral_abs)
    _ ≤ ∫ x, c * (max (|V x| - L) 0 * toLp h x ^ 2 + L * toLp h x ^ 2) ∂ν :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hint hpt
    _ = c * (∫ x, max (|V x| - L) 0 * toLp h x ^ 2 ∂ν + L * ∫ x, toLp h x ^ 2 ∂ν) := by
        rw [integral_const_mul, integral_add hi1 hi2, integral_const_mul]
    _ ≤ _ := by gcongr

/-- The Brezis–Kato bound at truncation level `K`: if `D(w, v) = ∫ V w v` for all `v`, then
`‖F ∘ w‖²_{L^p}`, with `p = 2n/(n-2)`, is bounded by `2 A (c L + 1) ‖w‖^{2(s+1)}_{2(s+1)}`
independently of `K`. Here `A` is the Sobolev constant and `L` a level above which the
`L^{n/2}` norm `δ` of `V` satisfies `c δ A ≤ 1/2`, with `c = 4 ^ (s + 1)`. -/
private theorem lintegral_abs_truncF_rpow_le (hn : 2 < Module.finrank ℝ E) {V : M → ℝ}
    {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, dirichletForm w v = ∫ x, V x * toLp w x * toLp v x ∂ν)
    {s A L δ : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hSob : ∀ h : SobolevH1 I M,
      (∫ x, |toLp h x| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) ∂ν) ^
        (2 / (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) ≤ A * ‖h‖ ^ 2)
    (hVL : MemLp (fun x ↦ max (|V x| - L) 0) (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 2)) ν)
    (hδ : (∫ x, max (|V x| - L) 0 ^ ((Module.finrank ℝ E : ℝ) / 2 : ℝ) ∂ν) ^
      (1 / ((Module.finrank ℝ E : ℝ) / 2 : ℝ)) ≤ δ)
    (hδA : (2 ^ (s + 1)) ^ 2 * δ * A ≤ 1 / 2)
    (hws : MemLp (toLp w) (ENNReal.ofReal (2 * (s + 1))) ν) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ x, ENNReal.ofReal
        (|truncF s K (toLp w x)| ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)))
        ∂ν ≤
      ENNReal.ofReal ((2 * A * ((2 ^ (s + 1)) ^ 2 * L + 1) *
        ∫ x, |toLp w x| ^ (2 * (s + 1)) ∂ν) ^
          ((2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) / 2)) := by
  set p : ℝ := 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)
  set c : ℝ := (2 ^ (s + 1)) ^ 2
  obtain ⟨h, g, hh, hg, hD⟩ := exists_toLp_ae_eq_comp_and_dirichletForm_le (contDiff_truncF hs)
    (contDiff_truncG hs) (L := (K ^ s) ^ 2)
    (fun t ↦ by
      rw [deriv_truncG hs]
      exact pow_le_pow_left₀ (truncPow_nonneg hK t) (truncPow_le hs hK t) 2)
    (fun t ↦ by rw [deriv_truncF hs, deriv_truncG hs]) w
  set S := (∫ x, |toLp h x| ^ p ∂ν) ^ (2 / p)
  set J := ∫ x, toLp h x ^ 2 ∂ν
  set J₀ := ∫ x, |toLp w x| ^ (2 * (s + 1)) ∂ν
  -- The energy of `F ∘ w` is controlled by the potential term, and `S` by the energy.
  have h1 : dirichletForm h h ≤ c * (δ * S + L * J) :=
    hD.trans ((hw g).le.trans (integral_mul_toLp_le hn hs hK hVL hδ hh hg))
  have h2 : S ≤ A * (dirichletForm h h + J) := by
    have hJn : J = ‖toLp h‖ ^ 2 := integral_toLp_sq_eq_norm_sq h
    rw [hJn, ← norm_sq_eq_dirichletForm_add]
    exact hSob h
  have hJ₀ : Integrable (fun x ↦ |toLp w x| ^ (2 * (s + 1))) ν := by
    have := hws.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 (by linarith))
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    simpa only [Real.norm_eq_abs] using this
  have hJ : J ≤ J₀ := integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hJ₀
    (hh.mono fun x hx ↦ by
      dsimp only
      rw [hx, ← sq_abs, mul_comm, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncF_le hs hK _) 2)
  have hS0 : 0 ≤ S := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  -- Absorb the critical part: `S ≤ A c δ S + A (c L + 1) J` with `A c δ ≤ 1/2`.
  have hS : S ≤ 2 * A * (c * L + 1) * J₀ := by
    have h3 : A * dirichletForm h h ≤ A * (c * (δ * S + L * J)) := mul_le_mul_of_nonneg_left h1 hA
    have h4 : c * δ * A * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right hδA hS0
    have h5 : A * (c * L + 1) * J ≤ A * (c * L + 1) * J₀ :=
      mul_le_mul_of_nonneg_left hJ (mul_nonneg hA (by positivity))
    nlinarith
  -- Undo the exponent `2 / p` and compare with the lower integral.
  calc ∫⁻ x, ENNReal.ofReal (|truncF s K (toLp w x)| ^ p) ∂ν
      = ∫⁻ x, ENNReal.ofReal (|toLp h x| ^ p) ∂ν :=
        lintegral_congr_ae (hh.mono fun x hx ↦ by dsimp only; rw [hx])
    _ ≤ _ := lintegral_ofReal_abs_toLp_rpow_le hn hS

/-- **One step of the Brezis–Kato iteration.** If `D(w, v) = ∫ V w v dV` for all `v ∈ H¹(M)` with
`V ∈ L^{n/2}`, then `w ∈ L^{2(s+1)}` implies `w ∈ L^{(s+1) 2n/(n-2)}`. -/
private theorem memLp_toLp_mul_of_memLp (hn : 2 < Module.finrank ℝ E) {V : M → ℝ}
    (hV : MemLp V (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 2)) ν) {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, dirichletForm w v = ∫ x, V x * toLp w x * toLp v x ∂ν)
    {s : ℝ} (hs : 0 ≤ s) (hws : MemLp (toLp w) (ENNReal.ofReal (2 * (s + 1))) ν) :
    MemLp (toLp w)
      (ENNReal.ofReal ((s + 1) * (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))))
      ν := by
  have hn' : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  obtain ⟨A, hA, hSob⟩ := exists_integral_abs_toLp_rpow_rpow_le_mul_norm_sq (I := I) (M := M) hn
  set c : ℝ := (2 ^ (s + 1)) ^ 2
  have hc : 0 < c := by positivity
  obtain ⟨L, hL, hVL, hδ⟩ := exists_integral_max_abs_sub_rpow_rpow_le (by linarith) hV
    (div_pos one_pos (mul_pos (mul_pos two_pos hc) hA) : 0 < 1 / (2 * c * A))
  refine memLp_of_forall_lintegral_le (Lp.aestronglyMeasurable _) hs
    (by rw [lt_div_iff₀ (by linarith)]; linarith) fun k ↦
      lintegral_abs_truncF_rpow_le hn hw hs hA.le hL hSob hVL hδ (le_of_eq ?_) hws k.cast_nonneg
  simp only [c]
  field_simp

/-- **The integrability improvement of Brezis and Kato.** Let `M` be a closed manifold of dimension
`n > 2` with a smooth Riemannian metric, and let `V ∈ L^{n/2}(M)`. If `w ∈ H¹(M)` weakly solves
`Δ⁺w = V w`, that is `D(w, v) = ∫ V w v dV` for every `v ∈ H¹(M)`, then `w ∈ L^q(M)` for every
`q < ∞`.

The Sobolev embedding alone gives `w ∈ L^{2n/(n-2)}`, and `V ∈ L^{n/2}` is exactly the critical
integrability for which the potential term `∫ V w v` is defined on `H¹(M)`, so no bound in
`L^∞` follows without using the equation. -/
theorem memLp_toLp_of_dirichletForm_eq (hn : 2 < Module.finrank ℝ E) {V : M → ℝ}
    (hV : MemLp V (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 2)) ν) {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, dirichletForm w v = ∫ x, V x * toLp w x * toLp v x ∂ν)
    {q : ℝ≥0∞} (hq : q ≠ (⊤ : ℝ≥0∞)) : MemLp (toLp w) q ν := by
  have hn' : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  set p : ℝ := 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)
  have hp : 2 < p := by rw [lt_div_iff₀ (by linarith)]; linarith
  -- Iterating the step `2 (s + 1) ↦ (s + 1) p` gives every exponent `2 (p / 2) ^ k`.
  have hk (k : ℕ) : MemLp (toLp w) (ENNReal.ofReal (2 * (p / 2) ^ k)) ν := by
    induction k with
    | zero => simpa using Lp.memLp (toLp w)
    | succ k ih =>
      have h1 : 1 ≤ (p / 2) ^ k := one_le_pow₀ (by linarith)
      have := memLp_toLp_mul_of_memLp hn hV hw (s := (p / 2) ^ k - 1) (by linarith)
        (by rwa [sub_add_cancel])
      rwa [sub_add_cancel, show (p / 2) ^ k * p = 2 * (p / 2) ^ (k + 1) by ring] at this
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < p / 2)
  obtain ⟨k, hk'⟩ := (hpow.eventually_ge_atTop q.toReal).exists
  refine (hk k).mono_exponent ?_
  rw [← ENNReal.ofReal_toReal hq]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [ENNReal.toReal_nonneg (a := q)])

end TauCeti.Manifold.SobolevH1
