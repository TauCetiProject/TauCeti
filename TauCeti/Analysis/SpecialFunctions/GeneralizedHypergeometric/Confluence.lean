/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Confluence limits of the generalized hypergeometric function

Letting an upper or a lower parameter of `F(𝐚; 𝐛; z)` tend to infinity, with the argument
rescaled, removes that parameter (DLMF 16.8.10 and 16.8.11):

* for `p ≤ q`, `F(α, 𝐚; 𝐛; z / α) → F(𝐚; 𝐛; z)` as `|α| → ∞` locally uniformly in `z`;
* for `p ≤ q + 1`, `F(𝐚; β, 𝐛; β z) → F(𝐚; 𝐛; z)` as `|β| → ∞` in a closed sector
  `|arg β| ≤ π - δ` with `0 < δ`, for every `z` when `p ≤ q`, and for `p = q + 1` when `‖z‖ < 1`
  and moreover `‖z‖ < sin δ` if `δ < π / 2`.

Here `p = a.card` and `q = b.card`. Both limits hold for the regularized function `𝐅` as well,
the second one in the form `Γ(β) 𝐅(𝐚; β, 𝐛; β z) → 𝐅(𝐚; 𝐛; z)`, for all parameters: no lower
parameter has to avoid the poles of `Γ`. The proof is dominated convergence for the series. In the
first limit the `n`-th term is multiplied by `(α)ₙ / αⁿ = ∏_{j < n} (1 + j / α)`, of norm at most
`∏_{j < n} (1 + j / R)` when `R ≤ ‖α‖`; in the second by `βⁿ / (β)ₙ = ∏_{j < n} β / (β + j)`, of
norm at most `sin (min δ (π / 2))⁻ⁿ` on the sector
(`Complex.sin_min_mul_norm_le_norm_add_ofReal_of_abs_arg_le`).

## Main results

* `Complex.tendstoLocallyUniformly_regularizedGeneralizedHypergeometric_confluence_top` and
  `Complex.tendstoLocallyUniformly_generalizedHypergeometric_confluence_top`: locally uniform
  upper confluence, with pointwise forms
  `Complex.tendsto_regularizedGeneralizedHypergeometric_confluence_top`,
  `Complex.tendsto_generalizedHypergeometric_confluence_top`: the confluence 16.8.10.
* `Complex.tendsto_Gamma_mul_regularizedGeneralizedHypergeometric_confluence_bottom`,
  `Complex.tendsto_generalizedHypergeometric_confluence_bottom`: the confluence 16.8.11.

## References

* NIST Digital Library of Mathematical Functions, §16.8(ii), equations 16.8.10 and 16.8.11.
* D. Duverney, *An Introduction to Hypergeometric Functions*, Springer, 2024, Theorem 3.16, (3.47),
  p. 82.

The proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/GeneralizedHypergeometric/Confluence.lean`
(`generalizedHypergeometric_upper_confluence`, `generalizedHypergeometric_lower_confluence`).
-/

public section

open Filter Topology Bornology Finset

namespace Complex

/-- The terms of the series of `𝐅(α, 𝐚; 𝐛; z / α)`: the `n`-th term of `𝐅(𝐚; 𝐛; z)` times
`(α)ₙ / αⁿ = ∏_{j < n} (1 + j / α)`. -/
private theorem regularizedHGFunCoeff_cons_left_mul_div_pow (a b : Multiset ℂ) {α : ℂ}
    (hα : α ≠ 0) (z : ℂ) (n : ℕ) :
    regularizedHGFunCoeff (α ::ₘ a) b n * (z / α) ^ n =
      (∏ j ∈ range n, (1 + (j : ℂ) / α)) * (regularizedHGFunCoeff a b n * z ^ n) := by
  have h (j : ℕ) : 1 + (j : ℂ) / α = (α + j) / α := by field_simp
  simp only [h, prod_div_distrib, prod_const, card_range, regularizedHGFunCoeff_cons_left,
    TauCeti.ascPochhammer_eval_eq_prod_range, div_pow]
  ring

/-- The terms of the series of `Γ(β) 𝐅(𝐚; β, 𝐛; β z)`: the `n`-th coefficient of `𝐅(𝐚; 𝐛; ·)`
times `∏_{j < n} β z / (β + j)`. -/
private theorem Gamma_mul_regularizedHGFunCoeff_cons_right_mul_pow (a b : Multiset ℂ) {β : ℂ}
    (hβ : ∀ m : ℕ, β ≠ -m) (z : ℂ) (n : ℕ) :
    Gamma β * (regularizedHGFunCoeff a (β ::ₘ b) n * (β * z) ^ n) =
      regularizedHGFunCoeff a b n * ∏ j ∈ range n, β * z / (β + j) := by
  rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_cons_right hβ,
    TauCeti.ascPochhammer_eval_eq_prod_range, prod_div_distrib, prod_const, card_range]
  ring

/-- The majorant of the lower confluence: the series of `𝐅(𝐚; 𝐛; ·)` converges absolutely at
`‖z‖ / sin (min δ (π / 2))` under the hypotheses of the lower confluence. -/
private theorem summable_norm_regularizedHGFunCoeff_mul_div_sin {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {δ : ℝ} {z : ℂ}
    (hz : a.card = b.card + 1 → ‖z‖ < 1 ∧ (δ < Real.pi / 2 → ‖z‖ < Real.sin δ)) :
    Summable fun n => ‖regularizedHGFunCoeff a b n *
      ((‖z‖ / Real.sin (min δ (Real.pi / 2)) : ℝ) : ℂ) ^ n‖ := by
  rcases h.lt_or_eq with h' | h'
  · exact summable_norm_regularizedHGFun (Nat.lt_succ_iff.mp h') _
  refine summable_norm_regularizedHGFun_of_card_eq_add_one h' ?_
  obtain ⟨hz1, hzδ⟩ := hz h'
  rcases lt_or_ge δ (Real.pi / 2) with hδ2 | hδ2
  · have hs := (norm_nonneg z).trans_lt (hzδ hδ2)
    rw [min_eq_left hδ2.le, norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg z) hs.le),
      div_lt_one hs]
    exact hzδ hδ2
  · simpa [min_eq_right hδ2] using hz1

/-- Bound the upper confluence terms throughout the disk of radius `r` by the terms
at the positive real argument `r / R` with upper parameter `R`. -/
private theorem norm_regularizedHGFunCoeff_cons_left_mul_div_pow_le (a b : Multiset ℂ)
    {α w : ℂ} {r R : ℝ} (hR : 0 < R) (hα : R ≤ ‖α‖) (hw : ‖w‖ ≤ r) (n : ℕ) :
    ‖regularizedHGFunCoeff (α ::ₘ a) b n * (w / α) ^ n‖ ≤
      ‖regularizedHGFunCoeff ((R : ℂ) ::ₘ a) b n * ((r : ℂ) / R) ^ n‖ := by
  have hα0 := norm_pos_iff.1 (hR.trans_le hα)
  have hRc := ofReal_ne_zero.2 hR.ne'
  rw [regularizedHGFunCoeff_cons_left_mul_div_pow a b hα0,
    regularizedHGFunCoeff_cons_left_mul_div_pow a b hRc, norm_mul, norm_mul _ (_ * _)]
  apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
  · rw [norm_prod, norm_prod]
    gcongr with j
    have hjR : ‖(1 : ℂ) + j / R‖ = 1 + j / R := by
      simpa only [ofReal_add, ofReal_one, ofReal_div, ofReal_natCast] using
        (norm_real (1 + (j : ℝ) / R)).trans (Real.norm_of_nonneg (by positivity))
    rw [hjR]
    calc ‖(1 : ℂ) + j / α‖ ≤ 1 + j / ‖α‖ := by
          simpa only [norm_one, norm_div, norm_natCast] using norm_add_le (1 : ℂ) (j / α)
      _ ≤ 1 + j / R := by gcongr
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_real,
      Real.norm_of_nonneg ((norm_nonneg w).trans hw)]
    gcongr

/-- Upper confluence (DLMF 16.8.10) for the regularized function is locally uniform in
`z` as `|α| → ∞`, for all parameters with `p ≤ q`. -/
theorem tendstoLocallyUniformly_regularizedGeneralizedHypergeometric_confluence_top
    {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    TendstoLocallyUniformly
      (fun α z : ℂ => regularizedGeneralizedHypergeometric (α ::ₘ a) b (z / α))
      (regularizedGeneralizedHypergeometric a b) (cobounded ℂ) := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
  have hc : Continuous (regularizedGeneralizedHypergeometric a b) := by
    rw [funext (regularizedGeneralizedHypergeometric_of_card_ne (a := a) (b := b) (by omega))]
    exact (differentiable_regularizedHGFun_of_card_le h).continuous
  refine (((hc.tendsto z).comp tendsto_snd).prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  set r := ‖z‖ + 1
  set R := r + 1
  have hR : 0 < R := by positivity
  have hnear : ∀ᶠ x in cobounded ℂ ×ˢ 𝓝 z, R ≤ ‖x.1‖ ∧ ‖x.2‖ < r :=
    (tendsto_norm_cobounded_atTop.comp tendsto_fst |>.eventually_ge_atTop R).and
      (tendsto_snd.norm.eventually (gt_mem_nhds (by dsimp [r]; linarith)))
  have hcard (x : ℂ) : (x ::ₘ a).card ≤ b.card + 1 := by simp [h]
  rw [← (hasSum_regularizedGeneralizedHypergeometric (by omega) (by omega)).tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence
    (f := fun x : ℂ × ℂ => fun n => regularizedHGFunCoeff (x.1 ::ₘ a) b n * (x.2 / x.1) ^ n)
    (bound := fun n => ‖regularizedHGFunCoeff ((R : ℂ) ::ₘ a) b n * ((r : ℂ) / R) ^ n‖)
    ?_ ?_ ?_).congr' ?_
  · rcases (hcard (R : ℂ)).lt_or_eq with h' | h'
    · exact summable_norm_regularizedHGFun (Nat.lt_succ_iff.mp h') _
    · apply summable_norm_regularizedHGFun_of_card_eq_add_one h'
      rw [norm_div, norm_real, norm_real, Real.norm_of_nonneg hR.le,
        Real.norm_of_nonneg (show 0 ≤ r by positivity), div_lt_one hR]
      exact lt_add_one r
  · intro n
    have hprod : Tendsto (fun α : ℂ => ∏ j ∈ range n, (1 + (j : ℂ) / α)) (cobounded ℂ)
        (𝓝 1) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero, prod_const_one] using
        tendsto_finsetProd (range n) fun j _ =>
          (tendsto_inv₀_cobounded.const_mul (j : ℂ)).const_add 1
    have hlim := (hprod.comp (tendsto_fst (g := 𝓝 z))).mul
      ((tendsto_snd.pow n).const_mul (regularizedHGFunCoeff a b n))
    rw [one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hnear] with x hx
    exact (regularizedHGFunCoeff_cons_left_mul_div_pow a b
      (norm_pos_iff.1 (hR.trans_le hx.1)) x.2 n).symm
  · filter_upwards [hnear] with x hx n
    exact norm_regularizedHGFunCoeff_cons_left_mul_div_pow_le a b hR hx.1 hx.2.le n
  · filter_upwards [hnear] with x hx
    refine (hasSum_regularizedGeneralizedHypergeometric (hcard x.1) fun _ => ?_).tsum_eq
    rw [norm_div, div_lt_one (hR.trans_le hx.1)]
    exact hx.2.trans_le ((lt_add_one r).le.trans hx.1)

/-- Upper confluence (DLMF 16.8.10) is locally uniform in `z` for `p ≤ q`. -/
theorem tendstoLocallyUniformly_generalizedHypergeometric_confluence_top
    {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    TendstoLocallyUniformly (fun α z : ℂ => generalizedHypergeometric (α ::ₘ a) b (z / α))
      (generalizedHypergeometric a b) (cobounded ℂ) := by
  rw [funext (generalizedHypergeometric_def a b)]
  simp only [generalizedHypergeometric_def]
  exact (uniformContinuous_const_smul (X := ℂ) (b.map Gamma).prod).comp_tendstoLocallyUniformly
    (tendstoLocallyUniformly_regularizedGeneralizedHypergeometric_confluence_top h)

/-- **Confluence of an upper parameter** (DLMF 16.8.10), regularized form. For `p ≤ q` and every
`z`, `𝐅(α, 𝐚; 𝐛; z / α) → 𝐅(𝐚; 𝐛; z)` as `|α| → ∞`, for all parameters. -/
theorem tendsto_regularizedGeneralizedHypergeometric_confluence_top {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (z : ℂ) :
    Tendsto (fun α : ℂ => regularizedGeneralizedHypergeometric (α ::ₘ a) b (z / α))
      (cobounded ℂ) (𝓝 (regularizedGeneralizedHypergeometric a b z)) := by
  exact (tendstoLocallyUniformlyOn_univ.mpr
    (tendstoLocallyUniformly_regularizedGeneralizedHypergeometric_confluence_top h)).tendsto_at
      (Set.mem_univ z)

/-- **Confluence of an upper parameter** (DLMF 16.8.10). For `p ≤ q` and every `z`,
`F(α, 𝐚; 𝐛; z / α) → F(𝐚; 𝐛; z)` as `|α| → ∞`. When a lower parameter is a pole of `Γ`, both sides
are the junk value `0`. -/
theorem tendsto_generalizedHypergeometric_confluence_top {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (z : ℂ) :
    Tendsto (fun α : ℂ => generalizedHypergeometric (α ::ₘ a) b (z / α)) (cobounded ℂ)
      (𝓝 (generalizedHypergeometric a b z)) := by
  exact (tendstoLocallyUniformlyOn_univ.mpr
    (tendstoLocallyUniformly_generalizedHypergeometric_confluence_top h)).tendsto_at
      (Set.mem_univ z)

/-- **Confluence of a lower parameter** (DLMF 16.8.11), regularized form. For `p ≤ q + 1` and
`0 < δ`, `Γ(β) 𝐅(𝐚; β, 𝐛; β z) → 𝐅(𝐚; 𝐛; z)` as `|β| → ∞` in the sector `|arg β| ≤ π - δ`, for all
parameters; for `p = q + 1` this needs `‖z‖ < 1`, and `‖z‖ < sin δ` when `δ < π / 2`. -/
theorem tendsto_Gamma_mul_regularizedGeneralizedHypergeometric_confluence_bottom
    {a b : Multiset ℂ} (h : a.card ≤ b.card + 1) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : a.card = b.card + 1 → ‖z‖ < 1 ∧ (δ < Real.pi / 2 → ‖z‖ < Real.sin δ)) :
    Tendsto (fun β : ℂ => Gamma β * regularizedGeneralizedHypergeometric a (β ::ₘ b) (β * z))
      (cobounded ℂ ⊓ 𝓟 {β | |arg β| ≤ Real.pi - δ})
      (𝓝 (regularizedGeneralizedHypergeometric a b z)) := by
  set σ := Real.sin (min δ (Real.pi / 2))
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi (lt_min hδ (by positivity))
    (by linarith [min_le_right δ (Real.pi / 2), Real.pi_pos])
  set l := cobounded ℂ ⊓ 𝓟 {β : ℂ | |arg β| ≤ Real.pi - δ}
  -- Eventually `β ≠ 0` lies in the sector, so that `σ ‖β‖ ≤ ‖β + j‖` for every `j`.
  have hev : ∀ᶠ β : ℂ in l, β ≠ 0 ∧ ∀ j : ℕ, σ * ‖β‖ ≤ ‖β + j‖ := by
    filter_upwards [(eventually_ne_cobounded 0).filter_mono inf_le_left,
      (eventually_mem_principal _).filter_mono inf_le_right] with β hβ0 hβ
    refine ⟨hβ0, fun j => ?_⟩
    simpa using sin_min_mul_norm_le_norm_add_ofReal_of_abs_arg_le (t := j)
      (by linarith [Real.pi_pos]) hβ j.cast_nonneg
  have hpos {β : ℂ} (hβ : β ≠ 0 ∧ ∀ j : ℕ, σ * ‖β‖ ≤ ‖β + j‖) (j : ℕ) : 0 < ‖β + j‖ :=
    (mul_pos hσ (norm_pos_iff.2 hβ.1)).trans_le (hβ.2 j)
  have hpole {β : ℂ} (hβ : β ≠ 0 ∧ ∀ j : ℕ, σ * ‖β‖ ≤ ‖β + j‖) (m : ℕ) : β ≠ -m := fun h0 =>
    (hpos hβ m).ne' (by simp [h0])
  rw [← (hasSum_regularizedGeneralizedHypergeometric h fun h' => (hz h').1).tsum_eq]
  have hsum := summable_norm_regularizedHGFunCoeff_mul_div_sin h hz
  refine (tendsto_tsum_of_dominated_convergence hsum (f := fun β n =>
    regularizedHGFunCoeff a b n * ∏ j ∈ range n, β * z / (β + j)) (fun n => ?_) ?_).congr' ?_
  · -- Each factor `β z / (β + j) = z (1 + j / β)⁻¹` tends to `z`.
    have hfac (j : ℕ) : Tendsto (fun β : ℂ => z * (1 + (j : ℂ) * β⁻¹)⁻¹) l (𝓝 z) := by
      simpa using tendsto_const_nhds.mul ((((tendsto_inv₀_cobounded.mono_left
        inf_le_left).const_mul (j : ℂ)).const_add 1).inv₀ (by simp))
    have hprod := (tendsto_finsetProd (range n) fun j _ => hfac j).const_mul
      (regularizedHGFunCoeff a b n)
    rw [prod_const, card_range] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev] with β hβ
    congr 1
    refine prod_congr rfl fun j _ => ?_
    field_simp [hβ.1, (norm_pos_iff.1 (hpos hβ j))]
  · filter_upwards [hev] with β hβ n
    rw [norm_mul, norm_mul, norm_prod, norm_pow, norm_real, Real.norm_of_nonneg (by positivity),
      pow_eq_prod_const]
    gcongr with j
    rw [norm_div, norm_mul, div_le_div_iff₀ (hpos hβ j) hσ, mul_comm ‖β‖]
    nlinarith [hβ.2 j, norm_nonneg z]
  · filter_upwards [hev] with β hβ
    rw [regularizedGeneralizedHypergeometric_of_card_ne (by simp; omega),
      ← (hasSum_regularizedHGFun (by simpa using h) (β * z)).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun n =>
      (Gamma_mul_regularizedHGFunCoeff_cons_right_mul_pow a b (hpole hβ) z n).symm

/-- **Confluence of a lower parameter** (DLMF 16.8.11). For `p ≤ q + 1` and `0 < δ`,
`F(𝐚; β, 𝐛; β z) → F(𝐚; 𝐛; z)` as `|β| → ∞` in the sector `|arg β| ≤ π - δ`; for `p = q + 1` this
needs `‖z‖ < 1`, and `‖z‖ < sin δ` when `δ < π / 2`. When a lower parameter of `𝐛` is a pole of
`Γ`, both sides are the junk value `0`. -/
theorem tendsto_generalizedHypergeometric_confluence_bottom {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : a.card = b.card + 1 → ‖z‖ < 1 ∧ (δ < Real.pi / 2 → ‖z‖ < Real.sin δ)) :
    Tendsto (fun β : ℂ => generalizedHypergeometric a (β ::ₘ b) (β * z))
      (cobounded ℂ ⊓ 𝓟 {β | |arg β| ≤ Real.pi - δ}) (𝓝 (generalizedHypergeometric a b z)) := by
  rw [generalizedHypergeometric_def]
  refine ((tendsto_Gamma_mul_regularizedGeneralizedHypergeometric_confluence_bottom h hδ
    hz).const_mul (b.map Gamma).prod).congr fun β => ?_
  rw [generalizedHypergeometric_def, Multiset.map_cons, Multiset.prod_cons]
  ring

end Complex
