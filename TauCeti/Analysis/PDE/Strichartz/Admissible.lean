/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Strichartz.Endpoint
public import TauCeti.Analysis.PDE.Strichartz.Retarded
public import TauCeti.Analysis.PDE.Strichartz.TTStar
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Kernel.Pairing
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Strichartz estimates at the admissible pairs of a dispersive family

Let `U(t) : H → L²(X, μ)`, `t ∈ ℝ`, be bounded operators from a complex Hilbert space, for
instance a unitary propagator `exp(itΔ)` on `H = L²(ℝⁿ)`, satisfying the two hypotheses of the
abstract Strichartz theorem of Keel and Tao:

* the **energy estimate** `‖U(t)‖ ≤ M`;
* the **dispersive estimate** `‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` for `s ≠ t`, with a decay
  rate `σ > 0`.

A pair of exponents `(q, r)` is `σ`-admissible when `2 ≤ q ≤ ∞` and `1 / q + σ / r = σ / 2`,
excluding the endpoint `q = 2` when `σ = 1`, where the pair would be `(2, ∞)`. This file proves
that such a family satisfies the Strichartz estimates at every `σ`-admissible pair, with constants
depending only on the exponents, `A` and `M`:

* the dual estimate `‖∫ U(s)* F(s) ds‖ ≤ C ‖F‖_{L^{q'}_t L^{r'}_x}`
  (`TauCeti.exists_enorm_integral_adjoint_le_of_dispersive`);
* the homogeneous estimate `‖U(·) f‖_{L^q_t L^r_x} ≤ C ‖f‖`, in weak form
  (`TauCeti.exists_enorm_integral_inner_apply_le_of_dispersive`);
* for any two `σ`-admissible pairs `(q, r)` and `(q₁, r₁)`, the retarded estimate
  `|∫ ∫_{s < t} ⟪U(s)* F(s), U(t)* G(t)⟫ ds dt|`
  `  ≤ C ‖F‖_{L^{q₁'}_t L^{r₁'}_x} ‖G‖_{L^{q'}_t L^{r'}_x}`
  (`TauCeti.exists_enorm_integral_setIntegral_Iio_inner_adjoint_le_of_dispersive`), which for a
  unitary group is the inhomogeneous estimate for the Duhamel integral
  `∫_{s < t} U(t - s) F(s) ds` tested against `G`.

Since the constants depend on the family only through `A` and `M`, the same statements give the
Strichartz estimates of every propagator with an energy and a dispersive estimate, as soon as
these two are known.

## The argument

The three regimes of the time exponent are handled by the existing engines.

* **Interpolation.** The Riesz–Thorin theorem between the dispersive bound `L¹ → L^∞` and the
  energy bound `L² → L²` (`ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`) gives
  `‖U(s) U(t)* g‖_r ≤ A ^ (1 - θ) M ^ (2θ) |s - t| ^ (-σ (1 - θ)) ‖g‖_{r'}` with `θ = 2 / r`
  (`TauCeti.eLpNorm_apply_adjoint_le_of_dispersive`). Along a `σ`-admissible pair the decay
  exponent is `σ (1 - 2 / r) = 2 / q`.
* **`2 < q < ∞`.** This decay is the input of the `TT*` argument with the Hardy–Littlewood–Sobolev
  inequality (`TauCeti.exists_enorm_integral_adjoint_le`).
* **`q = ∞`.** Admissibility forces `r = 2`, and the energy estimate with Minkowski's inequality in
  time gives the bound (`TauCeti.enorm_integral_adjoint_le_eLpNorm_one`).
* **`q = 2`.** Admissibility forces `σ > 1` and the endpoint exponent `1 / r' = (σ + 1) / (2σ)`.
  The endpoint theorem of Keel and Tao
  (`TauCeti.exists_enorm_setIntegral_inner_adjoint_le_of_endpoint_of_four_thirds`) needs a
  non-endpoint dual estimate as an input; the `TT*` argument supplies it at the admissible pair
  `(4, r₄)`, `1 / r₄ = 1 / 2 - 1 / (4σ)`. This gives the endpoint bilinear estimate on every
  region of times (`TauCeti.exists_enorm_setIntegral_inner_adjoint_le_of_dispersive`).

For the retarded estimate, two endpoint pairs are the bilinear estimate on the region `s < t`;
otherwise the time exponents satisfy `q₁' < q`, and the Christ–Kiselev lemma
(`TauCeti.enorm_integral_setIntegral_Iio_inner_adjoint_le_of_holderConjugate`) passes the product
of the two dual estimates to that region.

## References

* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* M. Christ and A. Kiselev, *Maximal functions associated to filtrations*, J. Funct. Anal. 179
  (2001), 409–425.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti

variable {X H : Type*} {mX : MeasurableSpace X} {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : ℝ} {A M : ℝ≥0} {r r' : ℝ≥0∞} [r'.HolderConjugate r]

/-- **The dispersive estimate interpolated with the energy estimate.** Let `U(t) : H → L²(X, μ)`
be bounded operators with `‖U(t)‖ ≤ M` whose time pairings satisfy the dispersive estimate
`‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` for `s ≠ t`. For `2 ≤ r ≤ ∞` with Hölder conjugate
`r'` and `θ = 2 / r`, the Riesz–Thorin theorem gives, for `s ≠ t` and `g ∈ L² ∩ L^{r'}`,

`‖U(s) U(t)* g‖_r ≤ A ^ (1 - θ) M ^ (2θ) |s - t| ^ (-σ (1 - θ)) ‖g‖_{r'}`. -/
theorem eLpNorm_apply_adjoint_le_of_dispersive {U : ℝ → H →L[ℂ] Lp ℂ 2 μ}
    (hM : ∀ t, ‖U t‖ₑ ≤ M)
    (hD : ∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
      eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ)
    (hr : 2 ≤ r) {s t : ℝ} (hst : s ≠ t) (g : Lp ℂ 2 μ) (hg : MemLp g r' μ) :
    eLpNorm (U s (((U t)†) g)) r μ ≤
      ↑(A ^ (1 - 2 * (r⁻¹).toReal) * M ^ (4 * (r⁻¹).toReal)) *
        ‖s - t‖ₑ ^ (-(σ * (1 - 2 * (r⁻¹).toReal))) * eLpNorm g r' μ := by
  have hst' : ‖s - t‖₊ ≠ 0 := nnNorm_ne_zero_iff.2 (sub_ne_zero.2 hst)
  have hnorm (t : ℝ) : ‖U t‖ ≤ M := by exact_mod_cast eNorm_le_coe.1 (hM t)
  have h₁ : ‖(U s).comp ((U t)†)‖ ≤ ((M ^ 2 : ℝ≥0) : ℝ) := by
    calc _ ≤ ‖U s‖ * ‖(U t)†‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * M := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          gcongr
          exacts [hnorm s, hnorm t]
      _ = _ := by push_cast; ring
  have h₀ (f : Lp ℂ 2 μ) (_ : Integrable f μ) :
      eLpNorm ((U s).comp ((U t)†) f) ∞ μ ≤ ↑(A * ‖s - t‖₊ ^ (-σ)) * eLpNorm f 1 μ := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hst']
    exact hD s t hst f
  refine (((U s).comp ((U t)†)).eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm h₀ h₁ hr g
    hg).trans_eq ?_
  rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_natCast, ← NNReal.rpow_mul,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_ne_zero hst',
    ← eNorm_eq_nnNorm]
  ring_nf

/-- Along an admissible pair `1 / q + σ / r = σ / 2` with `σ > 0` and `0 < q < ∞`, the time
pairings of a family with the energy and dispersive estimates decay like `|s - t| ^ (-2 / q)` from
`L^{r'}` to `L^r`, for every `g ∈ L²`, in the form the `TT*` argument takes. The constants are
raised to `A + 1` and `M + 1`, which makes the bound infinite for `g ∉ L^{r'}`. -/
private theorem eLpNorm_apply_adjoint_le_of_admissible (hσ : 0 < σ) {q : ℝ≥0} (hq : 0 < q)
    (hqr : (q : ℝ)⁻¹ + σ * (r⁻¹).toReal = σ / 2) {U : ℝ → H →L[ℂ] Lp ℂ 2 μ}
    (hM : ∀ t, ‖U t‖ₑ ≤ M)
    (hD : ∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
      eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ)
    {s t : ℝ} (hst : s ≠ t) (g : Lp ℂ 2 μ) :
    eLpNorm (U s (((U t)†) g)) r μ ≤
      ↑((A + 1) ^ (1 - 2 * (r⁻¹).toReal) * (M + 1) ^ (4 * (r⁻¹).toReal)) *
        ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ := by
  have hq' : (0 : ℝ) < (q : ℝ)⁻¹ := by positivity
  have hr : 2 ≤ r := ENNReal.two_le_of_toReal_inv_le (ENNReal.HolderConjugate.ne_zero r r')
    (le_of_mul_le_mul_left (by linarith) hσ)
  have hexp : σ * (1 - 2 * (r⁻¹).toReal) = 2 / q := by
    rw [div_eq_mul_inv]
    linear_combination (-2) * hqr
  by_cases hg : MemLp g r' μ
  · rw [← hexp]
    refine eLpNorm_apply_adjoint_le_of_dispersive (fun t ↦ (hM t).trans ?_)
      (fun s t hst g ↦ (hD s t hst g).trans ?_) hr hst g hg
    · exact ENNReal.coe_le_coe.2 le_self_add
    · gcongr
      exact le_self_add
  · rw [top_unique (not_lt.1 (memLp_iff.not.1 hg)), ENNReal.mul_top]
    · exact le_top
    · refine mul_ne_zero (ENNReal.coe_ne_zero.2 (mul_ne_zero ?_ ?_)) ?_
      · exact (NNReal.rpow_pos (by positivity)).ne'
      · exact (NNReal.rpow_pos (by positivity)).ne'
      · exact (ENNReal.rpow_pos (by simpa using sub_ne_zero.2 hst) eNorm_ne_top).ne'

variable [NormedSpace ℝ H]

/-- The dual Strichartz estimate at a non-endpoint admissible pair, `2 < q < ∞`: the `TT*`
argument `TauCeti.exists_enorm_integral_adjoint_le` with the decay of
`eLpNorm_apply_adjoint_le_of_admissible`. -/
private theorem exists_enorm_integral_adjoint_le_of_two_lt (hσ : 0 < σ) {p q : ℝ≥0}
    (hq : 2 < q) (hpq : p.HolderConjugate q) (hqr : (q : ℝ)⁻¹ + σ * (r⁻¹).toReal = σ / 2)
    (A M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ U : ℝ → H →L[ℂ] Lp ℂ 2 μ, (∀ t, ‖U t‖ₑ ≤ M) →
      (∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ) →
      ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F →
        ‖∫ s, ((U s)†) (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le (𝕜 := ℂ) (H := H) (E := ℂ) (μ := μ)
    (r := r) (r' := r') hq hpq
  set B : ℝ≥0 := (A + 1) ^ (1 - 2 * (r⁻¹).toReal) * (M + 1) ^ (4 * (r⁻¹).toReal)
  refine ⟨C * B ^ (2⁻¹ : ℝ), fun U hM hD F hF ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  exact hC U B (fun s t hst g ↦ eLpNorm_apply_adjoint_le_of_admissible hσ
    (zero_lt_two.trans hq) hqr hM hD hst g) F hF

/-- **The endpoint bilinear estimate from the energy and dispersive estimates.** Let `σ > 1` and
let `r'` be the dual endpoint exponent, `1 / r' = (σ + 1) / (2σ)`. There is `C`, depending only on
`σ`, `A` and `M`, such that for all bounded operators `U(t) : H → L²(X, μ)`, `‖U(t)‖ ≤ M`,
depending measurably on `t`, with the dispersive estimate
`‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` for `s ≠ t`, every measurable set `R` of pairs of
times and all integrable `F, G : ℝ → L²(X, μ)`,

`|∫∫_R ⟪U(s)* F(s), U(t)* G(t)⟫ ds dt| ≤ C ‖F‖_{L²_t L^{r'}_x} ‖G‖_{L²_t L^{r'}_x}`.

This is `TauCeti.exists_enorm_setIntegral_inner_adjoint_le_of_endpoint_of_four_thirds` with its
non-endpoint input, the dual estimate at the admissible pair `(4, r₄)`,
`1 / r₄ = 1 / 2 - 1 / (4σ)`, supplied by the `TT*` argument. -/
theorem exists_enorm_setIntegral_inner_adjoint_le_of_dispersive (hσ : 1 < σ)
    (hr' : r'.toReal⁻¹ = (σ + 1) / (2 * σ)) (A M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ U : ℝ → H →L[ℂ] Lp ℂ 2 μ, (∀ t, ‖U t‖ₑ ≤ M) →
      (∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ) →
      (∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G →
        AEStronglyMeasurable fun t ↦ ((U t)†) (G t)) →
      ∀ R : Set (ℝ × ℝ), MeasurableSet R → ∀ F G : ℝ → Lp ℂ 2 μ, Integrable F → Integrable G →
        ‖∫ z in R, ⟪((U z.1)†) (F z.1), ((U z.2)†) (G z.2)⟫_ℂ ∂(volume.prod volume)‖ₑ ≤
          C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) 2 * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) 2 := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hxp : 0 ≤ 2⁻¹ + (4 * σ)⁻¹ := by positivity
  have hxm : 0 ≤ 2⁻¹ - (4 * σ)⁻¹ := by
    rw [sub_nonneg]
    exact inv_anti₀ two_pos (by linarith)
  -- The non-endpoint admissible pair `(4, r₄)`, `1 / r₄ = 1/2 - 1/(4σ)`, with dual exponent `b`.
  set r₄ : ℝ≥0∞ := (ENNReal.ofReal (2⁻¹ - (4 * σ)⁻¹))⁻¹
  set b : ℝ≥0∞ := (ENNReal.ofReal (2⁻¹ + (4 * σ)⁻¹))⁻¹
  have : b.HolderConjugate r₄ := ENNReal.holderConjugate_iff.2 (by
    rw [inv_inv, inv_inv, ← ENNReal.ofReal_add hxp hxm, add_add_sub_cancel]
    norm_num)
  have hqr : ((4 : ℝ≥0) : ℝ)⁻¹ + σ * (r₄⁻¹).toReal = σ / 2 := by
    rw [inv_inv, ENNReal.toReal_ofReal hxm]
    push_cast
    field_simp
    ring
  obtain ⟨K, hK⟩ := exists_enorm_integral_adjoint_le_of_two_lt (H := H) (μ := μ) (r := r₄)
    (r' := b) hσ0 (p := 4 / 3) (by norm_num : (2 : ℝ≥0) < 4)
    (by rw [← NNReal.holderConjugate_coe_iff, Real.holderConjugate_iff]; norm_num) hqr A M
  have hb : b.toReal⁻¹ = 2⁻¹ + (4 * σ)⁻¹ := by
    rw [ENNReal.toReal_inv, inv_inv, ENNReal.toReal_ofReal hxp]
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_inner_adjoint_le_of_endpoint_of_four_thirds
    (𝕜 := ℂ) (H := H) (μ := μ) (E := ℂ) hσ hb hr' A M K
  exact ⟨C, fun U hM hD hUm ↦ hC U hM hD (fun G hG _ ↦ hK U hM hD G hG) hUm⟩

/-- The spatial exponent of an admissible pair `1 / q + σ / r = σ / 2` with `q = 2` is the endpoint
exponent: its Hölder conjugate is `1 / r' = (σ + 1) / (2σ)`. -/
private theorem toReal_inv_eq_of_admissible_two (hσ : 0 < σ)
    (hqr : ((2 : ℝ≥0∞)⁻¹).toReal + σ * (r⁻¹).toReal = σ / 2) :
    r'.toReal⁻¹ = (σ + 1) / (2 * σ) := by
  have h := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one r' r)
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero r' r))
    (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero r r')), ENNReal.toReal_one] at h
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hqr
  rw [← ENNReal.toReal_inv]
  field_simp
  nlinarith

/-- The dual estimate at the energy pair `(∞, 2)`: the energy estimate `‖U(t)‖ ≤ M` and Minkowski's
inequality in time give `‖∫ U(s)* F(s) ds‖ ≤ M ‖F‖_{L¹_t L²_x}`. -/
private theorem enorm_integral_adjoint_le_eLpNorm_one_of_enorm_le {U : ℝ → H →L[ℂ] Lp ℂ 2 μ}
    (hM : ∀ t, ‖U t‖ₑ ≤ M) {F : ℝ → Lp ℂ 2 μ} (hF : AEStronglyMeasurable F) :
    ‖∫ s, ((U s)†) (F s)‖ₑ ≤ M * eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 := by
  have hU (t : ℝ) (g : Lp ℂ 2 μ) :
      eLpNorm (U t (((U t)†) g)) 2 μ ≤ (M : ℝ≥0∞) ^ 2 * eLpNorm g 2 μ := by
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, sq, mul_assoc]
    calc _ ≤ ‖U t‖ₑ * ‖((U t)†) g‖ₑ := (U t).le_opENorm _
      _ ≤ M * (M * ‖g‖ₑ) := by
          gcongr
          · exact hM t
          · refine (((U t)†).le_opENorm g).trans ?_
            gcongr
            rw [← ofReal_norm, ContinuousLinearMap.adjoint.norm_map, ofReal_norm]
            exact hM t
  refine (enorm_integral_adjoint_le_eLpNorm_one hU hF).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The dual Strichartz estimate at every admissible pair.** Let `σ > 0`, and let `(q, r)` be
`σ`-admissible, `2 ≤ q ≤ ∞` and `1 / q + σ / r = σ / 2`, with `σ > 1` when `q = 2`; let `p` and
`r'` be the Hölder conjugates of `q` and `r`. There is `C`, depending only on these exponents and on
`A` and `M`, such that for all bounded operators `U(t) : H → L²(X, μ)`, `‖U(t)‖ ≤ M`, depending
measurably on `t`, with the dispersive estimate `‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` for
`s ≠ t`, and every almost everywhere strongly measurable `F : ℝ → L²(X, μ)` for which
`s ↦ U(s)* F(s)` is integrable,

`‖∫ U(s)* F(s) ds‖ ≤ C ‖F‖_{L^p_t L^{r'}_x}`.

For `q = ∞` the pair is the energy pair `(∞, 2)`, for `2 < q < ∞` this is the `TT*` argument, and
for `q = 2` the endpoint estimate of Keel and Tao. -/
theorem exists_enorm_integral_adjoint_le_of_dispersive (hσ : 0 < σ) {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hq : 2 ≤ q) (hq2 : q = 2 → 1 < σ)
    (hqr : (q⁻¹).toReal + σ * (r⁻¹).toReal = σ / 2) (A M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ U : ℝ → H →L[ℂ] Lp ℂ 2 μ, (∀ t, ‖U t‖ₑ ≤ M) →
      (∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ) →
      (∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G →
        AEStronglyMeasurable fun t ↦ ((U t)†) (G t)) →
      ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F → Integrable (fun s ↦ ((U s)†) (F s)) →
        ‖∫ s, ((U s)†) (F s)‖ₑ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p := by
  rcases hq.eq_or_lt with rfl | hq
  · -- The endpoint `q = 2`: `TT*` applied to the bilinear estimate on the whole plane.
    obtain rfl : p = 2 := ENNReal.HolderConjugate.unique 2 p 2
    obtain ⟨C, hC⟩ := exists_enorm_setIntegral_inner_adjoint_le_of_dispersive (H := H) (μ := μ)
      (r' := r') (hq2 rfl) (toReal_inv_eq_of_admissible_two (r := r) hσ hqr) A M
    refine ⟨NNReal.sqrt C, fun U hM hD hUm F hF hUF ↦
      enorm_integral_adjoint_le_of_forall_integrable (fun F hF ↦ ?_) hF hUF⟩
    refine enorm_integral_le_sqrt_mul_of_enorm_integral_inner_le (𝕜 := ℂ)
      (integrable_adjoint_apply hM hUm hF) ?_
    have h := hC U hM hD hUm Set.univ MeasurableSet.univ F F hF hF
    rwa [Measure.restrict_univ] at h
  rcases eq_or_ne q ∞ with rfl | hqtop
  · -- The energy pair `(∞, 2)`: Minkowski's inequality in time.
    obtain rfl : p = 1 := ENNReal.HolderConjugate.unique ∞ p 1
    obtain rfl : r = 2 := by
      rw [ENNReal.inv_top, ENNReal.toReal_zero, zero_add] at hqr
      have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = 2⁻¹ := by norm_num
      have h : (r⁻¹).toReal = ((2 : ℝ≥0∞)⁻¹).toReal := by
        rw [h2]
        exact mul_left_cancel₀ hσ.ne' (by linarith)
      exact inv_injective ((ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2
        (ENNReal.HolderConjugate.ne_zero r r')) (by simp)).1 h)
    obtain rfl : r' = 2 := ENNReal.HolderConjugate.unique 2 r' 2
    exact ⟨M, fun U hM _ _ F hF _ ↦ enorm_integral_adjoint_le_eLpNorm_one_of_enorm_le hM hF⟩
  · -- The non-endpoint pairs `2 < q < ∞`.
    lift q to ℝ≥0 using hqtop
    have hp : p ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2 fun h ↦ by
      rw [h] at hq
      norm_num at hq
    lift p to ℝ≥0 using hp
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal] at hqr
    obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le_of_two_lt (H := H) (μ := μ) (r := r)
      (r' := r') hσ (by exact_mod_cast hq) (ENNReal.holderConjugate_coe_iff.1 ‹_›) hqr A M
    exact ⟨C, fun U hM hD _ F hF _ ↦ hC U hM hD F hF⟩

/-- **The homogeneous Strichartz estimate at every admissible pair**, in weak form. Under the
hypotheses of `TauCeti.exists_enorm_integral_adjoint_le_of_dispersive`, there is `C` such that for
every `f ∈ H` and every almost everywhere strongly measurable `G : ℝ → L²(X, μ)` for which
`t ↦ U(t)* G(t)` is integrable,

`|∫ ⟪U(t) f, G(t)⟫ dt| ≤ C ‖f‖ ‖G‖_{L^p_t L^{r'}_x}`.

This is the estimate `‖U(·) f‖_{L^q_t L^r_x} ≤ C ‖f‖` tested against `G`. -/
theorem exists_enorm_integral_inner_apply_le_of_dispersive (hσ : 0 < σ) {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hq : 2 ≤ q) (hq2 : q = 2 → 1 < σ)
    (hqr : (q⁻¹).toReal + σ * (r⁻¹).toReal = σ / 2) (A M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ U : ℝ → H →L[ℂ] Lp ℂ 2 μ, (∀ t, ‖U t‖ₑ ≤ M) →
      (∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ) →
      (∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G →
        AEStronglyMeasurable fun t ↦ ((U t)†) (G t)) →
      ∀ (f : H) (G : ℝ → Lp ℂ 2 μ), AEStronglyMeasurable G →
        Integrable (fun t ↦ ((U t)†) (G t)) →
        ‖∫ t, ⟪U t f, G t⟫_ℂ‖ₑ ≤ C * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le_of_dispersive (H := H) (μ := μ) (p := p)
    (r' := r') hσ hq hq2 hqr A M
  refine ⟨C, fun U hM hD hUm f G hG hUG ↦ ?_⟩
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [integral_inner hUG]
  calc _ ≤ ‖f‖ₑ * ‖∫ t, ((U t)†) (G t)‖ₑ := eNorm_inner_le_eNorm _ _
    _ ≤ ‖f‖ₑ * (C * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p) := by
        gcongr
        exact hC U hM hD hUm G hG hUG
    _ = _ := by ring

/-- Two admissible pairs `1 / 2 + σ / r = σ / 2` at the endpoint have the same spatial exponent. -/
private theorem eq_of_admissible_two (hσ : 0 < σ) {r₁ : ℝ≥0∞} (hr : r ≠ 0) (hr₁ : r₁ ≠ 0)
    (hqr : ((2 : ℝ≥0∞)⁻¹).toReal + σ * (r⁻¹).toReal = σ / 2)
    (hqr₁ : ((2 : ℝ≥0∞)⁻¹).toReal + σ * (r₁⁻¹).toReal = σ / 2) : r = r₁ :=
  inv_injective ((ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2 hr)
    (ENNReal.inv_ne_top.2 hr₁)).1 (mul_left_cancel₀ hσ.ne' (by linarith)))

/-- **The retarded Strichartz estimate for any two admissible pairs**, in weak form. Let `σ > 0`
and let `(q, r)` and `(q₁, r₁)` be `σ`-admissible, `2 ≤ q, q₁ ≤ ∞`, `1 / q + σ / r = σ / 2` and
`1 / q₁ + σ / r₁ = σ / 2`, with `σ > 1` when `q = 2` or `q₁ = 2`; let `p`, `p₁`, `r'` and `r₁'` be
the Hölder conjugates of `q`, `q₁`, `r` and `r₁`. There is `C`, depending only on these exponents
and on `A` and `M`, such that for all bounded operators `U(t) : H → L²(X, μ)`, `‖U(t)‖ ≤ M`,
depending measurably on `t`, with the dispersive estimate
`‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` for `s ≠ t`, and all integrable `F, G : ℝ → L²(X, μ)`,

`|∫ ∫_{s < t} ⟪U(s)* F(s), U(t)* G(t)⟫ ds dt| ≤ C ‖F‖_{L^{p₁}_t L^{r₁'}_x} ‖G‖_{L^p_t L^{r'}_x}`.

When `U(t)` is a unitary group, the pairing is the Duhamel pairing `⟪U(t - s) F(s), G(t)⟫`, and
this is the inhomogeneous Strichartz estimate
`‖∫_{s < t} U(t - s) F(s) ds‖_{L^q_t L^r_x} ≤ C ‖F‖_{L^{p₁}_t L^{r₁'}_x}` tested against `G`. When
both pairs are at the endpoint this is the estimate of Keel and Tao on the region `s < t`;
otherwise the Christ–Kiselev lemma passes the product of the two dual estimates to that region. -/
theorem exists_enorm_integral_setIntegral_Iio_inner_adjoint_le_of_dispersive (hσ : 0 < σ)
    {p q p₁ q₁ r₁ r₁' : ℝ≥0∞} [p.HolderConjugate q] [p₁.HolderConjugate q₁]
    [r₁'.HolderConjugate r₁] (hq : 2 ≤ q) (hq2 : q = 2 → 1 < σ)
    (hqr : (q⁻¹).toReal + σ * (r⁻¹).toReal = σ / 2) (hq₁ : 2 ≤ q₁) (hq₁2 : q₁ = 2 → 1 < σ)
    (hqr₁ : (q₁⁻¹).toReal + σ * (r₁⁻¹).toReal = σ / 2) (A M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ U : ℝ → H →L[ℂ] Lp ℂ 2 μ, (∀ t, ‖U t‖ₑ ≤ M) →
      (∀ s t, s ≠ t → ∀ g : Lp ℂ 2 μ,
        eLpNorm (U s (((U t)†) g)) ∞ μ ≤ A * ‖s - t‖ₑ ^ (-σ) * eLpNorm g 1 μ) →
      (∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G →
        AEStronglyMeasurable fun t ↦ ((U t)†) (G t)) →
      ∀ F G : ℝ → Lp ℂ 2 μ, Integrable F → Integrable G →
        ‖∫ t, ∫ s in Set.Iio t, ⟪((U s)†) (F s), ((U t)†) (G t)⟫_ℂ‖ₑ ≤
          C * eLpNorm (fun s ↦ eLpNorm (F s) r₁' μ) p₁ *
            eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p := by
  by_cases h22 : q = 2 ∧ q₁ = 2
  · -- Both pairs at the endpoint: the estimate of Keel and Tao on the region `s < t`.
    obtain ⟨rfl, rfl⟩ := h22
    obtain rfl : p = 2 := ENNReal.HolderConjugate.unique 2 p 2
    obtain rfl : p₁ = 2 := ENNReal.HolderConjugate.unique 2 p₁ 2
    obtain rfl : r = r₁ := eq_of_admissible_two hσ (ENNReal.HolderConjugate.ne_zero r r')
      (ENNReal.HolderConjugate.ne_zero r₁ r₁') hqr hqr₁
    obtain rfl : r' = r₁' := ENNReal.HolderConjugate.unique r r' r₁'
    obtain ⟨C, hC⟩ := exists_enorm_setIntegral_inner_adjoint_le_of_dispersive (H := H) (μ := μ)
      (r' := r') (hq2 rfl) (toReal_inv_eq_of_admissible_two (r := r) hσ hqr) A M
    refine ⟨C, fun U hM hD hUm F G hF hG ↦ ?_⟩
    have hφ : Integrable (fun z : ℝ × ℝ ↦ ⟪((U z.1)†) (F z.1), ((U z.2)†) (G z.2)⟫_ℂ)
        (volume.prod volume) :=
      (integrable_adjoint_apply hM hUm hF).inner_fst_snd (integrable_adjoint_apply hM hUm hG)
    rw [integral_setIntegral_Iio_eq_setIntegral hφ.integrableOn]
    exact hC U hM hD hUm _ (measurableSet_lt measurable_fst measurable_snd) F G hF hG
  -- Otherwise `q₁' < q`, and the Christ–Kiselev lemma applies to the two dual estimates.
  have h2 : 2 < q ∨ 2 < q₁ := by
    rw [not_and_or] at h22
    exact h22.imp hq.lt_of_ne' hq₁.lt_of_ne'
  obtain ⟨C₁, hC₁⟩ := exists_enorm_integral_adjoint_le_of_dispersive (H := H) (μ := μ)
    (p := p₁) (r' := r₁') hσ hq₁ hq₁2 hqr₁ A M
  obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le_of_dispersive (H := H) (μ := μ)
    (p := p) (r' := r') hσ hq hq2 hqr A M
  refine ⟨((1 - (2 : ℝ≥0∞) ^ (-(p₁⁻¹ + p⁻¹ - 1).toReal))⁻¹).toNNReal * C₁ * C,
    fun U hM hD hUm F G hF hG ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  exact enorm_integral_setIntegral_Iio_inner_adjoint_le_of_holderConjugate hq hq₁ h2
    (hC₁ U hM hD hUm) (hC U hM hD hUm) hF.aestronglyMeasurable hG.aestronglyMeasurable
    (integrable_adjoint_apply hM hUm hF) (integrable_adjoint_apply hM hUm hG)

end TauCeti
