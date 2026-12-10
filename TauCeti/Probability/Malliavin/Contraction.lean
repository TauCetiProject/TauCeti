/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Prod.CauchySchwarz

/-!
# Kernels of multiple Wiener–Itô integrals and their contractions

For a σ-finite measure space `(T, μ)`, the kernels of order `q` of multiple Wiener–Itô integrals
on `H = L²(T, μ)` are the elements of `L²(μ^q)`, where `μ^q = TauCeti.kernelMeasure μ q` is the
product measure on `Fin q → T`. For kernels `f` of order `p` and `g` of order `q` and `r ≤ min p q`,
the contraction of `r` variables is

`(f ⊗ᵣ g)(s, t) = ∫ f(s, u) g(t, u) dμ^r(u)`, for `s ∈ T^{p−r}` and `t ∈ T^{q−r}`,

a kernel of order `p + q − 2r`. The point `x = (s, t)` of `T^{p+q−2r}` and the integration
variable `u` are distributed among the arguments of `f` and `g` by
`TauCeti.contractionArgLeft` and `TauCeti.contractionArgRight`. Contractions enter the product
formula for multiple integrals, the formulas for the norm of the Malliavin derivative and for
the fourth cumulant of an element of a fixed chaos, and the fourth moment theorem.

The contraction of two square-integrable kernels is square integrable, with
`‖f ⊗ᵣ g‖ ≤ ‖f‖ ‖g‖`: Cauchy–Schwarz in `u`, and Fubini's theorem after splitting `T^{p+q−2r}`
into `T^{p−r} × T^{q−r}` and `T^p` into `T^{p−r} × T^r` by concatenation of tuples
(`MeasureTheory.Measure.measurePreserving_finAppend`). In particular it is a continuous
bilinear map of norm at most `1`.

## Main definitions

* `TauCeti.kernelMeasure μ q`: the product measure `μ^q` on `Fin q → T`.
* `TauCeti.contractionArgLeft`, `TauCeti.contractionArgRight`: the arguments of `f` and `g` in
  the contraction.
* `TauCeti.contraction μ r f g`: the contraction `f ⊗ᵣ g`, the `L²` class of the integral above,
  and `0` when that integral is not square integrable (which does not happen for `r ≤ min p q`).
* `TauCeti.contractionL μ hr`: for `r ≤ min p q`, the contraction as a continuous bilinear map.

## Main results

* `TauCeti.coeFn_contraction`: for `r ≤ min p q`, `f ⊗ᵣ g` is represented by the integral above.
* `TauCeti.norm_contraction_le`: `‖f ⊗ᵣ g‖ ≤ ‖f‖ ‖g‖`, from the bound
  `TauCeti.eLpNorm_integral_contraction_le` for arbitrary measurable functions.
* `TauCeti.contraction_add_left`, `TauCeti.contraction_smul_left`,
  `TauCeti.contraction_add_right`, `TauCeti.contraction_smul_right`: bilinearity.
* `TauCeti.coeFn_contraction_eq_inner`: the full contraction `f ⊗_p g` of two kernels of order
  `p` is the constant `⟪f, g⟫`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, p. 10
  (contractions of kernels).
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, p. 41 and Appendix B.4 (contractions).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {T : Type*} [MeasurableSpace T]

variable (μ : Measure T)

/-- The product measure `μ^q` on `Fin q → T`, on which the kernels of order `q` live. -/
def kernelMeasure (q : ℕ) : Measure (Fin q → T) :=
  Measure.pi fun _ ↦ μ

theorem kernelMeasure_def (q : ℕ) : kernelMeasure μ q = Measure.pi fun _ ↦ μ := (rfl)

instance [SigmaFinite μ] (q : ℕ) : SigmaFinite (kernelMeasure μ q) := by
  rw [kernelMeasure_def]
  infer_instance

/-- The variables of `f` in the contraction `f ⊗ᵣ g`: the first `p − r` come from `x`, the last
`r` from the integration variable `u`. Used only for `r ≤ min p q`. -/
def contractionArgLeft (p q r : ℕ) (x : Fin (p + q - 2 * r) → T) (u : Fin r → T) : Fin p → T :=
  fun i ↦ if hi : (i : ℕ) < p - r ∧ (i : ℕ) < p + q - 2 * r then x ⟨i, hi.2⟩
    else u ⟨i - (p - r), by have := i.isLt; omega⟩

/-- The variables of `g` in the contraction `f ⊗ᵣ g`: the first `q − r` come from the last
`q − r` coordinates of `x`, the last `r` from `u`. Used only for `r ≤ min p q`. -/
def contractionArgRight (p q r : ℕ) (x : Fin (p + q - 2 * r) → T) (u : Fin r → T) : Fin q → T :=
  fun j ↦ if hj : (j : ℕ) < q - r ∧ p - r + (j : ℕ) < p + q - 2 * r then x ⟨p - r + j, hj.2⟩
    else u ⟨j - (q - r), by have := j.isLt; omega⟩

/-- The arguments of `f` in the contraction depend measurably on the pair `(x, u)`. -/
theorem measurable_contractionArgLeft (p q r : ℕ) :
    Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      contractionArgLeft p q r z.1 z.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold contractionArgLeft
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- The arguments of `g` in the contraction depend measurably on the pair `(x, u)`. -/
theorem measurable_contractionArgRight (p q r : ℕ) :
    Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      contractionArgRight p q r z.1 z.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold contractionArgRight
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

omit [MeasurableSpace T] in
private theorem append_comp_cast_apply {m k N : ℕ} (a : Fin m → T) (b : Fin k → T)
    (h : N = m + k) (i : Fin N) :
    (Fin.append a b ∘ Fin.cast h) i =
      if hi : (i : ℕ) < m then a ⟨i, hi⟩ else b ⟨i - m, by omega⟩ := by
  subst h
  simp only [Function.comp_apply, Fin.cast_eq_self]
  split_ifs with hi
  · exact Fin.append_left a b ⟨i, hi⟩
  · rw [← Fin.append_right a b ⟨i - m, by omega⟩]
    congr 1
    ext
    simp only [Fin.natAdd_mk]
    omega

omit [MeasurableSpace T] in
/-- For `r ≤ min p q`, at the point `x = (s, t)` of `T^{p−r} × T^{q−r}` the arguments of `f` in
the contraction are `(s, u)`. -/
theorem contractionArgLeft_append {p q r : ℕ} (hr : r ≤ min p q) (s : Fin (p - r) → T)
    (t : Fin (q - r) → T) (u : Fin r → T) :
    contractionArgLeft p q r (Fin.append s t ∘ Fin.cast (by omega)) u =
      Fin.append s u ∘ Fin.cast (by omega) := by
  funext i
  simp only [contractionArgLeft, append_comp_cast_apply]
  split_ifs <;> first | rfl | omega

omit [MeasurableSpace T] in
/-- For `r ≤ min p q`, at the point `x = (s, t)` of `T^{p−r} × T^{q−r}` the arguments of `g` in
the contraction are `(t, u)`. -/
theorem contractionArgRight_append {p q r : ℕ} (hr : r ≤ min p q) (s : Fin (p - r) → T)
    (t : Fin (q - r) → T) (u : Fin r → T) :
    contractionArgRight p q r (Fin.append s t ∘ Fin.cast (by omega)) u =
      Fin.append t u ∘ Fin.cast (by omega) := by
  funext i
  simp only [contractionArgRight, append_comp_cast_apply]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

private theorem measurePreserving_append_comp_cast [SigmaFinite μ] {m k N : ℕ}
    (h : N = m + k) :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2 ∘ Fin.cast h)
      ((kernelMeasure μ m).prod (kernelMeasure μ k)) (kernelMeasure μ N) := by
  subst h
  simpa [kernelMeasure_def] using Measure.measurePreserving_finAppend fun _ : Fin (m + k) ↦ μ

/-- The square integral over `T^{p+q−2r}` of `x ↦ ∫ F(s, u) G(t, u) dμ^r(u)` is at most
`(∫ F²) (∫ G²)`, for `ℝ≥0∞`-valued `F` and `G`. -/
private theorem lintegral_sq_lintegral_contraction_le [SigmaFinite μ] {p q r : ℕ}
    (hr : r ≤ min p q) {F : (Fin p → T) → ℝ≥0∞} {G : (Fin q → T) → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) :
    ∫⁻ x, (∫⁻ u, F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)
        ∂kernelMeasure μ r) ^ 2 ∂kernelMeasure μ (p + q - 2 * r) ≤
      (∫⁻ y, F y ^ 2 ∂kernelMeasure μ p) * ∫⁻ y, G y ^ 2 ∂kernelMeasure μ q := by
  have eN := measurePreserving_append_comp_cast μ (by omega : p + q - 2 * r = (p - r) + (q - r))
  have eP := measurePreserving_append_comp_cast μ (by omega : p = (p - r) + r)
  have eQ := measurePreserving_append_comp_cast μ (by omega : q = (q - r) + r)
  have hmeas : Measurable fun x ↦ (∫⁻ u, F (contractionArgLeft p q r x u) *
      G (contractionArgRight p q r x u) ∂kernelMeasure μ r) ^ 2 :=
    (((hF.comp (measurable_contractionArgLeft p q r)).mul
      (hG.comp (measurable_contractionArgRight p q r))).lintegral_prod_right').pow_const 2
  rw [← eN.lintegral_comp hmeas, ← eP.lintegral_comp (hF.pow_const 2),
    ← eQ.lintegral_comp (hG.pow_const 2)]
  simp only [contractionArgLeft_append hr, contractionArgRight_append hr]
  exact lintegral_sq_lintegral_mul_le (hF.comp eP.measurable).aemeasurable
    (hG.comp eQ.measurable).aemeasurable

/-- The `L²` bound behind the contraction: for measurable `F` and `G` on `T^p` and `T^q`, the
function `x ↦ ∫ F(s, u) G(t, u) dμ^r(u)` of `x = (s, t) ∈ T^{p−r} × T^{q−r}` has `L²` norm at most
`‖F‖₂ ‖G‖₂`. -/
theorem eLpNorm_integral_contraction_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ} (hF : Measurable F) (hG : Measurable G) :
    eLpNorm (fun x ↦ ∫ u, F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)
        ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r)) ≤
      eLpNorm F 2 (kernelMeasure μ p) * eLpNorm G 2 (kernelMeasure μ q) := by
  have hΦ : StronglyMeasurable fun x ↦ ∫ u, F (contractionArgLeft p q r x u) *
      G (contractionArgRight p q r x u) ∂kernelMeasure μ r :=
    ((hF.comp (measurable_contractionArgLeft p q r)).mul
      (hG.comp (measurable_contractionArgRight p q r))).stronglyMeasurable.integral_prod_right'
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq_eq_lintegral hΦ.aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral hF.aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral hG.aestronglyMeasurable]
  refine le_trans (lintegral_mono fun x ↦ ?_)
    (lintegral_sq_lintegral_contraction_le μ hr hF.eNorm hG.eNorm)
  gcongr
  simpa only [eNorm_mul] using eNorm_integral_le_lintegral_eNorm (μ := kernelMeasure μ r)
    fun u ↦ F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)

/-- The function `x ↦ ∫ F(s, u) G(t, u) dμ^r(u)` whose class is the contraction. -/
private def contractionIntegral (r : ℕ) {p q : ℕ} (F : (Fin p → T) → ℝ) (G : (Fin q → T) → ℝ)
    (x : Fin (p + q - 2 * r) → T) : ℝ :=
  ∫ u, F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u) ∂kernelMeasure μ r

/-- For square-integrable `F` and `G`, the integrand of the contraction is integrable at almost
every point. -/
private theorem ae_integrable_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF2 : eLpNorm F 2 (kernelMeasure μ p) ≠ ∞) (hG2 : eLpNorm G 2 (kernelMeasure μ q) ≠ ∞) :
    ∀ᵐ x ∂kernelMeasure μ (p + q - 2 * r), Integrable
      (fun u ↦ F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u))
      (kernelMeasure μ r) := by
  have hfin := (lintegral_sq_lintegral_contraction_le μ hr hF.eNorm hG.eNorm).trans_lt
    (ENNReal.mul_lt_top (by
      rw [← eLpNorm_two_sq_eq_lintegral hF.aestronglyMeasurable]
      exact ENNReal.pow_lt_top hF2.lt_top) (by
      rw [← eLpNorm_two_sq_eq_lintegral hG.aestronglyMeasurable]
      exact ENNReal.pow_lt_top hG2.lt_top))
  have hmeas : Measurable fun z : (Fin (p + q - 2 * r) → T) × (Fin r → T) ↦
      F (contractionArgLeft p q r z.1 z.2) * G (contractionArgRight p q r z.1 z.2) :=
    (hF.comp (measurable_contractionArgLeft p q r)).mul
      (hG.comp (measurable_contractionArgRight p q r))
  have hmeas' : Measurable fun x ↦ (∫⁻ u, ‖F (contractionArgLeft p q r x u)‖ₑ *
      ‖G (contractionArgRight p q r x u)‖ₑ ∂kernelMeasure μ r) ^ 2 :=
    (((hF.eNorm.comp (measurable_contractionArgLeft p q r)).mul
      (hG.eNorm.comp (measurable_contractionArgRight p q r))).lintegral_prod_right').pow_const 2
  filter_upwards [ae_lt_top' hmeas'.aemeasurable hfin.ne] with x hx
  refine ⟨(hmeas.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, eNorm_mul] using
    (ENNReal.pow_lt_top_iff.1 hx).resolve_right two_ne_zero

/-- The contraction integral vanishes almost everywhere when one of its factors vanishes almost
everywhere. -/
private theorem contractionIntegral_ae_eq_zero [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (h0 : eLpNorm F 2 (kernelMeasure μ p) * eLpNorm G 2 (kernelMeasure μ q) = 0) :
    contractionIntegral μ r F G =ᵐ[kernelMeasure μ (p + q - 2 * r)] 0 := by
  have h := eLpNorm_integral_contraction_le μ hr hF hG
  rwa [h0, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff two_ne_zero] at h

/-- The contraction integral is linear in its left factor, up to null sets. -/
private theorem contractionIntegral_ae_eq_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F F₁ F₂ : (Fin p → T) → ℝ} {G : (Fin q → T) → ℝ} (hF : Measurable F) (hF₁ : Measurable F₁)
    (hF₂ : Measurable F₂) (hG : Measurable G) (hF₁2 : eLpNorm F₁ 2 (kernelMeasure μ p) ≠ ∞)
    (hF₂2 : eLpNorm F₂ 2 (kernelMeasure μ p) ≠ ∞) (hG2 : eLpNorm G 2 (kernelMeasure μ q) ≠ ∞)
    (a : ℝ) (hFF : F =ᵐ[kernelMeasure μ p] a • F₁ + F₂) :
    contractionIntegral μ r F G =ᵐ[kernelMeasure μ (p + q - 2 * r)]
      a • contractionIntegral μ r F₁ G + contractionIntegral μ r F₂ G := by
  set H := F - (a • F₁ + F₂) with hH
  have hHm : Measurable H := hF.sub ((hF₁.const_smul a).add hF₂)
  have hH0 : H =ᵐ[kernelMeasure μ p] 0 := hFF.mono fun y hy ↦ by simp [hH, hy]
  have hH2 : eLpNorm H 2 (kernelMeasure μ p) ≠ ∞ := by
    rw [eLpNorm_congr_ae hH0, eLpNorm_zero]; exact ENNReal.zero_ne_top
  filter_upwards [ae_integrable_contraction μ hr hF₁ hG hF₁2 hG2,
    ae_integrable_contraction μ hr hF₂ hG hF₂2 hG2, ae_integrable_contraction μ hr hHm hG hH2 hG2,
    contractionIntegral_ae_eq_zero μ hr hHm hG
      (by rw [eLpNorm_congr_ae hH0, eLpNorm_zero, zero_mul])]
    with x h₁ h₂ hH' hx
  have hsplit : (fun u ↦ F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)) =
      fun u ↦ H (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u) +
        (a * (F₁ (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)) +
          F₂ (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)) := by
    funext u
    simp only [hH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [contractionIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
  rw [hsplit, integral_add hH' (by exact (h₁.const_mul a).add h₂), integral_add (h₁.const_mul a) h₂,
    integral_const_mul, hx, zero_add]

/-- The contraction integral is linear in its right factor, up to null sets. -/
private theorem contractionIntegral_ae_eq_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    {F : (Fin p → T) → ℝ} {G G₁ G₂ : (Fin q → T) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) (hF2 : eLpNorm F 2 (kernelMeasure μ p) ≠ ∞)
    (hG₁2 : eLpNorm G₁ 2 (kernelMeasure μ q) ≠ ∞) (hG₂2 : eLpNorm G₂ 2 (kernelMeasure μ q) ≠ ∞)
    (a : ℝ) (hGG : G =ᵐ[kernelMeasure μ q] a • G₁ + G₂) :
    contractionIntegral μ r F G =ᵐ[kernelMeasure μ (p + q - 2 * r)]
      a • contractionIntegral μ r F G₁ + contractionIntegral μ r F G₂ := by
  set H := G - (a • G₁ + G₂) with hH
  have hHm : Measurable H := hG.sub ((hG₁.const_smul a).add hG₂)
  have hH0 : H =ᵐ[kernelMeasure μ q] 0 := hGG.mono fun y hy ↦ by simp [hH, hy]
  have hH2 : eLpNorm H 2 (kernelMeasure μ q) ≠ ∞ := by
    rw [eLpNorm_congr_ae hH0, eLpNorm_zero]; exact ENNReal.zero_ne_top
  filter_upwards [ae_integrable_contraction μ hr hF hG₁ hF2 hG₁2,
    ae_integrable_contraction μ hr hF hG₂ hF2 hG₂2, ae_integrable_contraction μ hr hF hHm hF2 hH2,
    contractionIntegral_ae_eq_zero μ hr hF hHm
      (by rw [eLpNorm_congr_ae hH0, eLpNorm_zero, mul_zero])]
    with x h₁ h₂ hH' hx
  have hsplit : (fun u ↦ F (contractionArgLeft p q r x u) * G (contractionArgRight p q r x u)) =
      fun u ↦ F (contractionArgLeft p q r x u) * H (contractionArgRight p q r x u) +
        (a * (F (contractionArgLeft p q r x u) * G₁ (contractionArgRight p q r x u)) +
          F (contractionArgLeft p q r x u) * G₂ (contractionArgRight p q r x u)) := by
    funext u
    simp only [hH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [contractionIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
  rw [hsplit, integral_add hH' (by exact (h₁.const_mul a).add h₂), integral_add (h₁.const_mul a) h₂,
    integral_const_mul, hx, zero_add]

/-- The contraction `f ⊗ᵣ g` of `r` variables of kernels `f` of order `p` and `g` of order `q`,
`(f ⊗ᵣ g)(s, t) = ∫ f(s, u) g(t, u) dμ^r(u)` for `s ∈ T^{p−r}`, `t ∈ T^{q−r}`. It is used for
`r ≤ min p q`; otherwise it is `0` when the integral is not square integrable. -/
def contraction (r : ℕ) {p q : ℕ} (f : Lp ℝ 2 (kernelMeasure μ p))
    (g : Lp ℝ 2 (kernelMeasure μ q)) : Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  open Classical in
  if h : MemLp (fun x ↦ ∫ u, f (contractionArgLeft p q r x u) *
      g (contractionArgRight p q r x u) ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r))
  then h.toLp _ else 0

variable {μ}

/-- For `r ≤ min p q` the integral defining `f ⊗ᵣ g` is square integrable. -/
theorem memLp_integral_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    MemLp (fun x ↦ ∫ u, f (contractionArgLeft p q r x u) * g (contractionArgRight p q r x u)
      ∂kernelMeasure μ r) 2 (kernelMeasure μ (p + q - 2 * r)) :=
  (eLpNorm_integral_contraction_le μ hr (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable).trans_lt
      (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top)

/-- For `r ≤ min p q`, `f ⊗ᵣ g` is represented by `x ↦ ∫ f(s, u) g(t, u) dμ^r(u)`. -/
theorem coeFn_contraction [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f g =ᵐ[kernelMeasure μ (p + q - 2 * r)] fun x ↦
      ∫ u, f (contractionArgLeft p q r x u) * g (contractionArgRight p q r x u)
        ∂kernelMeasure μ r := by
  rw [contraction, dite_eq_left (memLp_integral_contraction hr f g)]
  exact MemLp.coeFn_toLp _

/-- The contraction inequality `‖f ⊗ᵣ g‖ ≤ ‖f‖ ‖g‖`. -/
theorem norm_contraction_le [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    ‖contraction μ r f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul,
    eLpNorm_congr_ae (coeFn_contraction hr f g)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g))
    (eLpNorm_integral_contraction_le μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable g).measurable)

/-- The contraction is additive in its left argument. -/
theorem contraction_add_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f₁ f₂ : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r (f₁ + f₂) g = contraction μ r f₁ g + contraction μ r f₂ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_contraction hr (f₁ + f₂) g, coeFn_contraction hr f₁ g,
    coeFn_contraction hr f₂ g, Lp.coeFn_add (contraction μ r f₁ g) (contraction μ r f₂ g),
    contractionIntegral_ae_eq_left μ hr (Lp.stronglyMeasurable (f₁ + f₂)).measurable
      (Lp.stronglyMeasurable f₁).measurable (Lp.stronglyMeasurable f₂).measurable
      (Lp.stronglyMeasurable g).measurable (Lp.eLpNorm_ne_top f₁) (Lp.eLpNorm_ne_top f₂)
      (Lp.eLpNorm_ne_top g) 1 (by simpa using Lp.coeFn_add f₁ f₂)] with x h h₁ h₂ hadd hx
  simp only [contractionIntegral, Pi.add_apply, one_smul] at hx
  rw [h, hadd, Pi.add_apply, h₁, h₂, hx]

/-- The contraction is homogeneous in its left argument. -/
theorem contraction_smul_left [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) (a : ℝ)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r (a • f) g = a • contraction μ r f g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_contraction hr (a • f) g, coeFn_contraction hr f g,
    Lp.coeFn_smul a (contraction μ r f g),
    contractionIntegral_ae_eq_left μ hr (Lp.stronglyMeasurable (a • f)).measurable
      (Lp.stronglyMeasurable f).measurable (measurable_const (a := (0 : ℝ)))
      (Lp.stronglyMeasurable g).measurable (Lp.eLpNorm_ne_top f) (by simp)
      (Lp.eLpNorm_ne_top g) a ((Lp.coeFn_smul a f).mono fun y hy ↦ by simp [hy])]
    with x h h₁ hsmul hx
  simp only [contractionIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul,
    integral_zero, add_zero] at hx
  rw [h, hsmul, Pi.smul_apply, h₁, hx, smul_eq_mul]

/-- The contraction is additive in its right argument. -/
theorem contraction_add_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g₁ g₂ : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f (g₁ + g₂) = contraction μ r f g₁ + contraction μ r f g₂ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_contraction hr f (g₁ + g₂), coeFn_contraction hr f g₁,
    coeFn_contraction hr f g₂, Lp.coeFn_add (contraction μ r f g₁) (contraction μ r f g₂),
    contractionIntegral_ae_eq_right μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable (g₁ + g₂)).measurable (Lp.stronglyMeasurable g₁).measurable
      (Lp.stronglyMeasurable g₂).measurable (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g₁)
      (Lp.eLpNorm_ne_top g₂) 1 (by simpa using Lp.coeFn_add g₁ g₂)] with x h h₁ h₂ hadd hx
  simp only [contractionIntegral, Pi.add_apply, one_smul] at hx
  rw [h, hadd, Pi.add_apply, h₁, h₂, hx]

/-- The contraction is homogeneous in its right argument. -/
theorem contraction_smul_right [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) (a : ℝ)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contraction μ r f (a • g) = a • contraction μ r f g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_contraction hr f (a • g), coeFn_contraction hr f g,
    Lp.coeFn_smul a (contraction μ r f g),
    contractionIntegral_ae_eq_right μ hr (Lp.stronglyMeasurable f).measurable
      (Lp.stronglyMeasurable (a • g)).measurable (Lp.stronglyMeasurable g).measurable
      (measurable_const (a := (0 : ℝ))) (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g) (by simp)
      a ((Lp.coeFn_smul a g).mono fun y hy ↦ by simp [hy])] with x h h₁ hsmul hx
  simp only [contractionIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
    integral_zero, add_zero] at hx
  rw [h, hsmul, Pi.smul_apply, h₁, hx, smul_eq_mul]

variable (μ) in
/-- For `r ≤ min p q`, the contraction `(f, g) ↦ f ⊗ᵣ g` as a continuous bilinear map, of norm at
most `1`. -/
def contractionL [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q) :
    Lp ℝ 2 (kernelMeasure μ p) →L[ℝ] Lp ℝ 2 (kernelMeasure μ q) →L[ℝ]
      Lp ℝ 2 (kernelMeasure μ (p + q - 2 * r)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (contraction μ r) (contraction_add_left hr) (contraction_smul_left hr)
      (contraction_add_right hr) (contraction_smul_right hr)) 1
    fun f g ↦ by simpa [one_mul] using norm_contraction_le hr f g

/-- The bundled contraction applied to `f` and `g` is `f ⊗ᵣ g`. -/
@[simp]
theorem contractionL_apply [SigmaFinite μ] {p q r : ℕ} (hr : r ≤ min p q)
    (f : Lp ℝ 2 (kernelMeasure μ p)) (g : Lp ℝ 2 (kernelMeasure μ q)) :
    contractionL μ hr f g = contraction μ r f g := (rfl)

/-- The full contraction `f ⊗_p g` of two kernels of order `p` is the constant `⟪f, g⟫` on the
one-point space `T^0`. -/
theorem coeFn_contraction_eq_inner [SigmaFinite μ] {p : ℕ} (f g : Lp ℝ 2 (kernelMeasure μ p)) :
    contraction μ p f g =ᵐ[kernelMeasure μ (p + p - 2 * p)] fun _ ↦ ⟪f, g⟫_ℝ := by
  filter_upwards [coeFn_contraction (le_of_eq (min_self p).symm) f g] with x hx
  have hL : ∀ u, contractionArgLeft p p p x u = u := fun u ↦ by
    funext i
    simp [contractionArgLeft]
  have hR : ∀ u, contractionArgRight p p p x u = u := fun u ↦ by
    funext i
    simp [contractionArgRight]
  simp only [hx, hL, hR, L2.inner_def, RCLike.inner_apply, conj_trivial]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)

end TauCeti
