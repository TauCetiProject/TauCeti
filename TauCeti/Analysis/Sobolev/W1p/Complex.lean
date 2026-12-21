/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex-valued Sobolev space `W^{1,2}(Ω)`

For a finite-dimensional real inner product space `E` with an additive Haar measure `μ` and an
open subset `Ω ⊆ E`, the complex-valued Sobolev space `W^{1,2}(Ω; ℂ)` (`TauCeti.ComplexW12 μ Ω`)
is the Hilbert-space complexification `WithLp 2 (Complexification (W1p μ Ω 2))` of the real
Sobolev space `W^{1,2}(Ω; ℝ)`.

It inherits its complex Hilbert space structure directly from `W1p μ Ω 2`, with squared norm
`‖u‖² = ‖u.re‖² + ‖u.im‖² = ‖value u‖₂² + ‖gradient u‖₂²`.

## Main declarations

* `TauCeti.ComplexW12`: the complex Sobolev space `W^{1,2}(Ω; ℂ)`.
* `TauCeti.ComplexW12.value`: the continuous `ℂ`-linear value map
  `ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω)`, injective (`ComplexW12.value_injective`) and
  with dense range (`ComplexW12.denseRange_value`).
* `TauCeti.ComplexW12.gradient`: on `EuclideanSpace ℝ ι`, the continuous `ℂ`-linear weak gradient
  map `ComplexW12 μ Ω →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω)`.
* `TauCeti.ComplexW12.norm_sq_eq_norm_value_sq_add_norm_gradient_sq`:
  `‖u‖² = ‖value u‖² + ‖gradient u‖²`.
* `TauCeti.ComplexW12.eq_zero_of_gradient_eq_zero`: on the whole space `Ω = ⊤` with
  `[Nonempty ι]`, vanishing weak gradient implies `u = 0`.
* `TauCeti.ComplexW12.contDiffSMulL`: multiplication by a bounded smooth real function with
  bounded gradient, obtained by Hilbert complexification of `W1p.contDiffSMulL`, together with
  its value and gradient formulas (`ComplexW12.value_contDiffSMulL_ae` and
  `ComplexW12.gradient_contDiffSMulL_ae`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace TauCeti

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- The complex-valued first-order `L²` Sobolev space `W^{1,2}(Ω; ℂ)`, defined as the
Hilbert-space complexification of the real Sobolev space `W1p μ Ω 2`. -/
abbrev ComplexW12 (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) : Type _ :=
  WithLp 2 (Complexification (W1p μ Ω 2))

namespace ComplexW12

/-- Real part of a complex Sobolev function. -/
abbrev re (u : ComplexW12 μ Ω) : W1p μ Ω 2 :=
  u.ofLp.re

/-- Imaginary part of a complex Sobolev function. -/
abbrev im (u : ComplexW12 μ Ω) : W1p μ Ω 2 :=
  u.ofLp.im

/-- Assemble a complex Sobolev function from its real and imaginary parts. -/
def mk (u v : W1p μ Ω 2) : ComplexW12 μ Ω :=
  WithLp.toLp 2 ⟨u, v⟩

omit [FiniteDimensional ℝ E] in
/-- The real part of `mk u v` is `u`. -/
@[simp]
theorem re_mk (u v : W1p μ Ω 2) : (mk u v).re = u := (rfl)

omit [FiniteDimensional ℝ E] in
/-- The imaginary part of `mk u v` is `v`. -/
@[simp]
theorem im_mk (u v : W1p μ Ω 2) : (mk u v).im = v := (rfl)

omit [FiniteDimensional ℝ E] in
/-- Two complex Sobolev functions are equal if their real and imaginary parts agree. -/
@[ext]
theorem ext {u v : ComplexW12 μ Ω} (hre : u.re = v.re) (him : u.im = v.im) : u = v :=
  WithLp.ofLp_injective 2 (Complexification.ext hre him)

/-- Underlying real-linear assembly `(f, g) ↦ ofReal f + i • ofReal g` in `L²(Ω; ℂ)`. -/
private def assembleLpComplex (f g : Lp ℝ 2 (μ.restrict Ω)) : Lp ℂ 2 (μ.restrict Ω) :=
  Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) f +
    Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) g

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem assembleLpComplex_apply_ae (f g : Lp ℝ 2 (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω,
      assembleLpComplex f g x = (f x : ℂ) + Complex.I * (g x : ℂ) := by
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) f)
      (Complex.I • Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) g),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 (μ.restrict Ω) g),
    Complex.ofRealCLM.coeFn_compLpL (μ := μ.restrict Ω) (p := 2) f,
    Complex.ofRealCLM.coeFn_compLpL (μ := μ.restrict Ω) (p := 2) g] with x hadd hsmul hf hg
  simp only [assembleLpComplex, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf, hg,
    Complex.ofRealCLM_apply]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem norm_sq_assembleLpComplex (f g : Lp ℝ 2 (μ.restrict Ω)) :
    ‖assembleLpComplex f g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (assembleLpComplex f g),
    ← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq g,
    ← integral_add (Lp.memLp f).norm.integrable_sq (Lp.memLp g).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [assembleLpComplex_apply_ae f g] with x hx
  rw [hx, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- The `L²(Ω; ℂ)` value component of a complex Sobolev function, as a continuous `ℂ`-linear map. -/
def value : ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun u := assembleLpComplex (W1p.value u.re) (W1p.value u.im)
      map_add' u v := by
        have hre : (u + v).re = u.re + v.re := rfl
        have him : (u + v).im = u.im + v.im := rfl
        rw [hre, him, map_add, map_add]
        simp only [assembleLpComplex, map_add, smul_add]
        abel
      map_smul' c u := by
        apply Lp.ext
        have hre : (c • u).re = c.re • u.re - c.im • u.im := rfl
        have him : (c • u).im = c.im • u.re + c.re • u.im := rfl
        rw [RingHom.id_apply, hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        filter_upwards [assembleLpComplex_apply_ae
            (c.re • W1p.value u.re - c.im • W1p.value u.im)
            (c.im • W1p.value u.re + c.re • W1p.value u.im),
          Lp.coeFn_smul c (assembleLpComplex (W1p.value u.re) (W1p.value u.im)),
          assembleLpComplex_apply_ae (W1p.value u.re) (W1p.value u.im),
          Lp.coeFn_sub (c.re • W1p.value u.re) (c.im • W1p.value u.im),
          Lp.coeFn_add (c.im • W1p.value u.re) (c.re • W1p.value u.im),
          Lp.coeFn_smul c.re (W1p.value u.re), Lp.coeFn_smul c.im (W1p.value u.im),
          Lp.coeFn_smul c.im (W1p.value u.re), Lp.coeFn_smul c.re (W1p.value u.im)]
          with x h1 h2 h3 hsub hadd hs1 hs2 hs3 hs4
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul,
          hsub, hadd, Pi.sub_apply, Pi.add_apply, hs1, hs2, hs3, hs4]
        simp only [Pi.smul_apply, smul_eq_mul]
        apply Complex.ext
        · simp
        · simp; ring }
    1 (fun u => by
      -- Unfold the LinearMap.mkContinuous norm bound for the underlying function
      change ‖assembleLpComplex (W1p.value u.re) (W1p.value u.im)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖assembleLpComplex (W1p.value u.re) (W1p.value u.im)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_assembleLpComplex, WithLp.complexification_norm_sq_eq,
          W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.re,
          W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.im]
        have h1 : 0 ≤ ‖W1p.gradient u.ofLp.re‖ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ‖W1p.gradient u.ofLp.im‖ ^ 2 := sq_nonneg _
        linarith
      nlinarith [norm_nonneg (assembleLpComplex (W1p.value u.re) (W1p.value u.im)),
        norm_nonneg u])

omit [FiniteDimensional ℝ E] in
/-- Pointwise a.e. formula for `ComplexW12.value`. -/
theorem value_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω, value u x = (W1p.value u.re x : ℂ) + Complex.I * (W1p.value u.im x : ℂ) :=
  assembleLpComplex_apply_ae (W1p.value u.re) (W1p.value u.im)

omit [FiniteDimensional ℝ E] in
/-- Squared `L²` norm of `ComplexW12.value u`. -/
theorem norm_value_sq (u : ComplexW12 μ Ω) :
    ‖value u‖ ^ 2 = ‖W1p.value u.re‖ ^ 2 + ‖W1p.value u.im‖ ^ 2 :=
  norm_sq_assembleLpComplex (W1p.value u.re) (W1p.value u.im)

/-- `ComplexW12.value` is injective: a complex Sobolev function is determined by its `L²` value. -/
theorem value_injective : Function.Injective (value (μ := μ) (Ω := Ω)) := by
  intro u v huv
  have h0 : value (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hsq : ‖W1p.value (u - v).re‖ ^ 2 + ‖W1p.value (u - v).im‖ ^ 2 = 0 := by
    rw [← norm_value_sq, h0, norm_zero, zero_pow two_ne_zero]
  have hre0 : W1p.value (u.re - v.re) = W1p.value 0 := by
    have h : ‖W1p.value (u - v).re‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖W1p.value (u - v).im‖]
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have him0 : W1p.value (u.im - v.im) = W1p.value 0 := by
    have h : ‖W1p.value (u - v).im‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖W1p.value (u - v).re‖]
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  exact ext (sub_eq_zero.mp (W1p.value_injective hre0))
    (sub_eq_zero.mp (W1p.value_injective him0))

/-- `ComplexW12.value` has dense range in `L²(Ω; ℂ)`. -/
theorem denseRange_value : DenseRange (value (μ := μ) (Ω := Ω)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  set fre : Lp ℝ 2 (μ.restrict Ω) := Complex.reCLM.compLpL 2 (μ.restrict Ω) f
  set fim : Lp ℝ 2 (μ.restrict Ω) := Complex.imCLM.compLpL 2 (μ.restrict Ω) f
  have hdense := Metric.denseRange_iff.mp (W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω))
  obtain ⟨u₁, hu₁⟩ := hdense fre (ε / 2) (half_pos hε)
  obtain ⟨u₂, hu₂⟩ := hdense fim (ε / 2) (half_pos hε)
  refine ⟨mk u₁.val u₂.val, ?_⟩
  have hf_eq : f = assembleLpComplex fre fim := by
    apply Lp.ext
    filter_upwards [assembleLpComplex_apply_ae fre fim,
      Complex.reCLM.coeFn_compLpL (μ := μ.restrict Ω) (p := 2) f,
      Complex.imCLM.coeFn_compLpL (μ := μ.restrict Ω) (p := 2) f] with x hx hrx hix
    rw [hx, hrx, hix, Complex.reCLM_apply, Complex.imCLM_apply]
    simpa [mul_comm] using (Complex.re_add_im (f x)).symm
  have hval_mk : value (mk u₁.val u₂.val) =
      assembleLpComplex (W1p.value u₁.val) (W1p.value u₂.val) := rfl
  have hsub : assembleLpComplex fre fim - value (mk u₁.val u₂.val) =
      assembleLpComplex (fre - W1p.value u₁.val) (fim - W1p.value u₂.val) := by
    rw [hval_mk]
    simp only [assembleLpComplex, map_sub, smul_sub]
    abel
  rw [dist_eq_norm, hf_eq, hsub]
  have h1 : ‖fre - W1p.value u₁.val‖ < ε / 2 := by
    simpa [dist_eq_norm] using hu₁
  have h2 : ‖fim - W1p.value u₂.val‖ < ε / 2 := by
    simpa [dist_eq_norm] using hu₂
  have hsq : ‖assembleLpComplex (fre - W1p.value u₁.val) (fim - W1p.value u₂.val)‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_assembleLpComplex]
    have h1sq : ‖fre - W1p.value u₁.val‖ ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (fre - W1p.value u₁.val)]) h1
    have h2sq : ‖fim - W1p.value u₂.val‖ ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (fim - W1p.value u₂.val)]) h2
    nlinarith
  nlinarith [norm_nonneg (assembleLpComplex (fre - W1p.value u₁.val) (fim - W1p.value u₂.val))]

/-- Multiplication of a complex Sobolev function by a bounded smooth real function with bounded
gradient, obtained by Hilbert complexification of `W1p.contDiffSMulL`. -/
def contDiffSMulL (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψb : ∀ x ∈ (Ω : Set E), |ψ x| ≤ M) (hgradψb : ∀ x ∈ (Ω : Set E), ‖_root_.gradient ψ x‖ ≤ M) :
    ComplexW12 μ Ω →L[ℂ] ComplexW12 μ Ω :=
  (W1p.contDiffSMulL (mu := μ) (Omega := Ω) (p := 2) ψ hψ hM hψb hgradψb).complexifyL2

/-- Definitional formula for `ComplexW12.contDiffSMulL`. -/
theorem contDiffSMulL_def (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψb : ∀ x ∈ (Ω : Set E), |ψ x| ≤ M) (hgradψb : ∀ x ∈ (Ω : Set E), ‖_root_.gradient ψ x‖ ≤ M) :
    contDiffSMulL (μ := μ) (Ω := Ω) ψ hψ hM hψb hgradψb =
      (W1p.contDiffSMulL (mu := μ) (Omega := Ω) (p := 2) ψ hψ hM hψb hgradψb).complexifyL2 :=
  (rfl)

/-- Pointwise a.e. value of `contDiffSMulL ψ u`. -/
theorem value_contDiffSMulL_ae (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψb : ∀ x ∈ (Ω : Set E), |ψ x| ≤ M) (hgradψb : ∀ x ∈ (Ω : Set E), ‖_root_.gradient ψ x‖ ≤ M)
    (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      value (contDiffSMulL ψ hψ hM hψb hgradψb u) x = (ψ x : ℂ) * value u x := by
  filter_upwards [value_apply_ae (contDiffSMulL ψ hψ hM hψb hgradψb u), value_apply_ae u,
    W1p.value_contDiffSMul_ae (mu := μ) (Omega := Ω) (p := 2) hψ hM hψb hgradψb u.re,
    W1p.value_contDiffSMul_ae (mu := μ) (Omega := Ω) (p := 2) hψ hM hψb hgradψb u.im]
    with x h1 h2 hre him
  rw [h1, h2]
  have hre' : (contDiffSMulL ψ hψ hM hψb hgradψb u).re =
      W1p.contDiffSMul (mu := μ) (Omega := Ω) (p := 2) ψ hψ hM hψb hgradψb u.re := by
    simp [re, contDiffSMulL, ContinuousLinearMap.ofLp_complexifyL2_apply, W1p.contDiffSMulL_apply]
  have him' : (contDiffSMulL ψ hψ hM hψb hgradψb u).im =
      W1p.contDiffSMul (mu := μ) (Omega := Ω) (p := 2) ψ hψ hM hψb hgradψb u.im := by
    simp [im, contDiffSMulL, ContinuousLinearMap.ofLp_complexifyL2_apply, W1p.contDiffSMulL_apply]
  rw [hre', him', hre, him]
  simp only [smul_eq_mul, Complex.ofReal_mul]
  ring

end ComplexW12

end General

section Euclidean

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- Real-linear isometric embedding `ℝ^ι → ℂ^ι` acting coordinatewise by `Complex.ofReal`. -/
def ofRealEuclideanCLM (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    { toFun v := WithLp.toLp 2 (fun i => (v i : ℂ))
      map_add' _ _ := by ext i; simp
      map_smul' _ _ := by ext i; simp }
    1 (fun v => by
      -- Unfold the LinearMap application to apply the Euclidean norm-squared identity.
      change ‖WithLp.toLp 2 (fun i : ι => (v i : ℂ))‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : ι => (v i : ℂ))‖ ^ 2 = ‖v‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : ι => (v i : ℂ))), norm_nonneg v])

/-- Coordinatewise evaluation of `ofRealEuclideanCLM`. -/
@[simp]
theorem ofRealEuclideanCLM_apply (v : EuclideanSpace ℝ ι) (i : ι) :
    ofRealEuclideanCLM ι v i = (v i : ℂ) := (rfl)

namespace ComplexW12

/-- Underlying assembly of a complex vector field in `L²(Ω; ℂ^ι)` from real and imaginary parts. -/
private def assembleLpGrad (f g : Lp (EuclideanSpace ℝ ι) 2 (μ.restrict Ω)) :
    Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω) :=
  (ofRealEuclideanCLM ι).compLpL 2 (μ.restrict Ω) f +
    Complex.I • (ofRealEuclideanCLM ι).compLpL 2 (μ.restrict Ω) g

omit [μ.IsAddHaarMeasure] in
private theorem assembleLpGrad_apply_ae (f g : Lp (EuclideanSpace ℝ ι) 2 (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω,
      assembleLpGrad f g x =
        ofRealEuclideanCLM ι (f x) + Complex.I • ofRealEuclideanCLM ι (g x) := by
  filter_upwards [Lp.coeFn_add ((ofRealEuclideanCLM ι).compLpL 2 (μ.restrict Ω) f)
      (Complex.I • (ofRealEuclideanCLM ι).compLpL 2 (μ.restrict Ω) g),
    Lp.coeFn_smul Complex.I ((ofRealEuclideanCLM ι).compLpL 2 (μ.restrict Ω) g),
    (ofRealEuclideanCLM ι).coeFn_compLpL (μ := μ.restrict Ω) (p := 2) f,
    (ofRealEuclideanCLM ι).coeFn_compLpL (μ := μ.restrict Ω) (p := 2) g] with x hadd hsmul hf hg
  simp only [assembleLpGrad, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hf, hg]

omit [μ.IsAddHaarMeasure] in
private theorem norm_sq_assembleLpGrad (f g : Lp (EuclideanSpace ℝ ι) 2 (μ.restrict Ω)) :
    ‖assembleLpGrad f g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (assembleLpGrad f g),
    ← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq g,
    ← integral_add (Lp.memLp f).norm.integrable_sq (Lp.memLp g).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [assembleLpGrad_apply_ae f g] with x hx
  rw [hx, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, ofRealEuclideanCLM_apply, smul_eq_mul,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  simp
  ring

/-- The `L²(Ω; ℂ^ι)` weak gradient of a complex Sobolev function on `EuclideanSpace ℝ ι`. -/
def gradient : ComplexW12 μ Ω →L[ℂ] Lp (EuclideanSpace ℂ ι) 2 (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun u := assembleLpGrad (W1p.gradient u.re) (W1p.gradient u.im)
      map_add' u v := by
        have hre : (u + v).re = u.re + v.re := rfl
        have him : (u + v).im = u.im + v.im := rfl
        rw [hre, him, map_add, map_add]
        simp only [assembleLpGrad, map_add, smul_add]
        abel
      map_smul' c u := by
        apply Lp.ext
        have hre : (c • u).re = c.re • u.re - c.im • u.im := rfl
        have him : (c • u).im = c.im • u.re + c.re • u.im := rfl
        rw [RingHom.id_apply, hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        filter_upwards [assembleLpGrad_apply_ae
            (c.re • W1p.gradient u.re - c.im • W1p.gradient u.im)
            (c.im • W1p.gradient u.re + c.re • W1p.gradient u.im),
          Lp.coeFn_smul c (assembleLpGrad (W1p.gradient u.re) (W1p.gradient u.im)),
          assembleLpGrad_apply_ae (W1p.gradient u.re) (W1p.gradient u.im),
          Lp.coeFn_sub (c.re • W1p.gradient u.re) (c.im • W1p.gradient u.im),
          Lp.coeFn_add (c.im • W1p.gradient u.re) (c.re • W1p.gradient u.im),
          Lp.coeFn_smul c.re (W1p.gradient u.re), Lp.coeFn_smul c.im (W1p.gradient u.im),
          Lp.coeFn_smul c.im (W1p.gradient u.re), Lp.coeFn_smul c.re (W1p.gradient u.im)]
          with x h1 h2 h3 hsub hadd hs1 hs2 hs3 hs4
        rw [h1, h2, Pi.smul_apply, h3,
          hsub, hadd, Pi.sub_apply, Pi.add_apply, hs1, hs2, hs3, hs4]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, ofRealEuclideanCLM_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Complex.ext
        · simp
        · simp; ring }
    1 (fun u => by
      -- Unfold the LinearMap application to bound the gradient norm by the Sobolev norm.
      change ‖assembleLpGrad (W1p.gradient u.re) (W1p.gradient u.im)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖assembleLpGrad (W1p.gradient u.re) (W1p.gradient u.im)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sq_assembleLpGrad, WithLp.complexification_norm_sq_eq,
          W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.re,
          W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.im]
        have h1 : 0 ≤ ‖W1p.value u.ofLp.re‖ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ‖W1p.value u.ofLp.im‖ ^ 2 := sq_nonneg _
        linarith
      nlinarith [norm_nonneg (assembleLpGrad (W1p.gradient u.re) (W1p.gradient u.im)),
        norm_nonneg u])

/-- Pointwise a.e. formula for `ComplexW12.gradient`. -/
theorem gradient_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      gradient u x =
        ofRealEuclideanCLM ι (W1p.gradient u.re x) +
          Complex.I • ofRealEuclideanCLM ι (W1p.gradient u.im x) :=
  assembleLpGrad_apply_ae (W1p.gradient u.re) (W1p.gradient u.im)

/-- Squared `L²` norm of `ComplexW12.gradient u`. -/
theorem norm_gradient_sq (u : ComplexW12 μ Ω) :
    ‖gradient u‖ ^ 2 = ‖W1p.gradient u.re‖ ^ 2 + ‖W1p.gradient u.im‖ ^ 2 :=
  norm_sq_assembleLpGrad (W1p.gradient u.re) (W1p.gradient u.im)

/-- The squared `W^{1,2}` norm equals `‖value u‖² + ‖gradient u‖²`. -/
theorem norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : ComplexW12 μ Ω) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖gradient u‖ ^ 2 := by
  rw [WithLp.complexification_norm_sq_eq, norm_value_sq, norm_gradient_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.re,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.ofLp.im]
  ring

/-- On the whole space `ℝ^ι` with `ι` nonempty, a complex `W^{1,2}` function with vanishing weak
gradient is zero. -/
theorem eq_zero_of_gradient_eq_zero [Nonempty ι] {u : ComplexW12 μ ⊤} (hu : gradient u = 0) :
    u = 0 := by
  have hsq : ‖W1p.gradient u.re‖ ^ 2 + ‖W1p.gradient u.im‖ ^ 2 = 0 := by
    rw [← norm_gradient_sq, hu, norm_zero, zero_pow two_ne_zero]
  have hre0 : W1p.gradient u.re = 0 := by
    have h : ‖W1p.gradient u.re‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖W1p.gradient u.im‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have him0 : W1p.gradient u.im = 0 := by
    have h : ‖W1p.gradient u.im‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖W1p.gradient u.re‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  exact ext (W1p.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top hre0)
    (W1p.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top him0)

/-- Pointwise a.e. weak gradient of `contDiffSMulL ψ u`: `ψ ∇u + u ∇ψ`. -/
theorem gradient_contDiffSMulL_ae (ψ : EuclideanSpace ℝ ι → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), |ψ x| ≤ M)
    (hgradψb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)), ‖_root_.gradient ψ x‖ ≤ M)
    (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      gradient (contDiffSMulL ψ hψ hM hψb hgradψb u) x =
        (ψ x : ℂ) • gradient u x + value u x • ofRealEuclideanCLM ι (_root_.gradient ψ x) := by
  filter_upwards [gradient_apply_ae (contDiffSMulL ψ hψ hM hψb hgradψb u),
    gradient_apply_ae u, value_apply_ae u,
    W1p.gradient_contDiffSMul_ae (mu := μ) (Omega := Ω) (p := 2) hψ hM hψb hgradψb u.re,
    W1p.gradient_contDiffSMul_ae (mu := μ) (Omega := Ω) (p := 2) hψ hM hψb hgradψb u.im]
    with x h1 h2 hval hre him
  rw [h1, h2, hval]
  have hre' : (contDiffSMulL ψ hψ hM hψb hgradψb u).re =
      W1p.contDiffSMul (mu := μ) (Omega := Ω) (p := 2) ψ hψ hM hψb hgradψb u.re := by
    simp [re, contDiffSMulL, ContinuousLinearMap.ofLp_complexifyL2_apply, W1p.contDiffSMulL_apply]
  have him' : (contDiffSMulL ψ hψ hM hψb hgradψb u).im =
      W1p.contDiffSMul (mu := μ) (Omega := Ω) (p := 2) ψ hψ hM hψb hgradψb u.im := by
    simp [im, contDiffSMulL, ContinuousLinearMap.ofLp_complexifyL2_apply, W1p.contDiffSMulL_apply]
  rw [hre', him', hre, him]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, ofRealEuclideanCLM_apply, smul_eq_mul]
  push_cast
  ring

end ComplexW12

end Euclidean

end TauCeti
