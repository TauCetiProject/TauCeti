/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Function.Holder

/-!
# Integration by parts in `W^{1,p}`

The weak gradient of `u ∈ W^{1,p}(Ω)` is defined by testing against smooth functions with compact
support in `Ω`. For `1 ≤ p < ∞` the same identity holds against every Lipschitz function `g` with
compact support in `Ω`:

`∫_Ω (∂_v g) u = -∫_Ω g ⟪∇u, v⟫`,

where `∂_v g = lineDeriv ℝ g · v` is the directional derivative of `g`, which exists almost
everywhere by Rademacher's theorem and satisfies `|∂_v g| ≤ L ‖v‖`, where `L` is the
Lipschitz constant of `g`.

Test functions built from a Lipschitz coefficient field, such as `φ ⟪a ∇ψ, e⟫` for a smooth `φ`
and a smooth cutoff `ψ`, are only Lipschitz. This identity is what lets such test functions be
used in a weak formulation, for instance when a weak solution of an equation with Lipschitz
principal coefficients is multiplied by a cutoff.

## The argument

Both sides are continuous linear functionals of `u ∈ W^{1,p}(Ω)`: `g` and `∂_v g` are bounded with
compact support, so they lie in the dual exponent space and the two sides are Hölder pairings
(`ContinuousLinearMap.lpPairing`). By the Meyers–Serrin theorem
(`TauCeti.Wkp.dense_contDiffOn_representatives`) it therefore suffices to treat `u` smooth on `Ω`.
For such `u` the identity is integration by parts against a Lipschitz function with compact
support in `Ω`, `TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn`: a smooth cutoff equal to one
near the support of `g` turns `u` into a smooth function with compact support on the whole space,
which is Lipschitz, and the identity becomes Mathlib's integration by parts for Lipschitz
functions, `LipschitzWith.integral_lineDeriv_mul_eq`.

## Main declarations

* `TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg`: integration by parts against a Lipschitz
  function with compact support in `Ω`.
* `TauCeti.W1p.directionalProductIntegrand`: the directional product-rule integrand
  `⟪v, ∇w⟫ u + w ⟪v, ∇u⟫` of `u ∈ W^{1,p}(Ω)` and `w ∈ W^{1,q}(Ω)`, which for Hölder conjugate
  exponents is integrable with integral the sum of two `Lᵖ`-`L^q` pairings.
* `TauCeti.W1p.setIntegral_directionalProductIntegrand_eq_zero`: this integral vanishes for
  `w ∈ W^{1,q}_0(Ω)`.
* `TauCeti.W1p.setIntegral_sum_gradient_mul_value_eq_neg`: integration by parts for the divergence,
  `∫_Ω (div v) u = -∫_Ω ∇u · v` for `u ∈ W^{1,p}(Ω)` and `v` with components in `W^{1,q}_0(Ω)`, for
  Hölder conjugate exponents.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2.3 and
  §6.2 (Lipschitz functions are weakly differentiable, with their almost everywhere gradient).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Topology NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {g : E → ℝ} {L : ℝ≥0}

/-- **Integration by parts against Lipschitz functions.** For `1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω)`, a
Lipschitz function `g` with compact support in `Ω`, and a direction `v`,

`∫_Ω (∂_v g) u = -∫_Ω g ⟪∇u, v⟫`.

For a smooth `g` this is the definition of the weak gradient; here `g` need only be Lipschitz, and
`∂_v g` is its directional derivative, which exists almost everywhere. -/
theorem W1p.setIntegral_lineDeriv_mul_value_eq_neg (hp : p ≠ ⊤) (u : W1p mu Omega p)
    (hg : LipschitzWith L g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Omega) (v : E) :
    ∫ x in Omega, lineDeriv ℝ g x v * W1p.value u x ∂mu =
      -∫ x in Omega, g x * ⟪W1p.gradient u x, v⟫_ℝ ∂mu := by
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  -- `∂_v g` and `g` are bounded with compact support, so they lie in the dual exponent space.
  have hdg : MemLp (fun x => lineDeriv ℝ g x v) q (mu.restrict Omega) :=
    (hg.memLp_lineDeriv_of_hasCompactSupport hgc v).restrict _
  have hg' : MemLp g q (mu.restrict Omega) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).restrict _
  -- The two sides, as a continuous linear functional on `W^{1,p}(Ω)`.
  let B : ℝ →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ v)
  let Φ : W1p mu Omega p →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) q p (hdg.toLp _)).comp
        W1p.value +
      (B.lpPairing (mu.restrict Omega) q p (hg'.toLp _)).comp W1p.gradient
  have hΦ : ∀ w : W1p mu Omega p, Φ w = (∫ x in Omega, lineDeriv ℝ g x v * W1p.value w x ∂mu) +
      ∫ x in Omega, g x * ⟪W1p.gradient w x, v⟫_ℝ ∂mu := fun w => by
    simp only [Φ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hdg.coeFn_toLp] with x hx
      rw [ContinuousLinearMap.mul_apply', hx]
    · refine integral_congr_ae ?_
      filter_upwards [hg'.coeFn_toLp] with x hx
      simp [B, hx, real_inner_comm]
  -- The functional vanishes on the elements represented by functions smooth on `Ω`.
  have hsmooth : ∀ w : W1p mu Omega p, (∃ f : E → ℝ, ContDiffOn ℝ ∞ f Omega ∧
      (W1p.value w : E → ℝ) =ᵐ[mu.restrict Omega] f) → Φ w = 0 := by
    rintro w ⟨f, hf, hw⟩
    have hf1 : ContDiffOn ℝ 1 f Omega := hf.of_le (by simp)
    have hfy : ∀ y ∈ (Omega : Set E), DifferentiableAt ℝ f y := fun y hy =>
      (hf1.differentiableOn one_ne_zero y hy).differentiableAt (Omega.isOpen.mem_nhds hy)
    have hgrad : ∀ᵐ y ∂mu.restrict Omega, innerSL ℝ (W1p.gradient w y) = fderiv ℝ f y :=
      ((W1p.hasWeakFDerivOn w).congr_ae hw).ae_eq_fderiv
        ((hf1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).locallyIntegrableOn
          Omega.isOpen.measurableSet) hfy
    -- Both integrands vanish off `tsupport g ⊆ Ω`, so the set integrals are whole-space ones.
    have hout : ∀ (G : E → ℝ), (∀ x ∉ tsupport g, G x = 0) →
        ∫ x in Omega, G x ∂mu = ∫ x, G x ∂mu := fun G hG =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hG x fun h => hx (hgs h)
    have e1 : ∫ x in Omega, lineDeriv ℝ g x v * W1p.value w x ∂mu =
        ∫ x, lineDeriv ℝ g x v * f x ∂mu := by
      rw [← hout _ fun x hx => by simp [lineDeriv_of_notMem_tsupport hx]]
      exact integral_congr_ae (hw.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in Omega, g x * ⟪W1p.gradient w x, v⟫_ℝ ∂mu =
        ∫ x, g x * fderiv ℝ f x v ∂mu := by
      rw [← hout _ fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]]
      refine integral_congr_ae (hgrad.mono fun x hx => ?_)
      simp only [← innerSL_apply_apply, hx]
    rw [hΦ, e1, e2, integral_lineDeriv_mul_eq_neg_of_contDiffOn Omega.isOpen hf1 hg hgc hgs v,
      neg_add_cancel]
  -- By Meyers–Serrin these elements are dense, and the kernel of `Φ` is closed.
  have hker :=
    closure_minimal (fun (w : Wkp mu Omega p 1) hw => by
      obtain ⟨f, hf, hwf⟩ := hw
      rw [Wkp.value_one] at hwf
      exact hsmooth w ⟨f, hf, hwf⟩)
      (ContinuousLinearMap.isClosed_ker Φ) (Wkp.dense_contDiffOn_representatives hp 1 u)
  have h := hΦ u
  have h0 : Φ u = 0 := hker
  linarith

omit [FiniteDimensional ℝ E] in
/-- The product of the directional derivative of a Lipschitz function `g` with compact support and
an element of `W^{1,p}(Ω)` is integrable on `Ω`. -/
theorem W1p.integrable_lineDeriv_mul_value (u : W1p mu Omega p)
    (hg : LipschitzWith L g) (hgc : HasCompactSupport g) (v : E) :
    Integrable (fun x => lineDeriv ℝ g x v * W1p.value u x) (mu.restrict Omega) := by
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  exact ((hg.memLp_lineDeriv_of_hasCompactSupport (q := q) hgc v).restrict _).integrable_mul
    (Lp.memLp (W1p.value u))

omit [FiniteDimensional ℝ E] in
/-- The product of a continuous function `g` with compact support and the inner product of the
weak gradient of an element of `W^{1,p}(Ω)` with a vector is integrable on `Ω`. -/
theorem W1p.integrable_mul_inner_gradient (u : W1p mu Omega p)
    (hg : Continuous g) (hgc : HasCompactSupport g) (v : E) :
    Integrable (fun x => g x * ⟪W1p.gradient u x, v⟫_ℝ) (mu.restrict Omega) := by
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  exact ((hg.memLp_of_hasCompactSupport (p := q) hgc).restrict _).integrable_mul
    ((Lp.memLp (W1p.gradient u)).inner_const v)

omit [FiniteDimensional ℝ E] in
/-- The product of a directional derivative of a `C¹` function `χ` with compact support and an
element of `W^{1,p}(Ω)` is integrable on `Ω`. -/
theorem W1p.integrable_fderiv_apply_mul_value (u : W1p mu Omega p) {χ : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (v : E) :
    Integrable (fun x ↦ fderiv ℝ χ x v * W1p.value u x) (mu.restrict Omega) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ one_ne_zero
  exact (W1p.integrable_lineDeriv_mul_value u hC hχc v).congr (.of_forall fun x ↦ by
    simp only [(hχ.differentiable one_ne_zero x).lineDeriv_eq_fderiv])

omit [FiniteDimensional ℝ E] in
/-- The bulk side of the Gauss–Green formula is continuous in `w ∈ W^{1,p}(Ω)`. It pairs
the value and gradient of `w` with fixed factors built from a `C¹` function `χ` with compact
support, of the conjugate exponent. -/
theorem W1p.continuous_setIntegral_fderiv_mul_value_add_mul_inner_gradient
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (v : E) :
    Continuous fun w : W1p mu Omega p ↦
      ∫ x in (Omega : Set E),
        (fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫_ℝ) ∂mu := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hD : MemLp (fun x ↦ fderiv ℝ χ x v) p.conjExponent (mu.restrict Omega) :=
    (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hχc.fderiv_apply (𝕜 := ℝ) v)).restrict _
  have hG : MemLp (fun x ↦ χ x • v) p.conjExponent (mu.restrict Omega) :=
    ((hχ.continuous.smul continuous_const).memLp_of_hasCompactSupport hχc.smul_right).restrict _
  let D := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p.conjExponent p (hD.toLp _)
  let G := (innerSL ℝ).lpPairing _ p.conjExponent p (hG.toLp _)
  have hL (w : W1p mu Omega p) :
      ∫ x in (Omega : Set E),
          (fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫_ℝ) ∂mu =
        D (W1p.value w) + G (W1p.gradient w) := by
    refine (integral_add (W1p.integrable_fderiv_apply_mul_value w hχ hχc v)
      ((W1p.integrable_mul_inner_gradient w hχ.continuous hχc v).congr
        (.of_forall fun x ↦ by dsimp only; rw [real_inner_comm]))).trans ?_
    simp only [D, G, ContinuousLinearMap.lpPairing_eq_integral]
    congr 1 <;> apply integral_congr_ae
    · filter_upwards [hD.coeFn_toLp] with x h1
      simp only [ContinuousLinearMap.mul_apply', h1]
    · filter_upwards [hG.coeFn_toLp] with x h2
      rw [h2, innerSL_apply_apply, real_inner_smul_left]
  simp_rw [hL]
  exact ((D.comp (W1p.value (p := p))) +
    (G.comp (W1p.gradient (p := p)))).continuous.congr fun w ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply]

namespace W1p

section DirectionalProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
  {q : ENNReal} [Fact (1 ≤ q)]

/-- The directional product-rule integrand `⟪v, ∇w⟫ u + w ⟪v, ∇u⟫` for two Sobolev functions,
the bulk term of the Gauss–Green formula. -/
def directionalProductIntegrand (v : F) (u : W1p mu Omega p) (w : W1p mu Omega q) (x : F) : ℝ :=
  ⟪v, W1p.gradient w x⟫_ℝ * W1p.value u x + W1p.value w x * ⟪v, W1p.gradient u x⟫_ℝ

theorem directionalProductIntegrand_apply (v : F) (u : W1p mu Omega p) (w : W1p mu Omega q)
    (x : F) :
    directionalProductIntegrand v u w x =
      ⟪v, W1p.gradient w x⟫_ℝ * W1p.value u x + W1p.value w x * ⟪v, W1p.gradient u x⟫_ℝ :=
  (rfl)

/-- The directional product-rule integrand is integrable by Hölder's inequality. -/
theorem integrable_directionalProductIntegrand (v : F) [p.HolderConjugate q]
    (u : W1p mu Omega p) (w : W1p mu Omega q) :
    Integrable (directionalProductIntegrand v u w) (mu.restrict Omega) := by
  have h1 := (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.directionalGradientL v w))
  have h2 := (Lp.memLp (W1p.directionalGradientL v u)).integrable_mul (Lp.memLp (W1p.value w))
  apply (h1.add h2).congr
  filter_upwards [W1p.coeFn_directionalGradientL v u, W1p.coeFn_directionalGradientL v w]
    with x hu hw
  simp only [directionalProductIntegrand, Pi.add_apply, Pi.mul_apply, hu, hw]
  ring

/-- The integral of the directional product-rule integrand is the sum of the two `Lᵖ`-`L^q`
pairings of values against directional derivatives. -/
theorem lpPairing_add_lpPairing_eq_integral_directionalProductIntegrand (v : F)
    [p.HolderConjugate q] (u : W1p mu Omega p) (w : W1p mu Omega q) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) p q (W1p.value u)
        (W1p.directionalGradientL v w) +
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) p q
        (W1p.directionalGradientL v u) (W1p.value w) =
      ∫ x in Omega, directionalProductIntegrand v u w x ∂mu := by
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral, ContinuousLinearMap.lpPairing_mul_eq_integral,
    ← integral_add]
  · apply integral_congr_ae
    filter_upwards [W1p.coeFn_directionalGradientL v u, W1p.coeFn_directionalGradientL v w]
      with x hu hw
    simp only [directionalProductIntegrand, hu, hw]
    ring
  · exact (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.directionalGradientL v w))
  · exact (Lp.memLp (W1p.directionalGradientL v u)).integrable_mul (Lp.memLp (W1p.value w))

end DirectionalProduct

end W1p

/-- **Integration by parts in a direction.** For Hölder conjugate exponents, `u ∈ W^{1,p}(Ω)` and
`w ∈ W^{1,q}_0(Ω)`, `∫_Ω (⟪v, ∇w⟫ u + w ⟪v, ∇u⟫) = 0`. The open set `Ω` may be unbounded and its
frontier arbitrary. -/
theorem W1p.setIntegral_directionalProductIntegrand_eq_zero {q : ENNReal} [Fact (1 ≤ q)]
    [p.HolderConjugate q] (v : E) (u : W1p mu Omega p) (w : W1p0 mu Omega q) :
    ∫ x in Omega, W1p.directionalProductIntegrand v u (w : W1p mu Omega q) x ∂mu = 0 := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hu := W1p.integrable_inner_gradient_mul_value u (w : W1p mu Omega q) v
  have hw := W1p.integrable_inner_gradient_mul_value (w : W1p mu Omega q) u v
  have h := W1p.setIntegral_inner_gradient_mul_value_eq_neg u w.property v
  simp only [mul_comm (W1p.value u _)] at h
  rw [← neg_add_cancel (∫ x in Omega, ⟪W1p.gradient (w : W1p mu Omega q) x, v⟫_ℝ *
    W1p.value u x ∂mu), ← h, ← integral_add hu hw]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [W1p.directionalProductIntegrand_apply, real_inner_comm v]
  ring

section Divergence

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {q : ENNReal} [Fact (1 ≤ q)]
  [p.HolderConjugate q]

/-- For Hölder conjugate exponents, the product `∇u · v` of the weak gradient of
`u ∈ W^{1,p}(Ω)` and a vector field `v` with components in `W^{1,q}(Ω)` is integrable on `Ω`. -/
theorem W1p.integrable_sum_gradient_mul_value (u : W1p mu Omega p) (v : ι → W1p mu Omega q) :
    Integrable (fun x ↦ ∑ i, W1p.gradient u x i * W1p.value (v i) x) (mu.restrict Omega) := by
  classical
  refine integrable_finsetSum _ fun i _ ↦ ?_
  simpa [EuclideanSpace.inner_single_right, Pi.mul_def] using
    ((Lp.memLp (W1p.gradient u)).inner_const
      (EuclideanSpace.single i (1 : ℝ))).integrable_mul (Lp.memLp (W1p.value (v i)))

/-- **Integration by parts for the divergence.** For Hölder conjugate exponents, `u ∈ W^{1,p}(Ω)`
and a vector field `v` with components in `W^{1,q}_0(Ω)`, `∫_Ω (div v) u = -∫_Ω ∇u · v`. The open
set `Ω` may be unbounded and its frontier arbitrary. -/
theorem W1p.setIntegral_sum_gradient_mul_value_eq_neg (u : W1p mu Omega p)
    (v : ι → W1p0 mu Omega q) :
    ∫ x in Omega, (∑ i, W1p.gradient (v i : W1p mu Omega q) x i) * W1p.value u x ∂mu =
      -∫ x in Omega, ∑ i, W1p.gradient u x i * W1p.value (v i : W1p mu Omega q) x ∂mu := by
  classical
  let e (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hD (i : ι) : Integrable (W1p.directionalProductIntegrand (e i) u (v i : W1p mu Omega q))
      (mu.restrict Omega) := W1p.integrable_directionalProductIntegrand (e i) u _
  have hv := W1p.integrable_sum_gradient_mul_value u fun i ↦ (v i : W1p mu Omega q)
  have h : ∫ x in Omega, ∑ i, W1p.directionalProductIntegrand (e i) u (v i : W1p mu Omega q) x ∂mu =
      0 := by
    rw [integral_finsetSum _ fun i _ ↦ hD i]
    exact Finset.sum_eq_zero fun i _ ↦
      W1p.setIntegral_directionalProductIntegrand_eq_zero (e i) u (v i)
  rw [← zero_sub, ← h, ← integral_sub (integrable_finsetSum _ fun i _ ↦ hD i) hv]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have he (i : ι) (y : EuclideanSpace ℝ ι) : ⟪e i, y⟫_ℝ = y i := by
    simp [e, EuclideanSpace.inner_single_left]
  simp [W1p.directionalProductIntegrand_apply, he, Finset.sum_add_distrib, Finset.sum_mul,
    mul_comm (W1p.gradient u x _)]

/-- On a set of finite measure, the divergence of every zero-boundary velocity
has integral zero. -/
@[simp]
theorem W1p0.setIntegral_divergenceL_eq_zero (hmu : mu Omega ≠ ⊤)
    (v : ι → W1p0 mu Omega p) : ∫ x in Omega, W1p0.divergenceL v x ∂mu = 0 := by
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.mpr hmu
  have : p.conjExponent.HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have h := W1p.setIntegral_sum_gradient_mul_value_eq_neg
    (W1p.const 1 : W1p mu Omega p.conjExponent) v
  rw [W1p.gradient_const] at h
  rw [W1p0.divergenceL_apply]
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [W1p.coeFn_divergenceL (fun i ↦ (v i : W1p mu Omega p)),
      W1p.value_const_ae (mu := mu) (Omega := Omega) (p := p.conjExponent) 1] with x hx h1
    rw [hx, h1, mul_one]
  · rw [neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ ι) p.conjExponent (mu.restrict Omega)] with x hx
    simp only [hx, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero]

end Divergence

end TauCeti
