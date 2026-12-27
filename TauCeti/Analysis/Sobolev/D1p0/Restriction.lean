/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Restriction and extension by zero for `D^{1,p}_0(Ω)`

An element of the homogeneous Sobolev space `D^{1,p}_0(Ω)` (`TauCeti.D1p0`) is recorded by its
gradient field in `Lᵖ(Ω, E)`, a limit of gradients of test functions. It need not be the gradient
of a function in `Lᵖ(Ω)`: on the whole space the potential of an element of `D^{1,2}_0(ℝⁿ)` is in
general not square integrable. This file shows that it is nevertheless locally the gradient of a
Sobolev function: on every bounded convex open set `U ⊆ Ω`, the restriction of `u ∈ D^{1,p}_0(Ω)`
to `U` is the weak gradient of an element of `W^{1,p}(U)`
(`TauCeti.D1p0.exists_w1p_gradient_ae_eq`). This lets local estimates stated for `W^{1,p}`
functions, such as mean oscillation estimates on balls, apply to elements of `D^{1,p}_0(Ω)`. On the
whole space these local potentials glue: every element of `D^{1,p}_0(E)` is the weak gradient of a
locally integrable function (`TauCeti.D1p0.exists_hasWeakFDerivOn`).

When the Sobolev exponent `q` is finite, the Sobolev embedding fixes a representative in
`L^q(Ω)`. On any finite-measure open subset `U ⊆ Ω`, Hölder's inequality puts this representative
in `Lᵖ(U)`. The map `TauCeti.D1p0.restrictW1pL` thus gives a canonical restriction to `W^{1,p}(U)`
for use in local compactness estimates.

In the other direction, `TauCeti.D1p0.extendByZeroₗᵢ` embeds the space isometrically into
the homogeneous space on any larger open set by extending the gradient field by zero.

## Local potentials on convex sets

On the bounded convex set `U` the weak gradients of the elements of `W^{1,p}(U)` form a closed
subset of `Lᵖ(U, E)` (`TauCeti.W1p.isClosed_range_gradient_of_convex`, from the Poincaré–Wirtinger
inequality). It contains the restriction to `U` of the gradient of every test function on `Ω`, and
restriction from `Lᵖ(Ω, E)` to `Lᵖ(U, E)` is continuous, so it contains the restriction of every
element of their closure `D^{1,p}_0(Ω)`.

On the whole space, the potentials on the balls `ball 0 (k + 1)`, normalized to have mean zero on
the unit ball, agree on overlaps, since two Sobolev functions with the same gradient on a connected
set differ by a constant, and glue to a potential on `E`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace D1p0

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  {Ω Ω' U V : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

section Extension

variable [IsFiniteMeasureOnCompacts μ] (h : Ω ≤ Ω')

/-- Isometric extension by zero from `D^{1,p}_0(Ω)` to a larger open set. -/
def extendByZeroₗᵢ : D1p0 μ Ω p →ₗᵢ[ℝ] D1p0 μ Ω' p :=
  ((ofTestFunctionₗ μ Ω' p).comp (TestFunction.monoCLM ℝ).toLinearMap).extendOfIsometry
    denseRange_ofTestFunctionₗ (fun φ ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, norm_ofTestFunctionₗ,
        TestFunction.coe_monoCLM_of_le le_rfl h])

/-- A test function extends to the same test function on the larger open set. -/
@[simp]
theorem extendByZeroₗᵢ_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    extendByZeroₗᵢ h (ofTestFunctionₗ μ Ω p φ) =
      ofTestFunctionₗ μ Ω' p (TestFunction.monoCLM ℝ φ) := by
  rw [extendByZeroₗᵢ, LinearMap.extendOfIsometry_eq]
  rfl

/-- The gradient field of the extension is the extension by zero of the gradient field. -/
@[simp]
theorem coe_extendByZeroₗᵢ (u : D1p0 μ Ω p) :
    (extendByZeroₗᵢ h u : Lp E p (μ.restrict Ω')) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (u : Lp E p (μ.restrict Ω)) := by
  refine (denseRange_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p)).induction_on u
    (isClosed_eq (continuous_subtypeVal.comp (extendByZeroₗᵢ h).continuous)
      (LinearIsometry.continuous _ |>.comp continuous_subtypeVal)) ?_
  intro φ
  rw [extendByZeroₗᵢ_ofTestFunctionₗ, coe_ofTestFunctionₗ, coe_ofTestFunctionₗ]
  refine (extendByZeroLpₗᵢ_eq_of_ae_eq ℝ _ _ (support_gradient_testFunction_subset φ)
    (gradientTestFunctionLp_apply_ae p φ) ?_).symm
  simpa only [TestFunction.coe_monoCLM_of_le le_rfl h] using
    gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω') p (TestFunction.monoCLM ℝ φ)

/-- Extending by zero to the original open set leaves the element unchanged. -/
@[simp]
theorem extendByZeroₗᵢ_self (u : D1p0 μ Ω p) : extendByZeroₗᵢ le_rfl u = u := by
  apply Subtype.ext
  simp only [coe_extendByZeroₗᵢ, extendByZeroLpₗᵢ_self]

/-- Successive extensions by zero agree with extension along the composite inclusion. -/
@[simp]
theorem extendByZeroₗᵢ_extendByZeroₗᵢ {Ω'' : Opens E} (h' : Ω' ≤ Ω'') (u : D1p0 μ Ω p) :
    extendByZeroₗᵢ h' (extendByZeroₗᵢ h u) = extendByZeroₗᵢ (h.trans h') u := by
  apply Subtype.ext
  simp only [coe_extendByZeroₗᵢ, extendByZeroLpₗᵢ_extendByZeroLpₗᵢ]

end Extension

variable [μ.IsAddHaarMeasure]
variable (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
  (hU : U ≤ Ω) [IsFiniteMeasure (μ.restrict U)]

/-- Restrict the Sobolev representative and its weak gradient to a finite-measure open set. -/
def restrictW1pL : D1p0 μ Ω p →L[ℝ] W1p μ U p := by
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hpq : p ≤ q := ENNReal.inv_le_inv.1 (le_self_add.trans_eq hexp)
  have i := SetLike.coe_subset_coe.mpr hU
  let A : D1p0 μ Ω p →L[ℝ] Lp ℝ p (μ.restrict U) :=
    Lp.ofExponentLEL ℝ ℝ hpq ∘L Lp.restrictOfSubsetL i ∘L sobolevEmbeddingL hexp
  let G : D1p0 μ Ω p →L[ℝ] Lp E p (μ.restrict U) :=
    Lp.restrictOfSubsetL i ∘L (d1p0Submodule μ Ω p).toSubmodule.subtypeL
  have hw (u : D1p0 μ Ω p) :
      HasWeakFDerivOn μ U (A u) (fun x ↦ innerSL ℝ (G u x)) := by
    have ha : A u =ᵐ[μ.restrict U] sobolevEmbeddingL hexp u := by
      simp only [A, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
      exact Lp.coeFn_restrictOfSubsetL i _
    have hd := (hasWeakFDerivOn_sobolevEmbeddingL hq hexp u).mono hU
    refine (hd.congr_ae ha.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_restrictOfSubsetL i (u : Lp E p (μ.restrict Ω))] with x hx
    exact congrArg (innerSL ℝ) hx.symm
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ W1p.mk (A u) (G u) (hw u)
      map_add' := by intros; apply W1p.ext_value; simp
      map_smul' := by intros; apply W1p.ext_value; simp }
    (‖A‖ + ‖G‖) ?_
  intro u
  apply (W1p.norm_le_norm_value_add_norm_gradient _).trans
  simp only [LinearMap.coe_mk, AddHom.coe_mk, W1p.value_mk, W1p.gradient_mk, add_mul]
  exact add_le_add (A.le_opNorm u) (G.le_opNorm u)

/-- The value of the restriction is the Sobolev representative restricted to `U` and
included in `Lᵖ(U)` by Hölder's inequality. -/
@[simp]
theorem value_restrictW1pL (u : D1p0 μ Ω p) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    W1p.value (restrictW1pL hq hexp hU u) =
      Lp.ofExponentLEL ℝ ℝ (ENNReal.inv_le_inv.1 (le_self_add.trans_eq hexp))
        (Lp.restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) (sobolevEmbeddingL hexp u)) := by
  simp [restrictW1pL]

/-- Restriction retains the value of the Sobolev representative almost everywhere. -/
theorem value_restrictW1pL_ae (u : D1p0 μ Ω p) :
    W1p.value (restrictW1pL hq hexp hU u) =ᵐ[μ.restrict U] sobolevEmbeddingL hexp u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [value_restrictW1pL, Lp.coeFn_ofExponentLEL]
  exact Lp.coeFn_restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) (sobolevEmbeddingL hexp u)

/-- Restricting a test function agrees with restricting its Sobolev jet. -/
@[simp]
theorem restrictW1pL_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    restrictW1pL hq hexp hU (ofTestFunctionₗ μ Ω p φ) =
      W1p.restrictL hU (W1p.ofTestFunctionₗ μ Ω p φ) := by
  apply W1p.ext_value
  refine Lp.ext ((value_restrictW1pL_ae hq hexp hU _).trans
    (.trans ?_ (W1p.value_restrictL_ofTestFunctionₗ_ae hU φ).symm))
  rw [sobolevEmbeddingL_ofTestFunctionₗ hq]
  exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
    (testFunctionLp_apply_ae q φ)

/-- The weak gradient of the restriction is the restricted gradient field. -/
@[simp]
theorem gradient_restrictW1pL (u : D1p0 μ Ω p) :
    W1p.gradient (restrictW1pL hq hexp hU u) =
      Lp.restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) (u : Lp E p (μ.restrict Ω)) := by
  simp [restrictW1pL]

/-- Restriction retains the original gradient field almost everywhere on `U`. -/
theorem gradient_restrictW1pL_ae (u : D1p0 μ Ω p) :
    W1p.gradient (restrictW1pL hq hexp hU u) =ᵐ[μ.restrict U] (u : Lp E p (μ.restrict Ω)) := by
  rw [gradient_restrictW1pL]
  exact Lp.coeFn_restrictOfSubsetL (SetLike.coe_subset_coe.mpr hU) _

/-- Further restriction in `W^{1,p}` agrees with direct restriction to the smaller open set. -/
@[simp]
theorem restrictL_restrictW1pL (hVU : V ≤ U) (hU : U ≤ Ω) [IsFiniteMeasure (μ.restrict V)]
    (u : D1p0 μ Ω p) :
    W1p.restrictL hVU (restrictW1pL hq hexp hU u) = restrictW1pL hq hexp (hVU.trans hU) u := by
  apply W1p.restrictL_eq_of_value_ae_eq
  exact Filter.EventuallyEq.trans (
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVU)
      (value_restrictW1pL_ae hq hexp hU u))
    (value_restrictW1pL_ae hq hexp (hVU.trans hU) u).symm

include hq in
/-- The Sobolev representative of a zero extension is the zero extension of the representative. -/
@[simp]
theorem sobolevEmbeddingL_extendByZeroₗᵢ (h : Ω ≤ Ω') (u : D1p0 μ Ω p) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    sobolevEmbeddingL hexp (extendByZeroₗᵢ h u) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (sobolevEmbeddingL hexp u) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine (denseRange_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p)).induction_on u
    (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp (extendByZeroₗᵢ h).continuous)
      (LinearIsometry.continuous _ |>.comp (sobolevEmbeddingL hexp).continuous)) ?_
  intro φ
  rw [extendByZeroₗᵢ_ofTestFunctionₗ, sobolevEmbeddingL_ofTestFunctionₗ hq,
    sobolevEmbeddingL_ofTestFunctionₗ hq]
  refine (extendByZeroLpₗᵢ_eq_of_ae_eq ℝ _ _ ((subset_tsupport _).trans φ.tsupport_subset)
    (testFunctionLp_apply_ae q φ) ?_).symm
  simpa only [TestFunction.coe_monoCLM_of_le le_rfl h] using
    testFunctionLp_apply_ae (mu := μ) (Omega := Ω') q (TestFunction.monoCLM ℝ φ)

/-- On an open subset of the original domain, extension by zero leaves restriction unchanged. -/
@[simp]
theorem restrictW1pL_extendByZeroₗᵢ (h : Ω ≤ Ω') (u : D1p0 μ Ω p) :
    restrictW1pL hq hexp (hU.trans h) (extendByZeroₗᵢ h u) = restrictW1pL hq hexp hU u := by
  apply W1p.ext_value
  refine Lp.ext ((value_restrictW1pL_ae hq hexp (hU.trans h) _).trans
    (.trans ?_ (value_restrictW1pL_ae hq hexp hU u).symm))
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rw [sobolevEmbeddingL_extendByZeroₗᵢ hq hexp]
  exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
    (coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr h) (sobolevEmbeddingL hexp u))

end D1p0

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Elements of `D^{1,p}_0(Ω)` are locally gradients of Sobolev functions.** On a bounded convex
open set `U ⊆ Ω`, every `u ∈ D^{1,p}_0(Ω)` agrees almost everywhere on `U` with the weak gradient
of some `v ∈ W^{1,p}(U)`. -/
theorem D1p0.exists_w1p_gradient_ae_eq {U : Opens E} (hU : U ≤ Omega)
    (hconv : Convex ℝ (U : Set E)) (hb : Bornology.IsBounded (U : Set E)) (u : D1p0 mu Omega p) :
    ∃ v : W1p mu U p, W1p.gradient v =ᵐ[mu.restrict U] (u : Lp E p (mu.restrict Omega)) := by
  -- Restriction of `Lᵖ` classes from `Ω` to `U`.
  have hle : mu.restrict (U : Set E) ≤ (1 : ℝ≥0∞) • mu.restrict Omega := by
    simpa only [one_smul] using Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hU)
  set ρ : Lp E p (mu.restrict Omega) →L[ℝ] Lp E p (mu.restrict U) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hle
  -- The gradients of `W^{1,p}(U)` form a closed set, which contains the restricted gradient of
  -- every test function.
  have hclosed := W1p.isClosed_range_gradient_of_convex (mu := mu) (p := p) hconv hb
  have htest : ∀ φ : 𝓓(Omega, ℝ), ρ (gradientTestFunctionLp p φ) ∈ range
      (W1p.gradient : W1p mu U p →L[ℝ] Lp E p (mu.restrict U)) := by
    intro φ
    refine ⟨W1p.restrictL hU (W1p.ofTestFunctionₗ mu Omega p φ), Lp.ext ?_⟩
    have hφU : ∀ᵐ x ∂mu.restrict U, gradientTestFunctionLp (mu := mu) p φ x =
        _root_.gradient (φ : E → ℝ) x :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
        (gradientTestFunctionLp_apply_ae p φ)
    filter_upwards [W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) hU φ,
      Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hle (gradientTestFunctionLp (mu := mu) p φ), hφU]
      with x hw hρ hφ
    rw [hw, hρ, hφ]
  -- So does the restriction of every element of `D^{1,p}_0(Ω)`, their limits.
  have hu : (u : Lp E p (mu.restrict Omega)) ∈
      ρ ⁻¹' range (W1p.gradient : W1p mu U p →L[ℝ] Lp E p (mu.restrict U)) := by
    have hsub : closure (range (gradientTestFunctionLp (mu := mu) (Omega := Omega) p)) ⊆
        ρ ⁻¹' range (W1p.gradient : W1p mu U p →L[ℝ] Lp E p (mu.restrict U)) :=
      closure_minimal (range_subset_iff.2 htest) (hclosed.preimage ρ.continuous)
    exact hsub (coe_d1p0Submodule (mu := mu) (Omega := Omega) (p := p) ▸ u.property)
  obtain ⟨v, hv⟩ := hu
  refine ⟨v, ?_⟩
  rw [hv]
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hle _

/-- **Elements of `D^{1,p}_0(E)` are weak gradients.** Every `u ∈ D^{1,p}_0(E)` on the whole space
is the weak gradient of a function `q : E → ℝ`. The potentials of `u` on the balls
`ball 0 (k + 1)`, normalized to have mean zero on the unit ball, agree on overlaps and glue. -/
theorem D1p0.exists_hasWeakFDerivOn (u : D1p0 mu ⊤ p) :
    ∃ q : E → ℝ, HasWeakFDerivOn mu ⊤ q
      fun x ↦ innerSL ℝ ((u : Lp E p (mu.restrict ((⊤ : Opens E) : Set E))) x) := by
  set w : Lp E p (mu.restrict ((⊤ : Opens E) : Set E)) :=
    (u : Lp E p (mu.restrict ((⊤ : Opens E) : Set E)))
  let B : ℕ → Opens E := fun k ↦ ⟨ball 0 (k + 1), isOpen_ball⟩
  have hBmono {k m : ℕ} (hkm : k ≤ m) : B k ≤ B m :=
    ball_subset_ball (by simp only [add_le_add_iff_right, Nat.cast_le, hkm])
  have hfin (k) : IsFiniteMeasure (mu.restrict (B k : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hB0 (k) : ball (0 : E) 1 ⊆ B k := fun x hx ↦ hBmono (Nat.zero_le k) (by simpa [B] using hx)
  choose v hv using fun k ↦ D1p0.exists_w1p_gradient_ae_eq (U := B k) le_top (convex_ball _ _)
    isBounded_ball u
  let c : ℕ → ℝ := fun k ↦ ⨍ x in ball (0 : E) 1, W1p.value (v k) x ∂mu
  let a : ℕ → E → ℝ := fun k x ↦ W1p.value (v k) x - c k
  -- Each normalized potential has weak gradient `u` on its ball.
  have ha (k) : HasWeakFDerivOn mu (B k) (a k) fun x ↦ innerSL ℝ (w x) := by
    have hconst : HasWeakFDerivOn mu (B k) (fun _ ↦ c k) fun _ ↦ 0 :=
      hasWeakFDerivOn_iff.2 fun e ↦ by
        simpa only [zero_apply] using hasWeakLineDerivOn_const (μ := mu) (Ω := B k) (v := e) (c k)
    refine ((W1p.hasWeakFDerivOn (v k)).sub hconst).congr_ae_deriv ?_
    filter_upwards [hv k] with x hx
    simp only [Pi.sub_apply, sub_zero, hx, w]
  -- Two potentials differ by a constant on the smaller ball, so their normalizations agree.
  have hle {k m : ℕ} (hkm : k ≤ m) : a m =ᵐ[mu.restrict (B k)] a k := by
    obtain ⟨e, hdiff⟩ := W1p.exists_value_ae_eq_add_const_of_gradient_ae_eq_of_le (hBmono hkm)
      (convex_ball (0 : E) _).isPreconnected (u := v k) (v := v m)
      (.trans (ae_restrict_of_ae_restrict_of_subset (hBmono hkm) (hv m)) (hv k).symm)
    have hint : IntegrableOn (W1p.value (v k)) (ball (0 : E) 1) mu :=
      IntegrableOn.mono_set ((Lp.memLp (W1p.value (v k))).integrable Fact.out) (hB0 k)
    have hc : c m = c k + e := by
      have h₁ := setAverage_congr_fun (μ := mu) measurableSet_ball ((ae_restrict_iff'
        measurableSet_ball).1 (ae_restrict_of_ae_restrict_of_subset (hB0 k) hdiff))
      have h₂ := setAverage_add hint (integrableOn_const (C := e) measure_ball_lt_top.ne)
      rw [setAverage_const (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne] at h₂
      exact h₁.trans h₂
    filter_upwards [hdiff] with x hx
    simp only [a, hx, hc]
    ring
  have hcompat (k m : ℕ) : a k =ᵐ[mu.restrict ((B k : Set E) ∩ B m)] a m := by
    rcases le_total k m with hkm | hmk
    · simpa only [inter_eq_left.2 (hBmono hkm)] using (hle hkm).symm
    · simpa only [inter_eq_right.2 (hBmono hmk)] using hle hmk
  obtain ⟨q, hq⟩ := exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (fun k ↦ (B k).isOpen.measurableSet) hcompat
  have hsup : (⨆ k, B k) = ⊤ := Opens.coe_inj.1 (by simp [B, iUnion_ball_nat_succ])
  have h : HasWeakFDerivOn mu (⨆ k, B k) q fun x ↦ innerSL ℝ (w x) :=
    (hasWeakFDerivOn_iSup_iff B).2 fun k ↦ (ha k).congr_ae (Filter.EventuallyEq.symm (hq k))
  exact ⟨q, by rwa [hsup] at h⟩

end TauCeti
