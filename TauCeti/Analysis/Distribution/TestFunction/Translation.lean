/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Topology.Algebra.Support
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Translation of test functions

This file translates a test function on an open set `V` in the opposite direction to a vector
`x`, producing a test function on any open set `Ω` that contains `tsupport ρ + x` (or in particular
`V + x`). The codomain may be any real normed space. This is the common test-function operation used
to prove translation invariance of weak derivatives, distributional variation, and iterated
directional derivatives of regularizations.

## Main declarations

* `TestFunction.translateOfMapsTo`: translate a `Cⁿ` test function `ρ` by `x` whenever
  `tsupport ρ + x ⊆ Ω`.
* `TestFunction.translateOfMapsTo_apply`, `TestFunction.translateOfMapsTo_zero`,
  `TestFunction.translateOfMapsTo_translateOfMapsTo`: evaluation, zero-translation identity, and
  composition of translated test functions.
* `TestFunction.tsupport_translateOfMapsTo`: support of a translated test function.
* `TestFunction.fderiv_translateOfMapsTo`: Fréchet derivatives commute with translation.
* `TestFunction.lineDeriv_translateOfMapsTo`: directional derivatives commute with translation.
* `TestFunction.lineDerivOp_translateOfMapsTo`,
  `TestFunction.iteratedLineDerivOp_translateOfMapsTo`,
  `TestFunction.laplacianCLM_translateOfMapsTo`: directional, iterated directional, and
  Laplacian operators commute with translation.
* `TauCeti.exists_testFunction_eq_intervalIntegral`: segment averages of a test function are test
  functions.
* `TauCeti.reflectTranslateTestFunction`: the reflected translate `t ↦ ρ (y - t)` of a smooth
  compactly supported function, as a test function on `Omega`.
* `TauCeti.fderiv_reflectTranslateTestFunction`, `TauCeti.lineDeriv_reflectTranslateTestFunction`:
  derivatives of the reflected translate.
* `TestFunction.translateIteratedFDerivAlong`: package
  `y ↦ TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ ρ (y - z)) x` as a test function on `Ω`.
-/

public section

noncomputable section

namespace TestFunction

open LineDeriv Set TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω V : Opens E}

/-- Translate a `Cⁿ` test function `ρ` in the opposite direction by `x`, as a test function on `Ω`
whenever `tsupport ρ + x ⊆ Ω`. -/
def translateOfMapsTo {n : ℕ∞} (ρ : 𝓓^{n}(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) : 𝓓^{n}(Ω, F) where
  toFun y := ρ (y - x)
  contDiff' := ρ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := by
    simpa [sub_eq_add_neg, Function.comp_def, Homeomorph.addRight] using
      ρ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-x))
  tsupport_subset' y hy := by
    rw [TauCeti.tsupport_comp_sub_right] at hy
    simpa using h hy

@[simp]
theorem translateOfMapsTo_apply {n : ℕ∞} (ρ : 𝓓^{n}(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (y : E) :
    ρ.translateOfMapsTo h y = ρ (y - x) := by rfl

/-- Translating a test function by `0` on the same domain leaves it unchanged. -/
@[simp]
theorem translateOfMapsTo_zero {n : ℕ∞} (ρ : 𝓓^{n}(V, F))
    (h : MapsTo (· + 0) (tsupport (ρ : E → F)) V) :
    ρ.translateOfMapsTo h = ρ := by
  ext y
  simp

/-- The support of `ρ.translateOfMapsTo h` is the translated support of `ρ`. -/
@[simp]
theorem tsupport_translateOfMapsTo {n : ℕ∞} (ρ : 𝓓^{n}(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) :
    tsupport (ρ.translateOfMapsTo h : E → F) = (· - x) ⁻¹' tsupport (ρ : E → F) := by
  rw [funext (translateOfMapsTo_apply ρ h), TauCeti.tsupport_comp_sub_right]

/-- Successive admissible translations compose to translation by the sum. -/
theorem translateOfMapsTo_translateOfMapsTo {n : ℕ∞} {W : Opens E} (ρ : 𝓓^{n}(V, F))
    {x₁ x₂ : E} (h₁ : MapsTo (· + x₁) (tsupport (ρ : E → F)) W)
    (h₂ : MapsTo (· + x₂) (tsupport ((ρ.translateOfMapsTo h₁ : 𝓓^{n}(W, F)) : E → F)) Ω) :
    (ρ.translateOfMapsTo h₁).translateOfMapsTo h₂ =
      ρ.translateOfMapsTo (x := x₁ + x₂) (by
        intro z hz
        have hz' : z + x₁ ∈ tsupport ((ρ.translateOfMapsTo h₁ : 𝓓^{n}(W, F)) : E → F) := by
          rw [tsupport_translateOfMapsTo]
          simpa using hz
        simpa [add_assoc] using h₂ hz') := by
  ext y
  simp only [translateOfMapsTo_apply, sub_sub, add_comm x₂ x₁]

/-- The Fréchet derivative of a translated test function is the translated Fréchet
derivative. -/
@[simp]
theorem fderiv_translateOfMapsTo {n : ℕ∞} (ρ : 𝓓^{n}(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (y : E) :
    fderiv ℝ (ρ.translateOfMapsTo h : E → F) y = fderiv ℝ (ρ : E → F) (y - x) := by
  rw [funext (translateOfMapsTo_apply ρ h), fderiv_comp_sub]

/-- The directional derivative of a translated test function is the translated directional
derivative. -/
@[simp]
theorem lineDeriv_translateOfMapsTo {n : ℕ∞} (ρ : 𝓓^{n}(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (y w : E) :
    lineDeriv ℝ (ρ.translateOfMapsTo h : E → F) y w = lineDeriv ℝ (ρ : E → F) (y - x) w := by
  simp only [lineDeriv, translateOfMapsTo_apply, sub_eq_add_neg]
  congr 1; funext t; congr 1; abel

/-- The directional derivative operator commutes with translating a test function. -/
@[simp]
theorem lineDerivOp_translateOfMapsTo (ρ : 𝓓(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (v : E) :
    ∂_{v} (ρ.translateOfMapsTo h) =
      (∂_{v} ρ).translateOfMapsTo (h.mono_left (tsupport_lineDerivOp_subset ρ v)) := by
  ext y; simp

/-- The iterated directional derivative operator commutes with translating a test function. -/
@[simp]
theorem iteratedLineDerivOp_translateOfMapsTo (ρ : 𝓓(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) {k : ℕ} (m : Fin k → E) :
    ∂^{m} (ρ.translateOfMapsTo h) =
      (∂^{m} ρ).translateOfMapsTo (h.mono_left (tsupport_iteratedLineDerivOp_subset ρ m)) := by
  ext y
  rw [iteratedLineDerivOp_apply_eq_iteratedFDeriv, translateOfMapsTo_apply,
    iteratedLineDerivOp_apply_eq_iteratedFDeriv, funext (ρ.translateOfMapsTo_apply h),
    iteratedFDeriv_comp_sub]

section InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω V : Opens E}

/-- The Laplacian operator commutes with translating a test function. -/
@[simp]
theorem laplacianCLM_translateOfMapsTo (ρ : 𝓓(V, F)) {x : E}
    (h : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) :
    laplacianCLM ℝ E 𝓓(Ω, F) (ρ.translateOfMapsTo h) =
      (laplacianCLM ℝ E 𝓓(V, F) ρ).translateOfMapsTo
        (h.mono_left (tsupport_laplacianCLM_subset ρ)) := by
  ext y
  simp only [laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E), sum_apply,
    lineDerivOp_translateOfMapsTo, translateOfMapsTo_apply]

end InnerProductSpace

end TestFunction

namespace TauCeti

open Function MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Omega V : Opens E} {h : E}

/-- For `g ∈ 𝓓(V, F)`, the function `Φ y = ∫₀¹ g (y - t h) dt` is a test function on
`Omega`, as soon as the segments `x + [0, 1] h` starting in `V` lie in `Omega`. -/
theorem exists_testFunction_eq_intervalIntegral
    (hVO : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) V Omega) (g : 𝓓(V, F)) :
    ∃ Φ : 𝓓(Omega, F), ∀ y, Φ y = ∫ t in (0 : ℝ)..1, g (y - t • h) := by
  set Φ : E → F := fun y => ∫ t in (0 : ℝ)..1, g (y - t • h) with hΦ_def
  have hΦs : ContDiff ℝ ∞ Φ := by
    rw [← contDiffOn_univ]
    refine (contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
      (F := fun p : E × ℝ => g (p.1 - p.2 • h)) (μ := (volume : Measure unitInterval))
      (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ
      (g.contDiff.comp (contDiff_fst.sub (contDiff_snd.smul contDiff_const))).contDiffOn
      fun _ _ _ => mem_univ _).congr fun y _ => ?_
    simp [hΦ_def, intervalIntegral_eq_integral_unitInterval]
  -- `Φ` vanishes off the compact set `C ⊆ Omega` swept out by `tsupport g` along `[0, 1] h`.
  set C : Set E := (fun p : E × ℝ => p.1 + p.2 • h) '' (tsupport g ×ˢ Icc 0 1)
  have hCc : IsCompact C :=
    (g.hasCompactSupport.isCompact.prod isCompact_Icc).image (by fun_prop)
  have hCO : C ⊆ Omega := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact hVO t ht (g.tsupport_subset hx)
  have hΦC (y : E) (hy : y ∉ C) : Φ y = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : F)) fun t ht => ?_).trans
      (by simp)
    rw [uIcc_of_le zero_le_one] at ht
    exact image_eq_zero_of_notMem_tsupport fun hmem =>
      hy ⟨(y - t • h, t), ⟨hmem, ht⟩, by simp⟩
  have hsupp : support Φ ⊆ C := fun y hy => by
    by_contra hyC
    exact hy (hΦC y hyC)
  exact ⟨⟨Φ, hΦs, HasCompactSupport.intro hCc hΦC,
    (closure_minimal hsupp hCc.isClosed).trans hCO⟩, fun _ => rfl⟩

/-- The reflected translate `t ↦ ρ (y - t)` of a smooth compactly supported function `ρ`, as a
test function on `Omega`; this needs `y - t ∈ Omega` for every `t` in the support of `ρ`. Its
pairing with a function `u` is the convolution `(ρ ⋆ u) y`. -/
def reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega) :
    𝓓(Omega, F) :=
  ⟨ρ ∘ Homeomorph.subLeft y, hρ.comp (contDiff_const.sub contDiff_id),
    hρc.comp_homeomorph _, fun t ht ↦ by
      simpa using hy _ (tsupport_comp_subset_preimage ρ (Homeomorph.subLeft y).continuous ht)⟩

/-- The reflected translate of `ρ` about `y` takes the value `ρ (y - t)` at `t`. -/
@[simp]
theorem reflectTranslateTestFunction_apply (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t : E) : reflectTranslateTestFunction ρ y hρ hρc hy t = ρ (y - t) :=
  (rfl)

/-- The reflected translate of `ρ` about `y` is the function `t ↦ ρ (y - t)`. -/
theorem coe_reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega) :
    ⇑(reflectTranslateTestFunction ρ y hρ hρc hy) = fun t ↦ ρ (y - t) :=
  (rfl)

/-- The Fréchet derivative of the reflected translate `t ↦ ρ (y - t)` is
`t ↦ -fderiv ℝ ρ (y - t)`. -/
@[simp]
theorem fderiv_reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t : E) :
    fderiv ℝ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t = -fderiv ℝ ρ (y - t) := by
  rw [coe_reflectTranslateTestFunction]
  simpa [Function.comp_def] using ((hρ.differentiable (by simp) (y - t)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).const_sub y)).fderiv

/-- The directional derivative of the reflected translate `t ↦ ρ (y - t)` in the direction `v`
is `-fderiv ℝ ρ (y - t) v`. -/
@[simp]
theorem lineDeriv_reflectTranslateTestFunction (ρ : E → F) (y : E)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hy : ∀ t ∈ tsupport ρ, y - t ∈ Omega)
    (t v : E) :
    lineDeriv ℝ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t v =
      -fderiv ℝ ρ (y - t) v := by
  rw [((reflectTranslateTestFunction ρ y hρ hρc hy).contDiff.differentiable (by simp)
    t).lineDeriv_eq_fderiv, fderiv_reflectTranslateTestFunction, neg_apply]

end TauCeti

namespace TestFunction

open LineDeriv Set TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω V : Opens E}

/-- Package `y ↦ TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ ρ (y - z)) x` as a test function on `Ω`,
for any admissible translation `x` of `ρ`. -/
def translateIteratedFDerivAlong (ρ : 𝓓(V, F)) {x : E}
    (hx : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (vs : List E) : 𝓓(Ω, F) :=
  ((-1 : ℝ) ^ vs.length • ∂^{vs.get} ρ).translateOfMapsTo
    (hx.mono_left ((tsupport_smul_subset_right _ _).trans
      (ρ.tsupport_iteratedLineDerivOp_subset vs.get)))

@[simp]
theorem translateIteratedFDerivAlong_apply (ρ : 𝓓(V, F)) {x : E}
    (hx : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (vs : List E) (y : E) :
    ρ.translateIteratedFDerivAlong hx vs y =
      TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ ρ (y - z)) x := by
  rw [translateIteratedFDerivAlong, translateOfMapsTo_apply,
    smul_neg_one_pow_iteratedLineDerivOp_sub_apply, List.ofFn_get]

/-- The support of `ρ.translateIteratedFDerivAlong hx vs` lies in `(· - x) ⁻¹' tsupport ρ`. -/
theorem tsupport_translateIteratedFDerivAlong_subset (ρ : 𝓓(V, F)) {x : E}
    (hx : MapsTo (· + x) (tsupport (ρ : E → F)) Ω) (vs : List E) :
    tsupport (ρ.translateIteratedFDerivAlong hx vs : E → F) ⊆ (· - x) ⁻¹' tsupport (ρ : E → F) := by
  rw [translateIteratedFDerivAlong, tsupport_translateOfMapsTo]
  exact preimage_mono ((tsupport_smul_subset_right _ _).trans
    (ρ.tsupport_iteratedLineDerivOp_subset vs.get))

end TestFunction

