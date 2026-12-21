/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.Complexification
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex-valued Sobolev space `W^{1,2}(Ω)`

For a real inner product space `E` with an additive Haar measure `μ` and an open subset `Ω ⊆ E`,
the complex-valued Sobolev space `W^{1,2}(Ω; ℂ)` (`TauCeti.ComplexW12 μ Ω`) is the
Hilbert-space complexification `WithLp 2 (Complexification (W1p μ Ω 2))` of the real Sobolev space
`W1p μ Ω 2`.

It inherits its complex Hilbert space structure directly from `W1p μ Ω 2`, and embeds continuously
into `L²(Ω; ℂ)` via `TauCeti.ComplexW12.value`. When `E` is finite-dimensional with its Borel
σ-algebra, this value map is injective with dense range.

## Main declarations

* `TauCeti.ComplexW12`: the complex Sobolev space `W^{1,2}(Ω; ℂ)`.
* `TauCeti.ComplexW12.re`, `TauCeti.ComplexW12.im`, `TauCeti.ComplexW12.mk`: real and imaginary
  parts and assembly from real Sobolev functions.
* `TauCeti.ComplexW12.value`: the continuous `ℂ`-linear value map
  `ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω)`, with pointwise a.e. formula
  (`ComplexW12.value_apply_ae`), squared-norm splitting (`ComplexW12.norm_value_sq`),
  injectivity (`ComplexW12.value_injective`), and dense range (`ComplexW12.denseRange_value`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- The complex-valued first-order `L²` Sobolev space `W^{1,2}(Ω; ℂ)`, defined as the
Hilbert-space complexification of the real Sobolev space `W1p μ Ω 2`. -/
abbrev ComplexW12 (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) : Type _ :=
  WithLp 2 (Complexification (W1p μ Ω 2))

namespace ComplexW12

/-- Real part of a complex Sobolev function. -/
abbrev re (u : ComplexW12 μ Ω) : W1p μ Ω 2 := u.ofLp.re

/-- Imaginary part of a complex Sobolev function. -/
abbrev im (u : ComplexW12 μ Ω) : W1p μ Ω 2 := u.ofLp.im

/-- Assemble a complex Sobolev function from its real and imaginary parts. -/
def mk (u v : W1p μ Ω 2) : ComplexW12 μ Ω := WithLp.toLp 2 ⟨u, v⟩

/-- The real part of `mk u v` is `u`. -/
@[simp]
theorem re_mk (u v : W1p μ Ω 2) : (mk u v).re = u := (rfl)

/-- The imaginary part of `mk u v` is `v`. -/
@[simp]
theorem im_mk (u v : W1p μ Ω 2) : (mk u v).im = v := (rfl)

/-- Two complex Sobolev functions are equal if their real and imaginary parts agree. -/
@[ext]
theorem ext {u v : ComplexW12 μ Ω} (hre : u.re = v.re) (him : u.im = v.im) : u = v :=
  WithLp.ofLp_injective 2 (Complexification.ext hre him)

/-- Reassembling the real and imaginary parts of `u` recovers `u`. -/
@[simp]
theorem mk_re_im (u : ComplexW12 μ Ω) : mk u.re u.im = u := ext (re_mk _ _) (im_mk _ _)

/-- The `L²(Ω; ℂ)` value component of a complex Sobolev function, as a continuous `ℂ`-linear map. -/
def value : ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  (Lp.complexificationEquiv 2 (μ.restrict Ω)).toContinuousLinearMap.comp
    (W1p.value (mu := μ) (Omega := Ω) (p := 2)).complexifyL2

/-- Pointwise a.e. formula for `ComplexW12.value`. -/
theorem value_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      value u x = (W1p.value u.re x : ℂ) + Complex.I * (W1p.value u.im x : ℂ) := by
  filter_upwards [Lp.coeFn_complexificationEquiv
    ((W1p.value (mu := μ) (Omega := Ω) (p := 2)).complexifyL2 u)] with x hx
  simpa only [value, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply,
    re, im] using hx

/-- Squared `L²` norm of `ComplexW12.value u`. -/
theorem norm_value_sq (u : ComplexW12 μ Ω) :
    ‖value u‖ ^ 2 = ‖W1p.value u.re‖ ^ 2 + ‖W1p.value u.im‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (value u),
    ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u.re),
    ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u.im),
    ← integral_add (Lp.memLp (W1p.value u.re)).norm.integrable_sq
      (Lp.memLp (W1p.value u.im)).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [value_apply_ae u] with x hx
  rw [hx, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- `ComplexW12.value` is injective: a complex Sobolev function is determined by its `L²` value. -/
theorem value_injective : Function.Injective (value (μ := μ) (Ω := Ω)) := by
  intro u v huv
  have h := (Lp.complexificationEquiv 2 (μ.restrict Ω)).injective huv
  have hre : W1p.value u.re = W1p.value v.re := by
    simpa [re, ContinuousLinearMap.ofLp_complexifyL2_apply] using congr_arg (fun w => w.ofLp.re) h
  have him : W1p.value u.im = W1p.value v.im := by
    simpa [im, ContinuousLinearMap.ofLp_complexifyL2_apply] using congr_arg (fun w => w.ofLp.im) h
  exact ext (W1p.value_injective hre) (W1p.value_injective him)

/-- `ComplexW12.value` has dense range in `L²(Ω; ℂ)`. -/
theorem denseRange_value : DenseRange (value (μ := μ) (Ω := Ω)) := by
  refine (Lp.complexificationEquiv 2 (μ.restrict Ω)).surjective.denseRange.comp ?_
    (Lp.complexificationEquiv 2 (μ.restrict Ω)).continuous
  have hreal : DenseRange (W1p.value (mu := μ) (Omega := Ω) (p := 2)) :=
    (W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω)).mono <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨u.val, (W1p0.valueL_apply u).symm⟩
  have hsub : Dense ((LinearMap.range (W1p.value (mu := μ) (Omega := Ω) (p := 2) :
      W1p μ Ω 2 →ₗ[ℝ] Lp ℝ 2 (μ.restrict Ω))).complexifyL2 :
      Set (WithLp 2 (Complexification (Lp ℝ 2 (μ.restrict Ω))))) := by
    rw [Submodule.dense_complexifyL2_iff]
    exact hreal
  refine hsub.mono ?_
  intro z hz
  rcases (Submodule.mem_complexifyL2 _ z).mp hz with ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
  refine ⟨mk u₁ u₂, WithLp.ofLp_injective 2 (Complexification.ext ?_ ?_)⟩
  · simpa [ContinuousLinearMap.ofLp_complexifyL2_apply] using hu₁
  · simpa [ContinuousLinearMap.ofLp_complexifyL2_apply] using hu₂

end FiniteDimensional

end ComplexW12

end TauCeti
