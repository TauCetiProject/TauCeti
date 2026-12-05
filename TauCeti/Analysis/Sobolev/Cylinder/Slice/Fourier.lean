/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Analysis.Sobolev.Circle.VectorLp
public import TauCeti.Analysis.Sobolev.Strip.SliceAverage
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.MeasureTheory.Function.Lp.UnitAddCircle

/-!
# Sections of the cylinder as paths of loops

Let `F` be a complex Hilbert space. A square-integrable section `f` of the trivial bundle with
fibre `F` over the cylinder `ℝ × S¹`, read on the strip `ℝ × [0, 1]`
(`TauCeti.StripSobolev.stripMeasure`), is the same as a square-integrable path `s ↦ f(s, ·)` of
loops in `L²(S¹, F)`, and through Parseval's identity a path of coefficient sequences in the
circle Sobolev space `H⁰(S¹, F)`. This file constructs the linear isometric equivalence

`L²(ℝ × S¹, F) ≃ₗᵢ[ℂ] L²(ℝ, H⁰(S¹, F))`

(`TauCeti.CylinderSobolev.sliceLpₗᵢ`), and computes it: for almost every `s`, the `n`-th
coefficient of the image of `f` at `s` is the `n`-th Fourier coefficient
`∫₀¹ e^{-2πint} f(s, t) dt` of the slice `f(s, ·)`
(`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`). In particular its zero coefficient is the slice
average of `f` (`TauCeti.CylinderSobolev.ae_coeff_zero_sliceLpₗᵢ`). Conversely, the section
attached to a path `g` takes at almost every `(s, t)` the value at `t` of the loop in `L²(S¹, F)`
with coefficients `g s` (`TauCeti.CylinderSobolev.ae_ae_sliceLpₗᵢ_symm_apply`). The slices of a
section represented by a continuous map `g` of period one in `t` are the classes of its continuous
loops `t ↦ g (s, t)` (`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_ofContinuousMap`).

The equivalence is the composite of three identifications.

* **Fubini.** The strip measure is the product of Lebesgue measure on `ℝ` and on `[0, 1]`
  (`TauCeti.StripSobolev.stripMeasure_eq_prod`), and sending a section to the classes of its
  slices is a linear isometric equivalence `L²(μ ⊗ ν, F) ≃ L²(μ, L²(ν, F))`
  (`MeasureTheory.Lp.curryEquiv`).
* **The fundamental domain.** The covering map `ℝ → AddCircle 1` restricted to `[0, 1]` carries
  Lebesgue measure to Haar measure, and identifies `L²([0, 1], F)` with `L²(AddCircle 1, F)`
  (`TauCeti.UnitAddCircle.intervalLpₗᵢ`).
* **Parseval.** `L²(AddCircle 1, F)` is `H⁰(S¹, F)` (`TauCeti.CircleSobolev.toVectorLpₗᵢ`).

The space `L²(ℝ, H⁰(S¹, F))` is the target of the trajectory operators `u ↦ (ι ∘ u)' + A(s) u` on
paths in the circle Sobolev spaces (`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` with
`ι` the inclusion of `H¹(S¹, F)` in `H⁰(S¹, F)`), while the Sobolev realizations of Cauchy–Riemann
operators `∂s + J ∂t + S` on the cylinder, defined on `TauCeti.CylinderSobolev.H1`, take values in
`L²(ℝ × S¹, F)`. The equivalence identifies these two targets.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the
  operator `d/ds + A(s)` on paths in `L²(S¹)`.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod sliceAverage sliceAverage_apply)

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### Sections of the cylinder as paths of coefficient sequences -/

variable [CompleteSpace F]

/-- `L²([0, 1], F) ≃ H⁰(S¹, F)`: a function on the fundamental domain `[0, 1]`, read as a loop on
`AddCircle 1`, sent to its Fourier coefficients. -/
private def sliceCircleₗᵢ :
    Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ] CircleSobolev 0 F :=
  (UnitAddCircle.intervalLpₗᵢ ℂ).trans (CircleSobolev.toVectorLpₗᵢ 1).symm

/-- **Sections of the cylinder as paths of loops.** The linear isometric equivalence
`L²(ℝ × S¹, F) ≃ L²(ℝ, H⁰(S¹, F))` sending a section `f`, read on the strip `ℝ × [0, 1]`, to the
path `s ↦ f(s, ·)` of its slices, each slice a loop in `H⁰(S¹, F)` given by its Fourier
coefficients (`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`). -/
def sliceLpₗᵢ : Lp F 2 stripMeasure ≃ₗᵢ[ℂ] Lp (CircleSobolev 0 F) 2 (volume : Measure ℝ) :=
  (castLpₗᵢ stripMeasure_eq_prod).trans
    ((Lp.curryEquiv (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1))
      ENNReal.ofNat_ne_top).trans
      (sliceCircleₗᵢ.compLpₗᵢ 2 volume))

/-- For almost every `s`, the image of `f` at `s` is the image in `H⁰(S¹, F)` of a class in
`L²([0, 1], F)` represented by the slice `t ↦ f(s, t)`. -/
private theorem ae_sliceLpₗᵢ_apply (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, ∃ g : Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)),
      sliceLpₗᵢ f s = sliceCircleₗᵢ g ∧
        ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)), g t = f (s, t) := by
  set G : Lp F 2 ((volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    castLpₗᵢ (𝕜 := ℂ) stripMeasure_eq_prod f
  have hG : sliceLpₗᵢ f = sliceCircleₗᵢ.compLpₗᵢ 2 volume
      (Lp.curryₗᵢ (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1))
        ENNReal.ofNat_ne_top G) := by
    rw [sliceLpₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      Lp.curryEquiv_apply]
  have hslice := LinearIsometryEquiv.coeFn_compLpₗᵢ (p := 2) (μ := volume) sliceCircleₗᵢ
    (Lp.curryₗᵢ (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1)) ENNReal.ofNat_ne_top G)
  rw [← hG] at hslice
  filter_upwards [hslice, Lp.ae_ae_curryₗᵢ_apply (p := 2) ℂ ENNReal.ofNat_ne_top G]
    with s hs hcurry
  refine ⟨_, hs, ?_⟩
  filter_upwards [hcurry] with t ht
  rw [ht, coeFn_castLpₗᵢ]

/-- **The coefficients of the slices.** For almost every `s`, the `n`-th coefficient of the
image of `f ∈ L²(ℝ × S¹, F)` at `s` is the `n`-th Fourier coefficient
`∫₀¹ e^{-2πint} f(s, t) dt` of the slice `f(s, ·)`, for every `n`. -/
theorem ae_coeff_sliceLpₗᵢ (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, ∀ n : ℤ, (sliceLpₗᵢ f s).coeff n =
      ∫ t in (0 : ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (1 : ℝ)) • f (s, t) := by
  filter_upwards [ae_sliceLpₗᵢ_apply f] with s ⟨g, hs, hg⟩ n
  rw [hs, sliceCircleₗᵢ, LinearIsometryEquiv.trans_apply, CircleSobolev.coeff_toVectorLpₗᵢ_symm,
    UnitAddCircle.fourierCoeff_intervalLpₗᵢ]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg] with t ht
  rw [ht]

/-- **Paths of loops as sections.** For almost every `s` and almost every `t ∈ [0, 1]`, the
section of the cylinder attached to `g ∈ L²(ℝ, H⁰(S¹, F))` takes at `(s, t)` the value at `t` of
the loop `TauCeti.CircleSobolev.toVectorLpₗᵢ 1 (g s)` in `L²(S¹, F)`. -/
theorem ae_ae_sliceLpₗᵢ_symm_apply (g : Lp (CircleSobolev 0 F) 2 (volume : Measure ℝ)) :
    ∀ᵐ s : ℝ, ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      sliceLpₗᵢ.symm g (s, t) = CircleSobolev.toVectorLpₗᵢ 1 (g s) (t : AddCircle (1 : ℝ)) := by
  filter_upwards [ae_sliceLpₗᵢ_apply (sliceLpₗᵢ.symm g)] with s ⟨h, hs, hh⟩
  rw [LinearIsometryEquiv.apply_symm_apply] at hs
  rw [hs, sliceCircleₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [hh, UnitAddCircle.ae_intervalLpₗᵢ_coe ℂ h] with t ht hcoe
  rw [hcoe, ht]

/-- **The zero coefficient is the slice average.** For almost every `s`, the zero coefficient of
the image of `f ∈ L²(ℝ × S¹, F)` at `s` is the slice average `∫₀¹ f(s, t) dt` of `f`. -/
theorem ae_coeff_zero_sliceLpₗᵢ (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, (sliceLpₗᵢ f s).coeff 0 = sliceAverage f (s, 0) := by
  filter_upwards [ae_coeff_sliceLpₗᵢ f] with s hs
  rw [hs 0, sliceAverage_apply]
  simp

/-! ### Slices of continuous sections -/

/-- The slice `t ↦ g (s, t)` of a map of period one in `t` is periodic. -/
private theorem periodic_slice {X : Type*} {g : ℝ × ℝ → X} (hp : ∀ s t, g (s, t + 1) = g (s, t))
    (s : ℝ) : Function.Periodic (fun t ↦ g (s, t)) 1 :=
  hp s

/-- The loop `t ↦ g (s, t)` of a continuous map `g` of period one in `t`. -/
def sliceLoop {X : Type*} [TopologicalSpace X] {g : ℝ × ℝ → X} (hg : Continuous g)
    (hp : ∀ s t, g (s, t + 1) = g (s, t)) (s : ℝ) : C(AddCircle (1 : ℝ), X) :=
  ⟨(periodic_slice hp s).lift,
    continuous_coinduced_dom.2 (hg.comp (continuous_const.prodMk continuous_id))⟩

/-- The loop `t ↦ g (s, t)` takes the value `g (s, t)` at the class of `t`. -/
@[simp]
theorem sliceLoop_coe {X : Type*} [TopologicalSpace X] {g : ℝ × ℝ → X} (hg : Continuous g)
    (hp : ∀ s t, g (s, t + 1) = g (s, t)) (s t : ℝ) :
    sliceLoop hg hp s (t : AddCircle (1 : ℝ)) = g (s, t) :=
  (periodic_slice hp s).lift_coe t

/-- **Slices of a continuous section.** Let `F` be finite-dimensional. If `f ∈ L²(ℝ × S¹, F)` is
represented by a continuous map `g` of period one in `t`, then for almost every `s` the slice of
`f` at `s` is the class in `H⁰(S¹, F)` of the continuous loop `t ↦ g (s, t)`
(`TauCeti.CylinderSobolev.sliceLoop`). -/
theorem ae_sliceLpₗᵢ_eq_ofContinuousMap [FiniteDimensional ℂ F] {f : Lp F 2 stripMeasure}
    {g : ℝ × ℝ → F}
    (hfg : f =ᵐ[stripMeasure] g) (hg : Continuous g) (hp : ∀ s t, g (s, t + 1) = g (s, t)) :
    ∀ᵐ s, sliceLpₗᵢ f s = CircleSobolev.ofContinuousMap 1 (sliceLoop hg hp s) := by
  have hprod : ∀ᵐ z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))), f z = g z := by
    rw [← stripMeasure_eq_prod]
    exact hfg
  filter_upwards [ae_coeff_sliceLpₗᵢ f, Measure.ae_ae_of_ae_prod hprod] with s hs hsg
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [hs n, CircleSobolev.coeff_ofContinuousMap, AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
    zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hsg
  filter_upwards [hsg] with t ht htI
  rw [uIoc_of_le zero_le_one] at htI
  rw [ht (Ioc_subset_Icc_self htI), sliceLoop_coe]

end TauCeti.CylinderSobolev
