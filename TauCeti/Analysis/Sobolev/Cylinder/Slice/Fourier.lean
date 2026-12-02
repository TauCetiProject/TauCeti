/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.VectorLp
public import TauCeti.Analysis.Sobolev.Strip.SliceAverage
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry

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
average of `f` (`TauCeti.CylinderSobolev.ae_coeff_zero_sliceLpₗᵢ`).

The equivalence is the composite of three identifications.

* **Fubini.** The strip measure is the product of Lebesgue measure on `ℝ` and on `[0, 1]`
  (`TauCeti.StripSobolev.stripMeasure_eq_prod`), and sending a section to the classes of its
  slices is a linear isometric equivalence `L²(μ ⊗ ν, F) ≃ L²(μ, L²(ν, F))`
  (`MeasureTheory.Lp.curryEquiv`).
* **The fundamental domain.** The covering map `ℝ → AddCircle 1` restricted to `[0, 1]` carries
  Lebesgue measure to Haar measure, and identifies `L²([0, 1], F)` with `L²(AddCircle 1, F)`.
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

open MeasureTheory Set Filter AddCircle
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod sliceAverage sliceAverage_apply)

namespace TauCeti.CylinderSobolev

/-! ### The fundamental domain `[0, 1]` of `AddCircle 1` -/

/-- On the circle of period `1`, Haar measure is the volume. -/
private theorem volume_eq_haarAddCircle :
    (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private theorem volume_restrict_Ioc_eq :
    (volume : Measure ℝ).restrict (Ioc 0 (0 + 1)) = volume.restrict (Icc 0 1) := by
  rw [zero_add]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- The covering map `ℝ → AddCircle 1` carries Lebesgue measure on `[0, 1]` to Haar measure. -/
private theorem measurePreserving_coe :
    MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ)) (volume.restrict (Icc 0 1)) haarAddCircle := by
  rw [← volume_restrict_Ioc_eq, ← volume_eq_haarAddCircle]
  exact AddCircle.measurePreserving_mk 1 0

/-- The representative in `(0, 1]` of a point of `AddCircle 1`. -/
private def reprIoc (y : AddCircle (1 : ℝ)) : ℝ :=
  equivIoc 1 0 y

private theorem measurePreserving_reprIoc :
    MeasurePreserving reprIoc haarAddCircle (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [← volume_restrict_Ioc_eq, ← volume_eq_haarAddCircle]
  exact (measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (T := 1) (a := 0))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `L²([0, 1], F) ≃ L²(AddCircle 1, F)`, inverse to precomposition with the covering map. -/
private def intervalLpₗᵢ :
    Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ] Lp F 2 (haarAddCircle (T := 1)) :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_coe measurePreserving_reprIoc
    (Eventually.of_forall fun _ ↦ coe_equivIoc)).symm

/-- The image of `g ∈ L²([0, 1], F)` in `L²(AddCircle 1, F)` takes the values of `g` at almost
every point of `[0, 1]`. -/
private theorem ae_intervalLpₗᵢ_coe (g : Lp F 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)), intervalLpₗᵢ g (t : AddCircle (1 : ℝ)) = g t := by
  have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_coe
    measurePreserving_reprIoc (Eventually.of_forall fun _ ↦ coe_equivIoc) (intervalLpₗᵢ g)
  rw [intervalLpₗᵢ, LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with t ht
  exact ht.symm

/-- The `n`-th Fourier coefficient of the image of `g ∈ L²([0, 1], F)` in `L²(AddCircle 1, F)`
is `∫₀¹ e^{-2πint} g(t) dt`. -/
private theorem fourierCoeff_intervalLpₗᵢ (g : Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (n : ℤ) :
    fourierCoeff (intervalLpₗᵢ g) n =
      ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle (1 : ℝ)) • g t := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ae_intervalLpₗᵢ_coe g)] with t ht
  rw [ht]

/-! ### Sections of the cylinder as paths of coefficient sequences -/

variable [CompleteSpace F]

/-- The loop `t ↦ f(s, t)` at the slice `s`, as an element of `H⁰(S¹, F)`. -/
private def sliceCircleₗᵢ :
    Lp F 2 (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ] CircleSobolev 0 F :=
  intervalLpₗᵢ.trans (CircleSobolev.toVectorLpₗᵢ 1).symm

/-- **Sections of the cylinder as paths of loops.** The linear isometric equivalence
`L²(ℝ × S¹, F) ≃ L²(ℝ, H⁰(S¹, F))` sending a section `f`, read on the strip `ℝ × [0, 1]`, to the
path `s ↦ f(s, ·)` of its slices, each slice a loop in `H⁰(S¹, F)` given by its Fourier
coefficients (`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`). -/
def sliceLpₗᵢ : Lp F 2 stripMeasure ≃ₗᵢ[ℂ] Lp (CircleSobolev 0 F) 2 (volume : Measure ℝ) :=
  (castLpₗᵢ stripMeasure_eq_prod).trans
    ((Lp.curryEquiv (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1))
      ENNReal.ofNat_ne_top).trans
      (sliceCircleₗᵢ.compLpₗᵢ 2 volume))

/-- **The coefficients of the slices.** For almost every `s`, the `n`-th coefficient of the
image of `f ∈ L²(ℝ × S¹, F)` at `s` is the `n`-th Fourier coefficient
`∫₀¹ e^{-2πint} f(s, t) dt` of the slice `f(s, ·)`, for every `n`. -/
theorem ae_coeff_sliceLpₗᵢ (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, ∀ n : ℤ, (sliceLpₗᵢ f s).coeff n =
      ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle (1 : ℝ)) • f (s, t) := by
  set g : Lp F 2 ((volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    castLpₗᵢ (𝕜 := ℂ) stripMeasure_eq_prod f
  have hg : sliceLpₗᵢ f = sliceCircleₗᵢ.compLpₗᵢ 2 volume
      (Lp.curryₗᵢ (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1))
        ENNReal.ofNat_ne_top g) := by
    rw [sliceLpₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      Lp.curryEquiv_apply]
  have hslice := LinearIsometryEquiv.coeFn_compLpₗᵢ (p := 2) (μ := volume) sliceCircleₗᵢ
    (Lp.curryₗᵢ (p := 2) ℂ F volume (volume.restrict (Icc (0 : ℝ) 1)) ENNReal.ofNat_ne_top g)
  rw [← hg] at hslice
  filter_upwards [hslice, Lp.ae_ae_curryₗᵢ_apply (p := 2) ℂ ENNReal.ofNat_ne_top g]
    with s hs hcurry n
  rw [hs, sliceCircleₗᵢ, LinearIsometryEquiv.trans_apply, CircleSobolev.coeff_toVectorLpₗᵢ_symm,
    fourierCoeff_intervalLpₗᵢ, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hcurry] with t ht
  rw [ht, coeFn_castLpₗᵢ]

/-- **The zero coefficient is the slice average.** For almost every `s`, the zero coefficient of
the image of `f ∈ L²(ℝ × S¹, F)` at `s` is the slice average `∫₀¹ f(s, t) dt` of `f`. -/
theorem ae_coeff_zero_sliceLpₗᵢ (f : Lp F 2 stripMeasure) :
    ∀ᵐ s : ℝ, (sliceLpₗᵢ f s).coeff 0 = sliceAverage f (s, 0) := by
  filter_upwards [ae_coeff_sliceLpₗᵢ f] with s hs
  rw [hs 0, sliceAverage_apply]
  simp

end TauCeti.CylinderSobolev
