/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Uniqueness of Fourier coefficients on the torus

On the unit torus `UnitAddTorus d = (ℝ / ℤ)^d` with its volume, the product of the Haar
probability measures of the circle factors, an integrable function `f` with values in a complex
Banach space is determined up to almost everywhere equality by its Fourier coefficients
`mFourierCoeff f n = ∫ e_{-n} • f`.

If all Fourier coefficients of `f` vanish, integration against `f` vanishes on the monomials
`mFourier n`, hence on every continuous function, because their span is uniformly dense
(`UnitAddTorus.span_mFourier_closure_eq_top` and
`MeasureTheory.Integrable.integral_smul_eq_zero_of_span_closure_eq_top`). This forces `f = 0`
almost everywhere (`MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_smul_eq_zero`). This is
the multivariate form of `MeasureTheory.Integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero`. In
particular an integrable function whose Fourier coefficients vanish outside a finite set `s` is
almost everywhere the trigonometric polynomial `∑ n ∈ s, mFourier n • mFourierCoeff f n`.

## Main declarations

* `MeasureTheory.Integrable.ae_eq_zero_of_forall_mFourierCoeff_eq_zero`: uniqueness of Fourier
  coefficients for integrable functions.
* `MeasureTheory.Integrable.ae_eq_of_forall_mFourierCoeff_eq`: integrable functions with the same
  Fourier coefficients agree almost everywhere.
* `MeasureTheory.Integrable.ae_eq_sum_mFourier_smul_mFourierCoeff`: an integrable function with
  finitely many nonzero Fourier coefficients agrees almost everywhere with a trigonometric
  polynomial.
* `TauCeti.UnitAddTorus.eventuallyEmptyOrUniv_of_mFourierCoeff_indicator_eq_zero`: a measurable
  set whose indicator has no Fourier coefficient off `0` is null or conull.
* `Continuous.eq_of_mFourierCoeff_eq`: continuous functions with the same Fourier coefficients
  are equal.
* `TauCeti.UnitAddTorus.coeFn_ae_eq_sum_mFourier_smul_mFourierCoeff`: the same for elements of
  `L²(𝕋ᵈ)` taken for the product of the Haar probability measures, the space of Mathlib's
  `UnitAddTorus.mFourierBasis`.
* `TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq`: elements of `Lᵖ(𝕋ᵈ, E)`, `1 ≤ p ≤ ∞`, with the
  same Fourier coefficients are equal.
-/

public section

open MeasureTheory Set UnitAddTorus

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {f g : UnitAddTorus d → E}

namespace MeasureTheory

open TauCeti.UnitAddTorus

/-- **Uniqueness of Fourier coefficients on the torus.** An integrable function on the torus whose
Fourier coefficients all vanish is zero almost everywhere. -/
theorem Integrable.ae_eq_zero_of_forall_mFourierCoeff_eq_zero (hf : Integrable f)
    (h : ∀ n, mFourierCoeff f n = 0) : f =ᵐ[volume] 0 :=
  hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ by
    simpa [Complex.coe_smul] using hf.integral_smul_eq_zero_of_span_closure_eq_top
      continuous_id span_mFourier_closure_eq_top (forall_mem_range.2 fun n ↦ by
        simpa [mFourierCoeff_eq_integral_volume] using h (-n))
      ⟨fun t ↦ (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩

/-- Integrable functions on the torus with the same Fourier coefficients agree almost
everywhere. -/
theorem Integrable.ae_eq_of_forall_mFourierCoeff_eq (hf : Integrable f) (hg : Integrable g)
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f =ᵐ[volume] g := by
  have hfg := (hf.sub hg).ae_eq_zero_of_forall_mFourierCoeff_eq_zero fun n ↦ by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ g, mFourierCoeff_add hf (hg.smul _), mFourierCoeff_smul,
      h n, neg_one_smul, add_neg_cancel]
  filter_upwards [hfg] with x hx
  simpa [sub_eq_zero] using hx

/-- An integrable function on the torus whose Fourier coefficients vanish outside a finite set `s`
is almost everywhere the trigonometric polynomial `∑ n ∈ s, mFourier n • mFourierCoeff f n`. -/
theorem Integrable.ae_eq_sum_mFourier_smul_mFourierCoeff (hf : Integrable f)
    {s : Finset (d → ℤ)} (hs : ∀ n ∉ s, mFourierCoeff f n = 0) :
    f =ᵐ[volume] fun x ↦ ∑ n ∈ s, mFourier n x • mFourierCoeff f n :=
  hf.ae_eq_of_forall_mFourierCoeff_eq ((by fun_prop : Continuous fun x ↦
    ∑ n ∈ s, mFourier n x • mFourierCoeff f n).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun m ↦ by
    rw [mFourierCoeff_sum_mFourier_smul]
    split_ifs with hm
    · rfl
    · exact hs m hm

end MeasureTheory

namespace Continuous

open UnitAddTorus

/-- Continuous functions on the torus with the same Fourier coefficients are equal. -/
theorem eq_of_mFourierCoeff_eq (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g :=
  MeasureTheory.Measure.eq_of_ae_eq
    ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).ae_eq_of_forall_mFourierCoeff_eq
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) h) hf hg

/-- A nonzero continuous function on the torus has a nonzero Fourier coefficient. -/
theorem exists_mFourierCoeff_ne_zero
    (hf : Continuous f) (hne : f ≠ 0) : ∃ n, mFourierCoeff f n ≠ 0 := by
  by_contra! hall
  exact hne (hf.eq_of_mFourierCoeff_eq continuous_zero fun n ↦ by simp [hall n])

end Continuous

namespace TauCeti.UnitAddTorus

/-- **Null or conull sets by Fourier series.** A measurable subset of the torus whose indicator
has zero Fourier coefficient at every nonzero frequency is null or conull: the indicator is then
almost everywhere constant. -/
theorem eventuallyEmptyOrUniv_of_mFourierCoeff_indicator_eq_zero {s : Set (UnitAddTorus d)}
    (hs : MeasurableSet s)
    (h : ∀ n : d → ℤ, n ≠ 0 → mFourierCoeff (s.indicator fun _ ↦ (1 : ℂ)) n = 0) :
    Filter.EventuallyEmptyOrUniv s (ae volume) := by
  have hae := ((integrable_const (1 : ℂ)).indicator hs).ae_eq_sum_mFourier_smul_mFourierCoeff
    (s := {0}) fun n hn ↦ h n (Finset.notMem_singleton.1 hn)
  simp only [Finset.sum_singleton, mFourier_zero, one_apply, one_smul] at hae
  exact .of_indicator_const (Filter.eventuallyConst_iff_exists_eventuallyEq.2 ⟨_, hae⟩)
    one_ne_zero

-- Mathlib's Fourier basis `mFourierBasis` lives on `L²` for the product of the Haar probability
-- measures on the circle factors, the volume this scope gives (with the fact that it is a
-- probability measure); use it here so that the statement applies to elements of that space.
open scoped TauCeti.UnitAddTorus.Haar

/-- A function in `L²(𝕋ᵈ)` whose Fourier coefficients vanish off a finite set `s` agrees almost
everywhere with the trigonometric polynomial `∑_{n ∈ s} f̂(n) eₙ`: the form of
`MeasureTheory.Integrable.ae_eq_sum_mFourier_smul_mFourierCoeff` for the product of the Haar
probability measures on the circle factors. -/
theorem coeFn_ae_eq_sum_mFourier_smul_mFourierCoeff
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} {s : Finset (d → ℤ)}
    (hs : ∀ n ∉ s, mFourierCoeff f n = 0) :
    f =ᵐ[volume] fun t ↦ ∑ n ∈ s, mFourier n t • mFourierCoeff f n := by
  have hf : Integrable (f : UnitAddTorus d → ℂ) (Measure.pi fun _ ↦ AddCircle.haarAddCircle) :=
    (Lp.memLp f).integrable one_le_two
  rw [← volume_eq_pi_haarAddCircle] at hf
  have h := hf.ae_eq_sum_mFourier_smul_mFourierCoeff hs
  rwa [volume_eq_pi_haarAddCircle] at h

/-- **Uniqueness of Fourier coefficients in `Lᵖ(𝕋ᵈ, E)`:** two elements of `Lᵖ(𝕋ᵈ, E)`,
`1 ≤ p ≤ ∞`, with values in a complex Banach space `E` and the same Fourier coefficients are
equal. -/
theorem eq_of_mFourierCoeff_eq {p : ENNReal} [Fact (1 ≤ p)]
    {f g : Lp E p (volume : Measure (UnitAddTorus d))} (h : mFourierCoeff f = mFourierCoeff g) :
    f = g := by
  have hint (f : Lp E p (volume : Measure (UnitAddTorus d))) :
      Integrable (f : UnitAddTorus d → E) (Measure.pi fun _ ↦ AddCircle.haarAddCircle) :=
    (Lp.memLp f).integrable Fact.out
  have hae := Integrable.ae_eq_of_forall_mFourierCoeff_eq (f := f) (g := g)
    (by rw [volume_eq_pi_haarAddCircle]; exact hint f)
    (by rw [volume_eq_pi_haarAddCircle]; exact hint g) (congrFun h)
  rw [volume_eq_pi_haarAddCircle] at hae
  exact Lp.ext hae

end TauCeti.UnitAddTorus
