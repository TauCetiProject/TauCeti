/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic

/-!
# The discrete-series kernel on the archimedean adelic unitary group

Let `E` be a CM field with CM type `Φ`, `s ∈ {±1}^n` a sign vector and `G_∞(s)` the archimedean
adelic unitary group (`TauCeti.infiniteAdelicUnitaryGroup`). Let `l = (l_w)_w` be a doubled
parameter: one `l_w ∈ ℤ^n` for each infinite place `w` of `E`, twice a Harish-Chandra parameter
`λ_w = l_w / 2` of `U(diag s)(ℂ)`. The *discrete-series kernel*, or type kernel, of `l` is

`e_l(x) = ∏_w deg_{λ_w} · conj c_{λ_w}(x_w)`,

the product over the infinite places of the Flensted-Jensen kernels of the `l_w`
(`TauCeti.DiscreteSeries.flenstedJensenKernel`). The forms of parameter `l` are the bounded
automorphic functions fixed by right convolution with `e_l`.

The component `x_w` is read through the embedding `Φ_w` of the CM type (`TauCeti.CMType.unitaryAt`),
the reading to which the weights of forms and the real Weil action refer. Reading it through the
embedding attached to `w` (`TauCeti.infiniteAdelicUnitaryGroup.proj`) would conjugate the entries
of `x_w` where that embedding is not in `Φ`, and so replace the discrete series of `λ_w` by its
complex conjugate, that of `-λ_w`.

The kernel is defined for every `l`, and it is continuous for every `l`. That it is a cusp kernel
(`TauCeti.IsCuspKernel`) needs a gap between the entries of each `l_w` of different signs
(`TauCeti.DiscreteSeries.HasGap`) and is not proved here.
For a measure that `Φ.placeEquiv s` carries to a product measure,
`TauCeti.CMType.isCuspKernel_prod_unitaryAt` reduces it to four conditions on the Flensted-Jensen
kernel `e_w` at each place `w`: idempotency, the moment, the decay, and a continuous compactly
supported `α_w` with `α_w ∗ e_w = e_w`.

## Main definitions

* `TauCeti.CMType.discreteSeriesKernel Φ s l`: the kernel `e_l` on `G_∞(s)`.
* `TauCeti.CMType.compactDualMeasure Φ s`: the product of the compact-dual measures on `G_∞(s)`
  transported along `(TauCeti.fockUnitaryEquiv Φ s).symm`, the Haar measure for which the formal
  degrees are normalised.

## Main results

* `TauCeti.CMType.discreteSeriesKernel_eq_mul_conj`: `e_l(x) = (∏_w deg_{λ_w}) · conj c_l(x)`, with
  `c_l(x) = ∏_w c_{λ_w}(x_w)`.
* `TauCeti.CMType.discreteSeriesKernel_one`: `e_l(1) = ∏_w deg_{λ_w}`.
* `TauCeti.CMType.continuous_discreteSeriesKernel`: `e_l` is continuous.
* `TauCeti.CMType.measurePreserving_fockUnitaryEquiv_compactDualMeasure` and
  `TauCeti.CMType.isHaarMeasure_compactDualMeasure`: `compactDualMeasure` is a Haar measure
  carried by `TauCeti.fockUnitaryEquiv Φ s` to the product of the local compact-dual measures.

## Provenance

Adapted from `New.typeKernel` in `src/Lib/Adelic/AutomorphicForms/Basic.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Copyright 2026 Anthropic, PBC).
There `G_∞(s)` is by definition the product of the complex unitary groups; here its components are
read through `Φ`.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix TauCeti.DiscreteSeries
open scoped ComplexConjugate

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) {n : ℕ}
  (s : Fin n → ℤˣ) [MeasurableSpace (Fock.unitaryGroup s)] (l : InfinitePlace E → Fin n → ℤ)

/-- **The discrete-series kernel** `e_l(x) = ∏_w deg_{λ_w} · conj c_{λ_w}(x_w)` on `G_∞(s)` of a
doubled parameter `l = (2 λ_w)_w`: the product over the infinite places `w` of the Flensted-Jensen
kernels of the `l_w`, at the components `x_w` of `x` read through the CM type `Φ`. -/
def discreteSeriesKernel (x : infiniteAdelicUnitaryGroup E s) : ℂ :=
  ∏ w, flenstedJensenKernel s (l w) ((Φ.unitaryAt w s x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

/-- The defining formula of `TauCeti.CMType.discreteSeriesKernel`. -/
theorem discreteSeriesKernel_apply (x : infiniteAdelicUnitaryGroup E s) :
    Φ.discreteSeriesKernel s l x = ∏ w, flenstedJensenKernel s (l w)
      ((Φ.unitaryAt w s x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
  (rfl)

/-- The discrete-series kernel is the product of the formal degrees times the conjugate of the
coefficient `c_l(x) = ∏_w c_{λ_w}(x_w)`. -/
theorem discreteSeriesKernel_eq_mul_conj (x : infiniteAdelicUnitaryGroup E s) :
    Φ.discreteSeriesKernel s l x = (∏ w, (formalDegree s (l w) : ℂ)) *
      conj (∏ w, flenstedJensen s (l w)
        ((Φ.unitaryAt w s x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
  simp only [discreteSeriesKernel_apply, flenstedJensenKernel_apply, Finset.prod_mul_distrib,
    map_prod]

/-- The value of the discrete-series kernel at `1` is the product of the formal degrees. -/
@[simp]
theorem discreteSeriesKernel_one :
    Φ.discreteSeriesKernel s l 1 = ∏ w, (formalDegree s (l w) : ℂ) := by
  simp [discreteSeriesKernel_apply, flenstedJensenKernel_apply, -coe_unitaryAt]

/-- The discrete-series kernel is continuous on `G_∞(s)`, for every doubled parameter `l`. -/
theorem continuous_discreteSeriesKernel : Continuous (Φ.discreteSeriesKernel s l) := by
  simp only [funext (Φ.discreteSeriesKernel_apply s l), ← coe_fockUnitaryAt]
  exact continuous_finsetProd _ fun w _ ↦
    (continuous_flenstedJensenKernel s (l w)).comp (continuous_fockUnitaryAt Φ w s)

section CompactDualMeasure

omit l in
/-- The **compact-dual measure** on `G_∞(s)`: the product over the infinite places of the
compact-dual measures `Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)` of
`Fock.unitaryGroup s`, transported along `(fockUnitaryEquiv Φ s).symm`. This is the Haar measure
for which the formal degrees in `TauCeti.CMType.discreteSeriesKernel` are normalised. -/
def compactDualMeasure [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] :
    Measure (infiniteAdelicUnitaryGroup E s) :=
  (Measure.pi fun _ : InfinitePlace E ↦
    Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)).map (fockUnitaryEquiv Φ s).symm

omit l in
/-- Unfolding lemma for `TauCeti.CMType.compactDualMeasure`. -/
theorem compactDualMeasure_def [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] :
    Φ.compactDualMeasure s = (Measure.pi fun _ : InfinitePlace E ↦
      Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)).map
      (fockUnitaryEquiv Φ s).symm :=
  (rfl)

omit l in
/-- `fockUnitaryEquiv Φ s` carries `Φ.compactDualMeasure s` to the product of the compact-dual
measures at the infinite places. -/
theorem measurePreserving_fockUnitaryEquiv_compactDualMeasure
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (Fock.unitaryGroup s)] :
    MeasurePreserving (fockUnitaryEquiv Φ s) (Φ.compactDualMeasure s)
      (Measure.pi fun _ : InfinitePlace E ↦
        Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)) := by
  set e := fockUnitaryEquiv Φ s
  refine ⟨(map_continuous e).measurable, ?_⟩
  rw [compactDualMeasure_def,
    Measure.map_map (map_continuous e).measurable (map_continuous e.symm).measurable,
    show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]

omit l in
/-- The compact-dual measure on `G_∞(s)` is a Haar measure. -/
instance isHaarMeasure_compactDualMeasure [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (Fock.unitaryGroup s)] :
    (Φ.compactDualMeasure s).IsHaarMeasure :=
  haveI := Measure.pi.isHaarMeasure fun _ : InfinitePlace E ↦
    Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix s)
  (fockUnitaryEquiv Φ s).symm.isHaarMeasure_map _

end CompactDualMeasure

end TauCeti.CMType
