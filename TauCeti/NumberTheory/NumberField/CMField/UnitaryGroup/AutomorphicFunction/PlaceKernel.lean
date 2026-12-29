/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Pi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products over the infinite places of kernels on the archimedean unitary group

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G_∞(s)` the archimedean adelic unitary group
(`TauCeti.infiniteAdelicUnitaryGroup`) and `x_w ∈ U(diag s)(ℂ)` the component of `x ∈ G_∞(s)` at
an infinite place `w` (`TauCeti.infiniteAdelicUnitaryGroup.proj`). For a kernel `e_w` on
`U(diag s)(ℂ)` at every infinite place `w`, the *place kernel* is `x ↦ ∏_w e_w(x_w)`
(`TauCeti.infiniteAdelicUnitaryGroup.placeKernel`). Each component `x_w` is read through `proj s w`,
that is through the embedding attached to `w`. The type kernel `e_l` of a parameter `l = (l_w)_w`,
`TauCeti.CMType.discreteSeriesKernel`, is instead the product of the discrete series kernels
`e_w = d(l_w)·conj c_{l_w}`, formal degree times conjugate matrix coefficient, at the components
read through a CM type `Φ`. The reading `TauCeti.CMType.unitaryAt Φ w s` agrees with `proj s w` when
the embedding attached to `w` belongs to `Φ` and differs from it by complex conjugation of the
entries otherwise, so `e_l` is the place kernel of the same factors when all these embeddings belong
to `Φ`.

If every `e_w` is an idempotent kernel for a σ-finite measure `μ_w`, the place kernel is an
idempotent kernel for every measure on `G_∞(s)` that the isomorphism
`G_∞(s) ≃ ∏_w U(diag s)(ℂ)` (`TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`) carries to the
product measure `∏_w μ_w`, in particular for `∏_w μ_w` carried back along it (a Haar measure if
every `μ_w` is, by Mathlib's `Measure.pi.isHaarMeasure` and
`ContinuousMulEquiv.isHaarMeasure_map`). Idempotence is one of the conditions for a cusp kernel.
`TauCeti.infiniteAdelicUnitaryGroup.isCuspKernel_placeKernel` reduces the others,
on the moment, the decay and a reproducing function, to the same conditions at each place, which are
hypotheses there and are not proved for the discrete series kernels.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.placeKernel s e`: the kernel `x ↦ ∏_w e_w(x_w)` on `G_∞(s)`.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.norm_prod_mul_size_pow`: the size-weighted norm of a
  product `∏_w e_w(P(x)_w)` of kernels is the product of those of its factors, for components
  `P(x)_w` with the operator norms of the components of `x`, such as those of the place kernel.
* `TauCeti.infiniteAdelicUnitaryGroup.isIdempotentKernel_placeKernel_of_measurePreserving`: the
  place kernel of idempotent kernels is an idempotent kernel for a measure that `placeEquiv`
  carries to the product measure.
* `TauCeti.infiniteAdelicUnitaryGroup.isIdempotentKernel_placeKernel`: the same for the
  transported product measure.
* `TauCeti.infiniteAdelicUnitaryGroup.integral_placeKernel_inv_mul_mul`: the integral of a place
  kernel over a conjugacy class is the product of the integrals of its factors.

## Provenance

`New.typeKernel` in `grh/src/Lib/Adelic/AutomorphicForms/Basic.lean` and
`New.isIdempotentKernel_typeKernel` in `grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`
of grh-lean (https://github.com/lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). There `G_∞(s)` is by definition the product of the complex unitary groups with
its Haar measure and the factors are the discrete series kernels; here the factors are arbitrary
idempotent kernels and the measure is the product measure transported along `placeEquiv`.

`norm_prod_mul_size_pow` is a step in the proof of `New.isCuspKernel_typeKernel` in
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean, stated there for the discrete series kernels.

`integral_placeKernel_inv_mul_mul` is the archimedean product step of
`New.Space.orbitalIntegral_eq_prod_mul` in `src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
stated there for the discrete series kernels.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix

namespace TauCeti.infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (s : ι → ℤˣ) in
/-- The *place kernel* `x ↦ ∏_w e_w(x_w)` on `G_∞(s)` of kernels `e_w` on `U(diag s)(ℂ)` at the
infinite places `w`, where `x_w` is the component of `x` at `w`. -/
def placeKernel (e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ)
    (x : infiniteAdelicUnitaryGroup E s) : ℂ :=
  ∏ w, e w (proj s w x)

variable {s : ι → ℤˣ} {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}

/-- The place kernel at `x` is the product over the infinite places `w` of `e_w(x_w)`. -/
@[simp]
theorem placeKernel_apply (x : infiniteAdelicUnitaryGroup E s) :
    placeKernel s e x = ∏ w, e w (proj s w x) :=
  (rfl)

/-- The place kernel of continuous kernels is continuous. -/
theorem continuous_placeKernel (he : ∀ w, Continuous (e w)) : Continuous (placeKernel s e) :=
  continuous_finsetProd _ fun w _ ↦ (he w).comp (continuous_proj w)

open scoped Matrix.Norms.L2Operator in
/-- The size-weighted norm of a product of kernels is the product of those of its factors: if the
components `P(x)_w` have the operator norms of the components `x_w` of `x`, as the components
`x_w` of the place kernel do, then `|∏_w e_w(P(x)_w)| ‖x‖ ^ n = ∏_w |e_w(P(x)_w)| ‖P(x)_w‖ ^ n`. -/
theorem norm_prod_mul_size_pow
    {P : infiniteAdelicUnitaryGroup E s → InfinitePlace E →
      unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))}
    (hP : ∀ x w, ‖((P x w : GL ι ℂ) : Matrix ι ι ℂ)‖ = ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖)
    (x : infiniteAdelicUnitaryGroup E s) (n : ℕ) :
    ‖∏ w, e w (P x w)‖ * size x ^ n =
      ∏ w, ‖e w (P x w)‖ * ‖((P x w : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ n := by
  simp only [size_def, ← hP, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}

/-- **The place kernel of idempotent kernels is an idempotent kernel**: if `e_w` is an idempotent
kernel on `U(diag s)(ℂ)` for a σ-finite measure `μ_w` at every infinite place `w`, then
`x ↦ ∏_w e_w(x_w)` is an idempotent kernel on `G_∞(s)` for every measure `ν` that
`placeEquiv E s : G_∞(s) ≃ ∏_w U(diag s)(ℂ)` carries to the product measure `∏_w μ_w`. -/
theorem isIdempotentKernel_placeKernel_of_measurePreserving [∀ w, SigmaFinite (μ w)]
    (he : ∀ w, IsIdempotentKernel (e w) (μ w)) {ν : Measure (infiniteAdelicUnitaryGroup E s)}
    (hν : MeasurePreserving (placeEquiv E s) ν (Measure.pi μ)) :
    IsIdempotentKernel (placeKernel s e) ν := by
  have h : placeKernel s e = fun x ↦ ∏ w, e w (placeEquiv E s x w) :=
    funext fun x ↦ by simp
  rw [h]
  exact (IsIdempotentKernel.pi he).comp_continuousMulEquiv (placeEquiv E s) hν

/-- **The place kernel of idempotent kernels is an idempotent kernel** for the transported
product measure: if `e_w` is an idempotent kernel on `U(diag s)(ℂ)` for a σ-finite measure `μ_w`
at every infinite place `w`, then `x ↦ ∏_w e_w(x_w)` is an idempotent kernel on `G_∞(s)` for
the product measure `∏_w μ_w` transported along `placeEquiv E s : G_∞(s) ≃ ∏_w U(diag s)(ℂ)`. -/
theorem isIdempotentKernel_placeKernel [∀ w, SigmaFinite (μ w)]
    (he : ∀ w, IsIdempotentKernel (e w) (μ w)) :
    IsIdempotentKernel (placeKernel s e) ((Measure.pi μ).map (placeEquiv E s).symm) :=
  isIdempotentKernel_placeKernel_of_measurePreserving he
    ((placeEquiv E s).symm.toHomeomorph.toMeasurableEquiv.measurePreserving_symm _)

/-- For a measure `ν` on `G_∞(s)` that `placeEquiv E s : G_∞(s) ≃ ∏_w U(diag s)(ℂ)` carries to the
product measure `∏_w μ_w`, the integral of the place kernel `∏_w e_w` at `h⁻¹ t h` over `h` is the
product over the infinite places `w` of the integrals of `e_w (h⁻¹ t_w h)`. -/
theorem integral_placeKernel_inv_mul_mul
    [∀ w, SigmaFinite (μ w)] {ν : Measure (infiniteAdelicUnitaryGroup E s)}
    (hν : MeasurePreserving (placeEquiv E s) ν (Measure.pi μ))
    (t : infiniteAdelicUnitaryGroup E s) :
    ∫ h, placeKernel s e (h⁻¹ * t * h) ∂ν = ∏ w, ∫ h, e w (h⁻¹ * proj s w t * h) ∂μ w := by
  rw [← integral_fintype_prod_eq_prod,
    ← hν.integral_comp (placeEquiv E s).toHomeomorph.measurableEmbedding]
  simp

end TauCeti.infiniteAdelicUnitaryGroup
